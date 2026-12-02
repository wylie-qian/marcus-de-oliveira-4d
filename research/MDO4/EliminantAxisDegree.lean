import MDO4.BlockGapCoordinates
import MDO4.SpectralEliminant
import Mathlib.Algebra.Polynomial.Bivariate

/-! Per-axis degree bounds for the height eliminant. -/

namespace OMA.MDO4.EliminantAxisDegree

open scoped BigOperators Matrix Polynomial
open Matrix Polynomial SpectralMatching SpectralCubic SpectralHeight SpectralEliminant

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

private abbrev Vec (R : Type*) := Fin 14 → R
private abbrev Mat (R : Type*) := Matrix (Fin 14) (Fin 14) R

/-- The actual ordinary block indicator restricted to the matching coordinates. -/
def direction {R : Type*} [Ring R] (i : Fin 13) : Vec R :=
  fun j => BlockGapCoordinates.ordinaryInt i (basisIndex j)

/-- An affine slice in the given ordinary block direction. -/
noncomputable def alongAxis {R : Type*} [CommRing R] (g : Vec R) (i : Fin 13) : Vec R[X] :=
  (C ∘ g) + (X : R[X]) • (C ∘ direction i)

private theorem map_direction {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (i : Fin 13) :
    f ∘ (direction i : Vec R) = (direction i : Vec S) := by
  funext j
  simp [direction]

private theorem map_ones {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    f ∘ (ones : Vec R) = (ones : Vec S) := by
  funext j
  simp [ones]

private theorem map_mulVec' {R S m n : Type*} [CommRing R] [CommRing S] [Fintype n]
    (f : R →+* S) (A : Matrix m n R) (v : n → R) :
    f ∘ (A *ᵥ v) = A.map f *ᵥ (f ∘ v) :=
  funext (f.map_mulVec A v)

private def axisPivot : Fin 13 → Fin 4 → Fin 14 :=
  ![
    ![0, 2, 3, 12],
    ![0, 6, 8, 13],
    ![6, 9, 11, 12],
    ![0, 5, 7, 10],
    ![0, 5, 7, 10],
    ![0, 1, 3, 4],
    ![0, 1, 3, 4],
    ![1, 2, 5, 9],
    ![2, 3, 10, 11],
    ![0, 5, 6, 10],
    ![0, 1, 3, 4],
    ![0, 1, 10, 13],
    ![0, 3, 5, 8]]

private def axisPivotInverse : Fin 13 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![
    !![0, 0, 0, 1; 0, 0, 1, 1; 0, 1, 2, 0; 1, 1, 0, 0],
    !![0, -1, -1, -1; -1, 0, 0, 0; -1, 0, 0, -1; -1, 0, -1, 0],
    !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, 0],
    !![0, 1, 1, 1; 1, 0, 0, 0; 1, 0, 0, -1; 1, 0, -1, 0],
    !![0, 1, 1, 1; 1, 0, 0, 0; 1, 0, 0, -1; 1, 0, -1, 0],
    !![0, 1, 1, 1; 1, 0, 0, 0; 1, 0, 0, -1; 1, 0, -1, 0],
    !![0, 1, 1, 1; 1, 0, 0, 0; 1, 0, 0, -1; 1, 0, -1, 0],
    !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0],
    !![0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0],
    !![0, 1, 1, 1; 1, 0, 0, 0; 1, 0, 0, -1; 1, 0, -1, 0],
    !![0, 1, 1, 1; 1, 0, 0, 0; 1, 0, 0, -1; 1, 0, -1, 0],
    !![0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0],
    !![0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0]]

private def leftFactor (i : Fin 13) : Matrix (Fin 14) (Fin 4) ℤ :=
  (hessian (direction i)).submatrix id (axisPivot i)

private def rightFactor (i : Fin 13) : Matrix (Fin 4) (Fin 14) ℤ :=
  axisPivotInverse i * (hessian (direction i)).submatrix (axisPivot i) id

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem hessian_factor_int (i : Fin 13) :
    hessian (direction i) = leftFactor i * rightFactor i := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 10000 in
private theorem pivot_det_int (i : Fin 13) :
    ((hessian (direction i)).submatrix (axisPivot i) (axisPivot i)).det = (1 : ℤ) := by
  fin_cases i <;> decide +kernel

private theorem hessian_factor {R : Type*} [CommRing R] (i : Fin 13) :
    hessian (direction i) = (leftFactor i).map (Int.castRingHom R) *
      (rightFactor i).map (Int.castRingHom R) := by
  have h := congrArg (fun A : Mat ℤ => A.map (Int.castRingHom R)) (hessian_factor_int i)
  simpa only [map_hessian, map_direction, Matrix.map_mul] using h

/-- Every ordinary axis Hessian has rank exactly four over any field. -/
theorem hessian_direction_rank {F : Type*} [Field F] (i : Fin 13) :
    (hessian (direction (R := F) i)).rank = 4 := by
  apply le_antisymm
  · rw [hessian_factor i]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · let f := Int.castRingHom F
    have he : ((hessian (direction i : Vec F)).submatrix (axisPivot i) (axisPivot i)).det = 1 := by
      rw [← map_direction f i, ← map_hessian, Matrix.submatrix_map]
      change (f.mapMatrix ((hessian (direction i : Vec ℤ)).submatrix (axisPivot i) (axisPivot i))).det = 1
      rw [← RingHom.map_det, pivot_det_int, map_one]
    have h := Matrix.rank_submatrix_le (hessian (direction i : Vec F)) (axisPivot i) (axisPivot i)
    rw [Matrix.rank_of_det_ne_zero (he ▸ one_ne_zero), Fintype.card_fin] at h
    exact h

set_option maxRecDepth 10000 in
private theorem hessian_mul_int (i : Fin 13) :
    hessian (direction i : Vec ℤ) *ᵥ direction i = 0 := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 10000 in
private theorem quadratic_int (i : Fin 13) : quadratic (direction i : Vec ℤ) = 0 := by
  fin_cases i <;> decide +kernel

/-- The matching quadrics vanish on every ordinary axis. -/
theorem hessian_direction_mul_direction {R : Type*} [CommRing R] (i : Fin 13) :
    hessian (direction i : Vec R) *ᵥ direction i = 0 := by
  let f := Int.castRingHom R
  have h : f ∘ (hessian (direction i : Vec ℤ) *ᵥ direction i) = 0 := by
    rw [hessian_mul_int]
    funext j
    exact map_zero f
  rw [map_mulVec', map_hessian, map_direction] at h
  exact h

/-- The height quadratic vanishes on every ordinary axis. -/
theorem quadratic_direction {R : Type*} [CommRing R] (i : Fin 13) :
    quadratic (direction i : Vec R) = 0 := by
  let f := Int.castRingHom R
  have h := congrArg f (quadratic_int i)
  rwa [quadratic, map_polar, map_direction, map_ones, map_zero] at h

private theorem natDegree_add_le_of_le {R : Type*} [CommRing R] {a b : R[X]} {d : ℕ}
    (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d) : (a + b).natDegree ≤ d :=
  (Polynomial.natDegree_add_le _ _).trans (max_le ha hb)

private theorem natDegree_mul_le_of_le {R : Type*} [CommRing R] {a b : R[X]} {d e : ℕ}
    (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ e) : (a * b).natDegree ≤ d + e :=
  (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ha hb)

private theorem natDegree_pow_le_of_le {R : Type*} [CommRing R] {a : R[X]} {d : ℕ}
    (ha : a.natDegree ≤ d) (n : ℕ) : (a ^ n).natDegree ≤ n * d :=
  (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ ha)

/-- The matching cubic is affine along each ordinary axis. -/
theorem cubic_natDegree_alongAxis {R : Type*} [CommRing R] (g : Vec R) (i : Fin 13) :
    (cubic (alongAxis g i)).natDegree ≤ 1 := by
  let x := (C : R →+* R[X]) ∘ g
  let u := (C : R →+* R[X]) ∘ direction i
  have h : hessian u *ᵥ u = 0 := by
    dsimp only [u]
    rw [map_direction, hessian_direction_mul_direction]
  have hp : polar u x u = 0 := by
    rw [polar_exchange_last, polar_exchange_outer]
    simp [polar, h]
  have hc : cubic u = 0 := by simp [cubic, polar, h]
  change (cubic (x + (X : R[X]) • u)).natDegree ≤ 1
  rw [cubic_add_smul, hp, hc, mul_zero, add_zero, mul_zero, add_zero]
  change (polar x x x + 3 * X * polar x u x).natDegree ≤ 1
  change (polar ((C : R →+* R[X]) ∘ g) (C ∘ g) (C ∘ g) +
    3 * X * polar (C ∘ g) (C ∘ direction i) (C ∘ g)).natDegree ≤ 1
  rw [← map_polar C, ← map_polar C]
  compute_degree

/-- The height quadratic is affine along each ordinary axis. -/
theorem quadratic_natDegree_alongAxis {R : Type*} [CommRing R] (g : Vec R) (i : Fin 13) :
    (quadratic (alongAxis g i)).natDegree ≤ 1 := by
  let x := (C : R →+* R[X]) ∘ g
  let u := (C : R →+* R[X]) ∘ direction i
  have hq : polar u ones u = 0 := by
    change quadratic ((C : R →+* R[X]) ∘ direction i) = 0
    rw [map_direction, quadratic_direction]
  have h : quadratic (x + (X : R[X]) • u) = polar x ones x + X * (polar x ones u + polar u ones x) := by
    simp only [quadratic, polar, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at hq ⊢
    rw [hq]
    ring
  change (quadratic (x + (X : R[X]) • u)).natDegree ≤ 1
  rw [h]
  have he : (C : R →+* R[X]) ∘ (ones : Vec R) = ones := map_ones C
  have hpol (a b : Vec R) : polar (C ∘ a) (C ∘ (ones : Vec R)) (C ∘ b) = C (polar a ones b) :=
    (map_polar C a ones b).symm
  change (polar (C ∘ g) ones (C ∘ g) + (X : R[X]) *
    (polar (C ∘ g) ones (C ∘ direction i) + polar (C ∘ direction i) ones (C ∘ g))).natDegree ≤ 1
  rw [← he, hpol, hpol, hpol]
  compute_degree

section Determinant

variable {R n : Type*} [CommRing R] [DecidableEq n] [Fintype n] {r : ℕ}

private theorem det_natDegree_of_columns (A : Matrix n n R[X]) (d : n → ℕ)
    (h : ∀ i j, (A i j).natDegree ≤ d j) : A.det.natDegree ≤ ∑ j, d j := by
  rw [Matrix.det_apply']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have hprod : (∏ j, A (σ j) j).natDegree ≤ ∑ j, d j :=
    (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum (fun j _ => h (σ j) j))
  exact (Polynomial.natDegree_mul_le).trans (by simpa only [Polynomial.natDegree_intCast, zero_add] using hprod)

private noncomputable def augmented (A : Matrix n n R) (L : Matrix n (Fin r) R)
    (B : Matrix (Fin r) n R) : Matrix (n ⊕ Fin r) (n ⊕ Fin r) R[X] :=
  Matrix.fromBlocks (A.map C) (-((X : R[X]) • L.map C)) (B.map C) 1

private theorem det_augmented (A : Matrix n n R) (L : Matrix n (Fin r) R) (B : Matrix (Fin r) n R) :
    (augmented A L B).det = (A.map C + (X : R[X]) • (L * B).map C).det := by
  let T : Matrix (n ⊕ Fin r) (n ⊕ Fin r) R[X] := Matrix.fromBlocks 1 0 (-(B.map C)) 1
  have hT : T.det = 1 := by simp [T]
  have hmul : augmented A L B * T =
      Matrix.fromBlocks (A.map C + (X : R[X]) • (L * B).map C) (-((X : R[X]) • L.map C)) 0 1 := by
    simp [augmented, T, Matrix.fromBlocks_multiply, Matrix.map_mul, Matrix.smul_mul]
  have h := congrArg Matrix.det hmul
  simpa only [Matrix.det_mul, hT, mul_one, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one] using h

private def degreeBound : n ⊕ (Fin r) → ℕ
  | .inl _ => 0
  | .inr _ => 1

omit [DecidableEq n] in
private theorem sum_degreeBound : ∑ j : n ⊕ (Fin r), degreeBound j = r := by
  simp [Fintype.sum_sum_type, degreeBound]

omit [DecidableEq n] [Fintype n] in
private theorem augmented_degreeBound (A : Matrix n n R) (L : Matrix n (Fin r) R)
    (B : Matrix (Fin r) n R) (i j : n ⊕ Fin r) :
    (augmented A L B i j).natDegree ≤ degreeBound j := by
  cases i <;> cases j <;>
    simp only [augmented, degreeBound, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, Matrix.one_apply]
  · simp
  · compute_degree
  · simp
  · split_ifs <;> simp

private theorem affine_det_natDegree (A : Matrix n n R) (L : Matrix n (Fin r) R)
    (B : Matrix (Fin r) n R) :
    (A.map C + (X : R[X]) • (L * B).map C).det.natDegree ≤ r := by
  rw [← det_augmented]
  simpa only [sum_degreeBound] using det_natDegree_of_columns _ _ (augmented_degreeBound A L B)

private theorem affine_det_natDegree_drop (A : Matrix n n R) (L : Matrix n (Fin r) R)
    (B : Matrix (Fin r) n R) (v : n → R) (c : Fin r → R) (j : n) (hj : v j = 1)
    (hA : A *ᵥ v = L *ᵥ c) (hB : B *ᵥ v = 0) :
    (A.map C + (X : R[X]) • (L * B).map C).det.natDegree ≤ r - 1 := by
  rw [← det_augmented]
  let Q := augmented A L B
  let w : n ⊕ Fin r → R[X] := Sum.elim ((X : R[X]) • (C ∘ v)) (C ∘ c)
  let col : n ⊕ Fin r → R[X] := Sum.elim 0 (C ∘ c)
  have hw : Q *ᵥ w = col := by
    have hl : w ∘ Sum.inl = (X : R[X]) • (C ∘ v) := rfl
    have hr : w ∘ Sum.inr = C ∘ c := rfl
    change (augmented A L B) *ᵥ w = col
    rw [augmented, Matrix.fromBlocks_mulVec, hl, hr]
    have hz : (C : R →+* R[X]) ∘ (0 : Fin r → R) = 0 := by funext a; simp
    simp only [Matrix.neg_mulVec, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← map_mulVec', hA, hB, hz, smul_zero, zero_add, add_neg_cancel, col]
  have hsum : (fun i => ∑ k, w k • Q i k) = col := by
    rw [← hw]
    funext i
    simp only [Matrix.mulVec, dotProduct, smul_eq_mul, mul_comm]
  have hd : (Q.updateCol (.inl j) col).det = X * Q.det := by
    rw [← hsum, Matrix.det_updateCol_sum]
    simp [w, hj]
  have hb : (Q.updateCol (.inl j) col).det.natDegree ≤ r := by
    have hbound a b : ((Q.updateCol (.inl j) col) a b).natDegree ≤ degreeBound b := by
      by_cases he : b = .inl j
      · subst b
        cases a <;> simp [col, degreeBound]
      · rw [Matrix.updateCol_ne he]
        exact augmented_degreeBound A L B a b
    simpa only [sum_degreeBound] using det_natDegree_of_columns _ _ hbound
  change Q.det.natDegree ≤ r - 1
  by_cases hz : Q.det = 0
  · simp [hz]
  · have : Nontrivial R := by
      rcases subsingleton_or_nontrivial R with hR | hR
      · exact False.elim (hz (Subsingleton.elim _ _))
      · exact hR
    rw [hd, Polynomial.natDegree_X_mul hz] at hb
    omega

end Determinant

private theorem coeff_coeff_swap {R : Type*} [CommRing R] (P : R[X][X]) (a b : ℕ) :
    ((Bivariate.swap P).coeff a).coeff b = (P.coeff b).coeff a := by
  induction P using Polynomial.induction_on' with
  | add x y hx hy => simp only [map_add, Polynomial.coeff_add, hx, hy]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add x y hx hy => simp only [map_add, Polynomial.coeff_add, hx, hy]
    | monomial m c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases ha : m = a <;> by_cases hb : n = b <;> simp [Polynomial.coeff_monomial, ha, hb]

private theorem swapped_pencil {R : Type*} [CommRing R] (g : Vec R) (i : Fin 13) :
    (pencil (alongAxis g i)).map (Bivariate.swap (R := R)).toRingEquiv.toRingHom =
      (pencil g).map C + (X : R[X][X]) • ((-(hessian (direction (R := R) i))).map C).map C := by
  have hShift : (shift : Mat R[X]) = (shift : Mat R).map C := by
    change hessian (ones : Vec R[X]) = (hessian (ones : Vec R)).map C
    rw [map_hessian, map_ones]
  have hH : hessian (alongAxis g i) = (hessian g).map C + (X : R[X]) • (hessian (direction i)).map C := by
    rw [alongAxis, hessian_add, hessian_smul, ← map_hessian, ← map_hessian]
  apply Matrix.ext
  intro p q
  have hcoe (P : R[X][X]) : (Bivariate.swap (R := R)).toRingEquiv.toRingHom P = Bivariate.swap P := rfl
  simp only [pencil, hShift, hH, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, map_sub, map_mul, map_add,
    hcoe, Bivariate.swap_X, Bivariate.swap_Y, Bivariate.swap_C_C, map_neg]
  ring

/-- Every height coefficient of the full Hessian determinant has ordinary-axis degree at most four. -/
theorem height_coeff_natDegree_alongAxis {R : Type*} [CommRing R] (g : Vec R) (i : Fin 13) (j : ℕ) :
    ((pencil (alongAxis g i)).det.coeff j).natDegree ≤ 4 := by
  let f := (Bivariate.swap (R := R)).toRingEquiv.toRingHom
  have h := RingHom.map_det f (pencil (alongAxis g i))
  change Bivariate.swap (pencil (alongAxis g i)).det = ((pencil (alongAxis g i)).map f).det at h
  have hb : (Bivariate.swap (pencil (alongAxis g i)).det).natDegree ≤ 4 := by
    rw [h, swapped_pencil, hessian_factor i, ← Matrix.neg_mul, Matrix.map_mul]
    exact affine_det_natDegree _ _ _
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => ?_)
  rw [← coeff_coeff_swap]
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hb.trans_lt hk), Polynomial.coeff_zero]

private def embed (i : Fin 9) : Fin 14 := ⟨i.val + 4, by omega⟩

private def kernelColumns {R : Type*} [CommRing R] : Matrix (Fin 14) (Fin 9) R :=
  (SpectralHeight.basis : Mat R).submatrix id embed

private theorem compression_eq {R : Type*} [CommRing R] (g : Vec R) :
    compression g = ((kernelColumns (R := R))ᵀ * hessian g : Matrix (Fin 9) (Fin 14) R) *
      kernelColumns (R := R) := by
  change ((SpectralHeight.basisᵀ * hessian g * SpectralHeight.basis : Mat R).submatrix embed embed) = _
  rw [Matrix.submatrix_mul _ _ embed id embed Function.bijective_id,
    Matrix.submatrix_mul _ _ embed id id Function.bijective_id]
  rfl

private theorem map_basis' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (SpectralHeight.basis : Mat R).map f = (SpectralHeight.basis : Mat S) := by
  ext i j
  simp only [SpectralHeight.basis, Matrix.map_apply, Int.coe_castRingHom, map_intCast]

private theorem map_kernelColumns {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (kernelColumns (R := R)).map f = kernelColumns (R := S) := by
  ext i j
  simp only [kernelColumns, SpectralHeight.basis, Matrix.submatrix_apply,
    Matrix.map_apply, Int.coe_castRingHom, map_intCast]

private theorem map_compression' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (g : Vec R) :
    (compression g).map f = compression (f ∘ g) := by
  unfold compression
  simp only [← Matrix.submatrix_map, Matrix.map_mul, Matrix.transpose_map, map_basis', map_hessian]

private theorem compression_alongAxis {R : Type*} [CommRing R] (g : Vec R) (i : Fin 13) :
    compression (alongAxis g i) = (compression g).map C + (X : R[X]) • (compression (direction i)).map C := by
  rw [map_compression', map_compression']
  simp only [alongAxis, compression_eq, hessian_add, hessian_smul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

private def compressedLeft {R : Type*} [CommRing R] (i : Fin 13) : Matrix (Fin 9) (Fin 4) R :=
  (kernelColumns (R := R))ᵀ * (leftFactor i).map (Int.castRingHom R)

private def compressedRight {R : Type*} [CommRing R] (i : Fin 13) : Matrix (Fin 4) (Fin 9) R :=
  (rightFactor i).map (Int.castRingHom R) * kernelColumns (R := R)

private theorem compression_factor_four {R : Type*} [CommRing R] (i : Fin 13) :
    compression (direction i : Vec R) = compressedLeft i * compressedRight i := by
  let E := kernelColumns (R := R)
  let L := (leftFactor i).map (Int.castRingHom R)
  let B := (rightFactor i).map (Int.castRingHom R)
  rw [compression_eq, hessian_factor i]
  change (Eᵀ * (L * B) : Matrix (Fin 9) (Fin 14) R) * E =
    (Eᵀ * L : Matrix (Fin 9) (Fin 4) R) * (B * E : Matrix (Fin 4) (Fin 9) R)
  rw [← Matrix.mul_assoc Eᵀ L B, Matrix.mul_assoc (Eᵀ * L : Matrix (Fin 9) (Fin 4) R) B E]

private def singletonAxis (i : Fin 13) : Prop := 3 ≤ i.val ∧ i.val ≤ 6

private instance : DecidablePred singletonAxis := fun _ => inferInstanceAs (Decidable (_ ∧ _))

private def compressionPivot : Fin 13 → Fin 2 → Fin 9 :=
  ![
    ![3, 4],
    ![4, 5],
    ![5, 7],
    ![0, 0],
    ![0, 0],
    ![0, 0],
    ![0, 0],
    ![0, 2],
    ![1, 6],
    ![2, 3],
    ![0, 1],
    ![0, 6],
    ![1, 2]]

private def compressionPivotInverse : Fin 13 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![
    !![0, -1; -1, -2],
    !![2, 1; 1, 0],
    !![0, -1; -1, 0],
    0,
    0,
    0,
    0,
    !![0, 1; 1, 0],
    !![2, 1; 1, 0],
    !![0, 1; 1, 0],
    !![2, 1; 1, 0],
    !![0, 1; 1, 0],
    !![0, 1; 1, 0]]

private def compressionLeft (i : Fin 13) : Matrix (Fin 9) (Fin 2) ℤ :=
  (compression (direction i)).submatrix id (compressionPivot i)

private def compressionRight (i : Fin 13) : Matrix (Fin 2) (Fin 9) ℤ :=
  compressionPivotInverse i * (compression (direction i)).submatrix (compressionPivot i) id

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem compression_factor_two_int (i : Fin 13) : ¬ singletonAxis i →
    compression (direction i) = compressionLeft i * compressionRight i := by
  fin_cases i <;> decide +kernel

private theorem compression_factor_two {R : Type*} [CommRing R] (i : Fin 13) (hi : ¬ singletonAxis i) :
    compression (direction i) = (compressionLeft i).map (Int.castRingHom R) *
      (compressionRight i).map (Int.castRingHom R) := by
  have h := congrArg (fun A : Matrix (Fin 9) (Fin 9) ℤ => A.map (Int.castRingHom R))
    (compression_factor_two_int i hi)
  simpa only [map_compression', map_direction, Matrix.map_mul] using h

private def singletonCoordinates (i : Fin 13) : Fin 9 → ℤ :=
  (![0, 0, 0, ![1,1,0,0,0,0,0,0,0], ![1,0,0,0,0,0,0,0,0], ![0,0,1,0,0,0,0,0,0],
    ![0,0,1,1,0,0,1,0,0], 0, 0, 0, 0, 0, 0] : Fin 13 → Fin 9 → ℤ) i

private def singletonIndex (i : Fin 13) : Fin 9 :=
  (![0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0] : Fin 13 → Fin 9) i

set_option maxRecDepth 10000 in
private theorem singleton_data_int (i : Fin 13) : singletonAxis i →
    kernelColumns *ᵥ singletonCoordinates i = direction i ∧
      singletonCoordinates i (singletonIndex i) = 1 ∧
      rightFactor i *ᵥ direction i = 0 := by
  fin_cases i <;> decide +kernel

/-- The compression determinant has ordinary-axis degree at most three. -/
theorem compression_det_natDegree_alongAxis {R : Type*} [CommRing R] (g : Vec R) (i : Fin 13) :
    (compression (alongAxis g i)).det.natDegree ≤ 3 := by
  rw [compression_alongAxis]
  by_cases hi : singletonAxis i
  · let f := Int.castRingHom R
    let B := (rightFactor i).map f
    let v := f ∘ singletonCoordinates i
    obtain ⟨hvZ, hjZ, hBZ⟩ := singleton_data_int i hi
    have hv := congrArg (fun w => f ∘ w) hvZ
    rw [map_mulVec', map_kernelColumns, map_direction] at hv
    change kernelColumns *ᵥ v = direction i at hv
    have hj : v (singletonIndex i) = 1 := by simp [v, hjZ]
    have hB := congrArg (fun w => f ∘ w) hBZ
    rw [map_mulVec', map_direction] at hB
    change B *ᵥ direction i = f ∘ (0 : Fin 4 → ℤ) at hB
    have hB' : compressedRight i *ᵥ v = 0 := by
      change ((B * kernelColumns (R := R) : Matrix (Fin 4) (Fin 9) R) *ᵥ v) = 0
      rw [← Matrix.mulVec_mulVec, hv, hB]
      funext j
      exact map_zero f
    have hA : compression g *ᵥ v = compressedLeft i *ᵥ (B *ᵥ g) := by
      rw [compression_eq, ← Matrix.mulVec_mulVec, hv, ← Matrix.mulVec_mulVec,
        hessian_mulVec_swap, hessian_factor i]
      simp only [compressedLeft, Matrix.mulVec_mulVec, Matrix.mul_assoc, B, f]
    rw [compression_factor_four i]
    exact affine_det_natDegree_drop _ _ _ v (B *ᵥ g) (singletonIndex i) hj hA hB'
  · rw [compression_factor_two i hi]
    exact (affine_det_natDegree _ _ _).trans (by decide : 2 ≤ 3)

private def combineTerms {S : Type*} [CommRing S] (k c d₀ d₁ d₂ w : S) : S :=
  27 * k ^ 2 * d₀ + 9 * c * k * d₁ + 3 * c ^ 2 * d₂ + c ^ 3 * w

private theorem eliminant_eq_combineTerms {S : Type*} [CommRing S] (g : Vec S) :
    eliminant g = combineTerms (quadratic g) (cubic g) ((pencil g).det.coeff 0)
      ((pencil g).det.coeff 1) ((pencil g).det.coeff 2) (compression g).det := rfl

private theorem combineTerms_natDegree {R : Type*} [CommRing R] (k c d₀ d₁ d₂ w : R[X])
    (hk : k.natDegree ≤ 1) (hc : c.natDegree ≤ 1)
    (hd₀ : d₀.natDegree ≤ 4) (hd₁ : d₁.natDegree ≤ 4) (hd₂ : d₂.natDegree ≤ 4)
    (hw : w.natDegree ≤ 3) : (combineTerms k c d₀ d₁ d₂ w).natDegree ≤ 6 := by
  have h0 : (27 * k ^ 2 * d₀).natDegree ≤ 6 :=
    natDegree_mul_le_of_le (natDegree_mul_le_of_le (Polynomial.natDegree_ofNat 27).le
      (natDegree_pow_le_of_le hk 2)) hd₀
  have h1 : (9 * c * k * d₁).natDegree ≤ 6 :=
    natDegree_mul_le_of_le (natDegree_mul_le_of_le
      (natDegree_mul_le_of_le (Polynomial.natDegree_ofNat 9).le hc) hk) hd₁
  have h2 : (3 * c ^ 2 * d₂).natDegree ≤ 6 :=
    natDegree_mul_le_of_le (natDegree_mul_le_of_le (Polynomial.natDegree_ofNat 3).le
      (natDegree_pow_le_of_le hc 2)) hd₂
  have h3 : (c ^ 3 * w).natDegree ≤ 6 := natDegree_mul_le_of_le (natDegree_pow_le_of_le hc 3) hw
  exact natDegree_add_le_of_le (d := 6) (natDegree_add_le_of_le (natDegree_add_le_of_le h0 h1) h2) h3

/-- For each ordinary axis, the specialized height eliminant has degree at most six.
The coefficient ring can itself contain unrestricted polynomial coordinates. -/
theorem eliminant_natDegree_alongAxis {R : Type*} [CommRing R] (g : Vec R) (i : Fin 13) :
    (eliminant (alongAxis g i)).natDegree ≤ 6 := by
  rw [eliminant_eq_combineTerms]
  exact combineTerms_natDegree _ _ _ _ _ _ (quadratic_natDegree_alongAxis g i)
    (cubic_natDegree_alongAxis g i) (height_coeff_natDegree_alongAxis g i 0)
    (height_coeff_natDegree_alongAxis g i 1) (height_coeff_natDegree_alongAxis g i 2)
    (compression_det_natDegree_alongAxis g i)

end OMA.MDO4.EliminantAxisDegree
