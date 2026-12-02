import MDO4.SpectralHeight
import Mathlib.Algebra.MvPolynomial.Equiv

/-! The top height coefficient of the matching Hessian has a quadratic
factor, which clears the common-height denominator by a polynomial. -/

namespace OMA.MDO4.SpectralEliminant

open scoped BigOperators Matrix Polynomial
open Matrix Polynomial SpectralMatching SpectralCubic SpectralHeight

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

private abbrev Vec (R : Type*) := Fin 14 → R
private abbrev Mat (R : Type*) := Matrix (Fin 14) (Fin 14) R

private abbrev top : Fin 4 → Fin 14 := Fin.castLE (by decide : 4 ≤ 14)

private def middle (i : Fin 9) : Fin 14 := ⟨i.val + 4, by omega⟩

private def splitIndex : Fin 4 ⊕ (Fin 9 ⊕ Unit) → Fin 14
  | .inl i => top i
  | .inr (.inl i) => middle i
  | .inr (.inr _) => 13

private noncomputable def splitEquiv : Fin 4 ⊕ (Fin 9 ⊕ Unit) ≃ Fin 14 :=
  Equiv.ofBijective splitIndex (by decide +kernel)

private abbrev adaptedShift {R : Type*} [CommRing R] : Mat R :=
  (basis : Mat R)ᵀ * shift * basis

private abbrev adaptedHessian {R : Type*} [CommRing R] (g : Vec R) : Mat R :=
  (basis : Mat R)ᵀ * hessian g * basis

private abbrev adaptedCoordinates {R : Type*} [CommRing R] (g : Vec R) : Vec R := inverseBasis *ᵥ g

/-- Compression of the gap Hessian to the nine kernel directions complementary to `ones`. -/
def compression {R : Type*} [CommRing R] (g : Vec R) : Matrix (Fin 9) (Fin 9) R :=
  (adaptedHessian g).submatrix middle middle

private theorem recover {R : Type*} [CommRing R] (g : Vec R) : basis *ᵥ adaptedCoordinates g = g := by
  rw [Matrix.mulVec_mulVec, basis_inverse, Matrix.one_mulVec]

private theorem last_column {R : Type*} [CommRing R] (g : Vec R) :
    (adaptedHessian g).col 13 = (adaptedShift : Mat R) *ᵥ adaptedCoordinates g := by
  calc
    _ = (basis : Mat R)ᵀ *ᵥ (hessian g *ᵥ (basis : Mat R).col 13) := by
      rw [Matrix.mulVec_mulVec]
      rfl
    _ = (basis : Mat R)ᵀ *ᵥ (shift *ᵥ g) := by rw [basis_last, hessian_mulVec_swap]; rfl
    _ = _ := by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, recover]

private theorem last_pairing {R : Type*} [CommRing R] (g : Vec R) :
    (adaptedHessian g *ᵥ adaptedCoordinates g) 13 = quadratic g := by
  rw [← Matrix.mulVec_mulVec, recover, ← Matrix.mulVec_mulVec]
  change (basis : Mat R).col 13 ⬝ᵥ (hessian g *ᵥ g) = quadratic g
  rw [basis_last]
  change polar ones g g = polar g ones g
  rw [polar_exchange_outer ones g g, polar_exchange_last g g ones]

private theorem lower_shift {R : Type*} [CommRing R] (i j : Fin 14) (hi : 4 ≤ i.val) :
    (adaptedShift : Mat R) i j = 0 := by
  have hs : (adaptedShift : Mat R)ᵀ = adaptedShift := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, shift, hessian_transpose,
      Matrix.mul_assoc]
  have he := congrArg (fun A : Mat R => A j i) hs
  change (adaptedShift : Mat R) i j = (adaptedShift : Mat R) j i at he
  rw [he]
  exact transformed_shift_kernel j i hi

private theorem coeff_prod_of_degree_bound {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (f : ι → R[X]) (d : ι → ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs j (hj : j ∈ s) := h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (h i (Finset.mem_insert_self _ _))
      ((Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum hs)), ih hs]

private theorem coeff_det_of_column_bounds {R ι : Type*} [CommRing R] [DecidableEq ι] [Fintype ι]
    (A : Matrix ι ι R[X]) (d : ι → ℕ) (h : ∀ i j, (A i j).natDegree ≤ d j) :
    A.det.coeff (∑ j, d j) = (Matrix.of (fun i j => (A i j).coeff (d j))).det := by
  rw [Matrix.det_apply', Polynomial.finsetSum_coeff, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.of_apply]
  rw [← map_intCast (Polynomial.C : R →+* R[X]), Polynomial.coeff_C_mul]
  rw [coeff_prod_of_degree_bound _ _ _ (fun j _ => h (σ j) j)]

private def columnBound (j : Fin 14) : ℕ := if j.val < 4 then 1 else 0

private theorem sum_columnBound : (∑ j : Fin 14, columnBound j) = 4 := by decide +kernel

private noncomputable def affinePencil {R ι : Type*} [CommRing R]
    (J A : Matrix ι ι R) : Matrix ι ι R[X] := (X : R[X]) • J.map C - A.map C

private noncomputable def replacePencilColumn {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (J A : Matrix ι ι R) (c : ι → R) (s : ι) : Matrix ι ι R[X] :=
  (affinePencil J A).updateCol s (fun i => -C ((A *ᵥ c) i))

private noncomputable def replaced {R : Type*} [CommRing R] (g : Vec R) : Mat R[X] :=
  replacePencilColumn adaptedShift (adaptedHessian g) (adaptedCoordinates g) 13

private theorem det_updateCol_of_weights {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (j : ι) (c u : ι → R) (h : ∀ i, (∑ k, c k • A i k) = u i) :
    (A.updateCol j u).det = c j * A.det := by
  rw [← funext h, Matrix.det_updateCol_sum, smul_eq_mul]

private theorem det_replace_pencil_column {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (J A : Matrix ι ι R) (c : ι → R) (s : ι) (hJ : J.col s = 0) (hA : A.col s = J *ᵥ c) :
    (replacePencilColumn J A c s).det = (X + C (c s)) * (affinePencil J A).det := by
  let P := affinePencil J A
  let weights (j : ι) := (if j = s then X else 0) + C (c j)
  have hsum (i : ι) : (∑ j, C (c j) * P i j) = X * C ((J *ᵥ c) i) - C ((A *ᵥ c) i) := by
    calc
      _ = ∑ j, (X * C (J i j * c j) - C (A i j * c j)) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [P, affinePencil, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
        ring
      _ = _ := by simp [Finset.sum_sub_distrib, Matrix.mulVec, dotProduct, map_sum, Finset.mul_sum]
  have hlast (i : ι) : P i s = -C ((J *ᵥ c) i) := by
    have hj := congrFun hJ i
    have ha := congrFun hA i
    change J i s = 0 at hj
    change A i s = (J *ᵥ c) i at ha
    simp only [P, affinePencil, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      hj, ha, map_zero, mul_zero, zero_sub]
  have hcol (i : ι) : (∑ j, weights j • P i j) = -C ((A *ᵥ c) i) := by
    simp only [weights, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hsum, hlast]
    ring
  change (P.updateCol s (fun i => -C ((A *ᵥ c) i))).det = (X + C (c s)) * P.det
  calc
    _ = weights s * P.det := det_updateCol_of_weights _ _ _ _ hcol
    _ = _ := by simp [weights]

private theorem replaced_det {R : Type*} [CommRing R] (g : Vec R) :
    (replaced g).det = (X + C (adaptedCoordinates g 13)) * (inBasis g).det := by
  have hJ : (adaptedShift : Mat R).col (13 : Fin 14) = 0 := by
    funext i
    change (adaptedShift : Mat R) i 13 = 0
    exact transformed_shift_kernel (K := R) i 13 (by decide)
  have h := det_replace_pencil_column (adaptedShift : Mat R) (adaptedHessian g)
    (adaptedCoordinates g) (13 : Fin 14) hJ (last_column g)
  have hp : affinePencil adaptedShift (adaptedHessian g) = inBasis g := rfl
  exact h.trans (congrArg (fun P : Mat R[X] => (X + C (adaptedCoordinates g 13)) * P.det) hp)

private def leadingMatrix {R : Type*} [CommRing R] (g : Vec R) : Mat R := Matrix.of fun i j =>
  if j.val < 4 then (adaptedShift : Mat R) i j else
    if j = 13 then -(adaptedHessian g *ᵥ adaptedCoordinates g) i else -adaptedHessian g i j

private theorem replaced_degree {R : Type*} [CommRing R] (g : Vec R) (i j : Fin 14) :
    (replaced g i j).natDegree ≤ columnBound j := by
  by_cases hj : j = 13
  · subst j
    simp [replaced, replacePencilColumn, columnBound, Matrix.updateCol_self]
  · by_cases ht : j.val < 4
    · simp only [replaced, replacePencilColumn, Matrix.updateCol_ne hj, columnBound, if_pos ht, affinePencil,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      compute_degree
    · simp only [replaced, replacePencilColumn, Matrix.updateCol_ne hj, columnBound, if_neg ht, affinePencil, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, transformed_shift_kernel i j (by omega : 4 ≤ j.val),
        map_zero, mul_zero, zero_sub, Polynomial.natDegree_neg, Polynomial.natDegree_C, le_rfl]

private theorem leadingMatrix_coeff {R : Type*} [CommRing R] (g : Vec R) :
    Matrix.of (fun i j => (replaced g i j).coeff (columnBound j)) = leadingMatrix g := by
  ext i j
  by_cases hj : j = 13
  · subst j
    simp [leadingMatrix, replaced, replacePencilColumn, columnBound, Matrix.updateCol_self]
  · by_cases ht : j.val < 4
    · simp only [leadingMatrix, Matrix.of_apply, columnBound, if_pos ht, replaced, replacePencilColumn,
        Matrix.updateCol_ne hj, affinePencil, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, Polynomial.coeff_sub]
      rw [show (1 : ℕ) = 0+1 from rfl, Polynomial.coeff_X_mul, Polynomial.coeff_C_zero, Polynomial.coeff_C]
      simp
    · simp only [leadingMatrix, Matrix.of_apply, columnBound, if_neg ht, replaced, replacePencilColumn,
        Matrix.updateCol_ne hj, affinePencil, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, if_neg hj,
        transformed_shift_kernel i j (by omega : 4 ≤ j.val), map_zero, mul_zero, zero_sub,
        Polynomial.coeff_neg, Polynomial.coeff_C_zero]

private theorem det_of_lower_zero {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (h : M.toBlocks₂₁ = 0) :
    M.det = M.toBlocks₁₁.det * M.toBlocks₂₂.det := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, h, Matrix.det_fromBlocks_zero₂₁]

private theorem leadingMatrix_det {R : Type*} [CommRing R] (g : Vec R) :
    (leadingMatrix g).det = quadratic g * (compression g).det := by
  let B := (leadingMatrix g).submatrix splitEquiv splitEquiv
  have htop : B.toBlocks₁₁ = (adaptedShift : Mat R).submatrix top top := by
    ext i j
    change leadingMatrix g (top i) (top j) = _
    simp [leadingMatrix]
  have hleft : B.toBlocks₂₁ = 0 := by
    ext i j
    change leadingMatrix g (splitIndex (Sum.inr i)) (top j) = 0
    rw [leadingMatrix, Matrix.of_apply, if_pos (show (top j).val < 4 from j.isLt)]
    apply lower_shift
    cases i with
    | inl i => exact Nat.le_add_left _ _
    | inr i => change 4 ≤ (13 : ℕ); decide
  have hW : B.toBlocks₂₂.toBlocks₁₁ = -compression g := by
    ext i j
    change leadingMatrix g (middle i) (middle j) = -adaptedHessian g (middle i) (middle j)
    have h₁ : ¬ (middle j).val < 4 := by simp [middle]
    have h₂ : middle j ≠ 13 := by intro h; have := congrArg Fin.val h; simp [middle] at this; omega
    simp [leadingMatrix, h₁, h₂]
  have hz : B.toBlocks₂₂.toBlocks₂₁ = 0 := by
    ext i j
    change leadingMatrix g 13 (middle j) = 0
    have h₁ : ¬ (middle j).val < 4 := by simp [middle]
    have h₂ : middle j ≠ 13 := by intro h; have := congrArg Fin.val h; simp [middle] at this; omega
    simp [leadingMatrix, h₁, h₂, transformed_hessian_last g (middle j) (by simp [middle])]
  have hc : B.toBlocks₂₂.toBlocks₂₂.det = -quadratic g := by
    rw [Matrix.det_unique]
    change leadingMatrix g 13 13 = -quadratic g
    change -(adaptedHessian g *ᵥ adaptedCoordinates g) 13 = -quadratic g
    rw [last_pairing]
  calc
    _ = B.det := (Matrix.det_submatrix_equiv_self splitEquiv (leadingMatrix g)).symm
    _ = _ := by
      rw [det_of_lower_zero _ hleft, htop, transformed_shift_first, one_mul,
        det_of_lower_zero _ hz, hW, hc, Matrix.det_neg, Fintype.card_fin]
      ring

/-- The cubic coefficient of the height determinant is the quadratic times the nine-dimensional
compression determinant. -/
theorem cubic_coefficient {R : Type*} [CommRing R] (g : Vec R) :
    (pencil g).det.coeff 3 = quadratic g * (compression g).det := by
  have hdeg : (inBasis g).det.natDegree ≤ 3 := by rw [determinant_inBasis]; exact determinant_degree g
  have h : (replaced g).det.coeff 4 = (inBasis g).det.coeff 3 := by
    rw [replaced_det, add_mul, Polynomial.coeff_add]
    rw [show (4 : ℕ) = 3+1 from rfl, Polynomial.coeff_X_mul]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (inBasis g).det.natDegree < 4)]
    ring
  have he := coeff_det_of_column_bounds (replaced g) columnBound (replaced_degree g)
  rw [sum_columnBound, leadingMatrix_coeff, leadingMatrix_det, h, determinant_inBasis] at he
  exact he

/-- The height-eliminated polynomial, scaled by 27 to keep integral coefficients. -/
noncomputable def eliminant {R : Type*} [CommRing R] (g : Vec R) : R :=
  27 * (quadratic g)^2 * (pencil g).det.coeff 0 +
  9 * cubic g * quadratic g * (pencil g).det.coeff 1 +
  3 * (cubic g)^2 * (pencil g).det.coeff 2 + (cubic g)^3 * (compression g).det

private theorem height_expansion {R : Type*} [CommRing R] (g : Vec R) (m : R) :
    (pencil g).det.eval m = (pencil g).det.coeff 0 + (pencil g).det.coeff 1 * m +
      (pencil g).det.coeff 2 * m^2 + (pencil g).det.coeff 3 * m^3 := by
  have hn : (pencil g).det.natDegree < 4 := Nat.lt_succ_iff.mpr (determinant_degree g)
  rw [Polynomial.eval_eq_sum_range' hn]
  simp [Finset.sum_range_succ]

/-- The common-height denominator clears with a quadratic square. -/
theorem eliminant_eq_scaled_det {K : Type*} [Field K] [CharZero K] (g : Vec K)
    (hK : quadratic g ≠ 0) : eliminant g = 27 * (quadratic g)^2 *
      (hessian ((cubic g / (3 * quadratic g)) • ones - g)).det := by
  rw [← determinant_eval, height_expansion, cubic_coefficient, eliminant]
  field_simp
  ring

/-- The eliminant vanishes for every matching gap of nonzero quadratic invariant. -/
theorem eliminant_zero_of_rank_two {g : Vec ℝ} (M : ℝ) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hr : A.rank ≤ 2) (hg : (fun i => (coordinates A i).re) = M • ones - g)
    (hK : quadratic g ≠ 0) : eliminant g = 0 := by
  have ⟨hc, hd⟩ := real_constraints_of_rank_le_two A hr
  rw [hg, cubic_negShift] at hc
  rw [hg] at hd
  have hm : cubic g / (3 * quadratic g) = M := by
    apply (div_eq_iff (mul_ne_zero (by norm_num) hK)).mpr
    linarith
  rw [eliminant_eq_scaled_det g hK, hm, hd, mul_zero]

end OMA.MDO4.SpectralEliminant
