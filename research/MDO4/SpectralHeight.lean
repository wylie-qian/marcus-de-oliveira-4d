import MDO4.SpectralCubic

/-! A fixed integral basis and the cubic degree bound for the matching
Hessian determinant as a polynomial in the common height. -/

namespace OMA.MDO4.SpectralHeight

open scoped BigOperators Matrix Polynomial
open Matrix Polynomial SpectralMatching SpectralCubic

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

private abbrev Vec (K : Type*) := Fin 14 → K
private abbrev Mat (K : Type*) := Matrix (Fin 14) (Fin 14) K

/-- The Hessian direction of a simultaneous change of every spectral height. -/
def shift {K : Type*} [CommRing K] : Mat K := hessian (ones : Vec K)

private def basisZ : Mat ℤ :=
  !![1, 0, 0, 0, 1, 0, 1, 0, 0, -1, 0, -1, 1, 1;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 0, 0, 0, 1, 0, 1, 0, -1, 0, 0, 0, 1;
    0, 0, 1, 0, 0, 1, 0, 1, 0, -1, -1, 1, 0, 1;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, -1, 1;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def inverseZ : Mat ℤ :=
  !![1, -1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1, -1, 0;
    0, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 1, -1, 0, 0, -1, 0, 1, 1, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, -1, 1, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def pivot : Fin 4 → Fin 14 := ![0,2,3,6]

private theorem basis_inverseZ : basisZ * inverseZ = 1 := by decide +kernel

private theorem basis_lastZ : ∀ i, basisZ i 13 = 1 := by decide +kernel

private theorem shift_kernelZ : ∀ (i j : Fin 14), 4 ≤ j.val → ((shift : Mat ℤ) * basisZ) i j = 0 := by
  decide +kernel

private theorem shift_pivotZ : ((shift : Mat ℤ).submatrix pivot pivot).det = 1 := by
  decide +kernel

/-- An integral basis with four columns complementary to the height kernel and `ones` last. -/
def basis {K : Type*} [CommRing K] : Mat K := basisZ.map (Int.castRingHom K)

/-- Recover the coordinates in `basis`. -/
def inverseBasis {K : Type*} [CommRing K] : Mat K := inverseZ.map (Int.castRingHom K)

theorem basis_inverse {K : Type*} [CommRing K] : (basis : Mat K) * inverseBasis = 1 := by
  rw [basis, inverseBasis, ← Matrix.map_mul, basis_inverseZ]
  exact ((Int.castRingHom K).mapMatrix : Mat ℤ →+* Mat K).map_one

private theorem shift_cast (K : Type*) [CommRing K] :
    (shift : Mat ℤ).map (Int.castRingHom K) = (shift : Mat K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shift, ones, hessian] <;> ring

theorem basis_last {K : Type*} [CommRing K] : (basis : Mat K).col 13 = ones := by
  funext i
  simp [basis, ones, Matrix.col_apply, basis_lastZ]

private theorem shift_kernel {K : Type*} [CommRing K] (i j : Fin 14) (hj : 4 ≤ j.val) :
    ((shift : Mat K) * (basis : Mat K) : Mat K) i j = 0 := by
  rw [← shift_cast K, basis, ← Matrix.map_mul, Matrix.map_apply, shift_kernelZ i j hj]
  exact map_zero _

private theorem shift_pivot (K : Type*) [CommRing K] : ((shift : Mat K).submatrix pivot pivot).det = 1 := by
  rw [← shift_cast K, Matrix.submatrix_map]
  change ((Int.castRingHom K).mapMatrix ((shift : Mat ℤ).submatrix pivot pivot)).det = 1
  rw [← RingHom.map_det, shift_pivotZ, map_one]

/-- The constant height direction has rank four over every field. -/
theorem shift_rank {K : Type*} [Field K] : (shift : Mat K).rank = 4 := by
  apply le_antisymm
  · have hd : (basis : Mat K).det ≠ 0 := by
      intro hz
      have h := congrArg Matrix.det (basis_inverse (K := K))
      rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at h
      exact zero_ne_one h
    rw [← Matrix.rank_mul_eq_left_of_det_ne_zero basis shift hd, ← Matrix.rank_transpose]
    let s := Finset.univ.filter (fun j : Fin 14 => j.val < 4)
    have hs : s.card = 4 := by decide
    rw [← hs]
    apply Matrix.rank_le_card_of_support_subset
    apply Function.support_subset_iff'.mpr
    intro j hj
    have hj' : 4 ≤ j.val := by simpa [s] using hj
    funext i
    exact shift_kernel (K := K) i j hj'
  · have hd : ((shift : Mat K).submatrix pivot pivot).det ≠ 0 := by rw [shift_pivot]; exact one_ne_zero
    have h := Matrix.rank_submatrix_le (shift : Mat K) pivot pivot
    rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at h
    exact h

/-- The matching Hessian pencil over the polynomial ring in the common height. -/
noncomputable def pencil {K : Type*} [CommRing K] (g : Vec K) : Mat K[X] :=
  (X : K[X]) • (shift : Mat K).map C - (hessian g).map C

/-- The height pencil after a congruence by the integral basis. -/
noncomputable def inBasis {K : Type*} [CommRing K] (g : Vec K) : Mat K[X] :=
  (X : K[X]) • ((basis : Mat K)ᵀ * shift * basis).map C -
    ((basis : Mat K)ᵀ * hessian g * basis).map C

theorem inBasis_eq {K : Type*} [CommRing K] (g : Vec K) :
    inBasis g = ((basis : Mat K).map C)ᵀ * pencil g * (basis : Mat K).map C := by
  simp only [inBasis, pencil, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.map_mul]
  rfl

theorem transformed_shift_kernel {K : Type*} [CommRing K]
    (i j : Fin 14) (hj : 4 ≤ j.val) :
    ((basis : Mat K)ᵀ * (shift : Mat K) * (basis : Mat K) : Mat K) i j = 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp [fun k => shift_kernel (K := K) k j hj]

theorem transformed_shift_last {K : Type*} [CommRing K] (j : Fin 14) :
    ((basis : Mat K)ᵀ * (shift : Mat K) * (basis : Mat K) : Mat K) 13 j = 0 := by
  let A : Mat K := (basis : Mat K)ᵀ * shift * basis
  have hs : A.transpose = A := by
    unfold A
    simp [Matrix.transpose_mul, shift, hessian_transpose, Matrix.mul_assoc]
  have he := congrArg (fun A : Mat K => A j 13) hs
  change A 13 j = A j 13 at he
  unfold A at he
  rw [transformed_shift_kernel (K := K) j 13 (by decide)] at he
  exact he

theorem transformed_hessian_last {K : Type*} [CommRing K] (g : Vec K) (j : Fin 14)
    (hj : 4 ≤ j.val) : ((basis : Mat K)ᵀ * hessian g * (basis : Mat K) : Mat K) 13 j = 0 := by
  let col := (basis : Mat K).col j
  have hcol : (shift : Mat K) *ᵥ col = 0 := by
    funext i
    exact shift_kernel (K := K) i j hj
  have he : ((basis : Mat K)ᵀ * hessian g * (basis : Mat K) : Mat K) 13 j =
      polar ((basis : Mat K).col 13) g col := by
    rw [Matrix.mul_assoc]
    rfl
  rw [he, basis_last, polar_exchange_last ones g col, polar_exchange_outer ones col g,
    polar_exchange_last g col ones]
  change g ⬝ᵥ ((shift : Mat K) *ᵥ col) = 0
  rw [hcol, dotProduct_zero]

private theorem basis_det_sqZ : basisZ.det ^ 2 = 1 := by
  have h := congrArg Matrix.det basis_inverseZ
  rw [Matrix.det_mul, Matrix.det_one] at h
  obtain h₁ | h₁ := Int.isUnit_eq_one_or (IsUnit.of_mul_eq_one _ h)
  · rw [h₁, one_pow]
  · rw [h₁]; norm_num

private theorem det_of_congruence {K ι : Type*} [CommRing K] [DecidableEq ι] [Fintype ι]
    (A E : Matrix ι ι K) (hE : E.det ^ 2 = 1) : (Eᵀ * A * E).det = A.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  calc
    _ = E.det ^ 2 * A.det := by ring
    _ = _ := by rw [hE, one_mul]

/-- The integral congruence preserves the determinant polynomial. -/
theorem determinant_inBasis {K : Type*} [CommRing K] (g : Vec K) : (inBasis g).det = (pencil g).det := by
  have he : ((basis : Mat K).map C).det ^ 2 = 1 := by
    change (C.mapMatrix ((Int.castRingHom K).mapMatrix basisZ)).det ^ 2 = 1
    rw [← RingHom.map_det, ← RingHom.map_det, ← map_pow, ← map_pow, basis_det_sqZ, map_one, map_one]
  rw [inBasis_eq]
  exact det_of_congruence _ _ he

private abbrev firstColumns : Fin 4 → Fin 14 := Fin.castLE (by decide : 4 ≤ 14)

private theorem transformed_shift_firstZ :
    ((basisZᵀ * (shift : Mat ℤ) * basisZ).submatrix firstColumns firstColumns).det = 1 := by
  decide +kernel

/-- The four-by-four height block in the integral basis has determinant one. -/
theorem transformed_shift_first (K : Type*) [CommRing K] :
    (((basis : Mat K)ᵀ * (shift : Mat K) * basis).submatrix
      (Fin.castLE (by decide : 4 ≤ 14)) (Fin.castLE (by decide : 4 ≤ 14))).det = 1 := by
  rw [basis, ← shift_cast K, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul,
    Matrix.submatrix_map]
  change ((Int.castRingHom K).mapMatrix
    ((basisZᵀ * (shift : Mat ℤ) * basisZ).submatrix firstColumns firstColumns)).det = 1
  rw [← RingHom.map_det, transformed_shift_firstZ, map_one]

private theorem entry_degree {K : Type*} [CommRing K] (g : Vec K) (i j : Fin 14) :
    (inBasis g i j).natDegree ≤ 1 := by
  simp only [inBasis, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  compute_degree

private theorem constant_column {K : Type*} [CommRing K] (g : Vec K) (i j : Fin 14)
    (hj : 4 ≤ j.val) : (inBasis g i j).natDegree = 0 := by
  simp only [inBasis, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    transformed_shift_kernel (K := K) i j hj, map_zero, mul_zero, zero_sub,
    Polynomial.natDegree_neg, Polynomial.natDegree_C]

private theorem constant_last_row {K : Type*} [CommRing K] (g : Vec K) (j : Fin 14) :
    (inBasis g 13 j).natDegree = 0 := by
  simp only [inBasis, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    transformed_shift_last (K := K), map_zero, mul_zero, zero_sub,
    Polynomial.natDegree_neg, Polynomial.natDegree_C]

private theorem zero_last_row {K : Type*} [CommRing K] (g : Vec K) (j : Fin 14)
    (hj : 4 ≤ j.val) : inBasis g 13 j = 0 := by
  simp only [inBasis, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    transformed_shift_last (K := K), transformed_hessian_last g j hj, map_zero, mul_zero, sub_zero]

private theorem sum_other_three : ∀ j : Fin 14, j.val < 4 →
    (∑ i : Fin 14, if i.val < 4 ∧ i ≠ j then (1 : ℕ) else 0) = 3 := by
  decide +kernel

private theorem inBasis_degree {K : Type*} [CommRing K] (g : Vec K) : (inBasis g).det.natDegree ≤ 3 := by
  rw [Matrix.det_apply']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  let j := σ.symm (13 : Fin 14)
  have hjrow : σ j = 13 := σ.apply_symm_apply 13
  by_cases hj : j.val < 4
  · have hm : (∏ i, inBasis g (σ i) i).natDegree ≤ 3 := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      rw [← sum_other_three j hj]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i.val < 4
      · by_cases hij : i = j
        · simp [hij, hjrow, constant_last_row]
        · simpa [hi, hij] using entry_degree g (σ i) i
      · simp [hi, constant_column g (σ i) i (by omega)]
    exact (Polynomial.natDegree_mul_le).trans (by simpa only [Polynomial.natDegree_intCast, zero_add] using hm)
  · have hzero : (∏ i, inBasis g (σ i) i) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [hjrow]
      exact zero_last_row g j (by omega)
    simp [hzero]

private theorem degree_of_congruence {K ι : Type*} [CommRing K] [DecidableEq ι] [Fintype ι]
    {A B P R : Matrix ι ι K[X]}
    (hP : P * R = 1) (hB : B = Pᵀ * A * P) (hR : R.det.natDegree = 0)
    (h : B.det.natDegree ≤ 3) : A.det.natDegree ≤ 3 := by
  have he : A = Rᵀ * B * R := by
    symm
    rw [hB]
    calc
      _ = (P * R)ᵀ * A * (P * R) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = A := by rw [hP, Matrix.transpose_one, one_mul, mul_one]
  rw [he, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  calc
    _ ≤ (R.det * B.det).natDegree + R.det.natDegree := Polynomial.natDegree_mul_le
    _ ≤ (R.det.natDegree + B.det.natDegree) + R.det.natDegree :=
      Nat.add_le_add_right Polynomial.natDegree_mul_le _
    _ ≤ 3 := by simpa only [hR, zero_add, add_zero] using h

private theorem degree_constant_det {K ι : Type*} [CommRing K] [DecidableEq ι] [Fintype ι]
    (A : Matrix ι ι K) :
    (A.map C).det.natDegree = 0 := by
  change (C.mapMatrix A).det.natDegree = 0
  rw [← RingHom.map_det]
  exact Polynomial.natDegree_C _

/-- The determinant has degree at most three in the height, for every gap.
In the integral basis, row 13 uses one of the four columns with height terms
in each nonzero Leibniz term, and the entry in that row is constant. -/
theorem determinant_degree {K : Type*} [CommRing K] (g : Vec K) : (pencil g).det.natDegree ≤ 3 := by
  have hi : (basis : Mat K).map C * (inverseBasis : Mat K).map C = 1 := by
    rw [← Matrix.map_mul, basis_inverse]
    exact map_one (C.mapMatrix)
  exact degree_of_congruence hi (inBasis_eq g) (degree_constant_det inverseBasis) (inBasis_degree g)

/-- Evaluating the determinant polynomial gives the matching Hessian at that height. -/
theorem determinant_eval {K : Type*} [CommRing K] (g : Vec K) (m : K) :
    (pencil g).det.eval m = (hessian (m • ones - g)).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  have hn : hessian (-g) = -hessian g := by
    simpa only [neg_one_smul] using hessian_smul (-1 : K) g
  rw [sub_eq_add_neg, hessian_add, hessian_smul, hn]
  ext i j
  simp [pencil, shift]
  ring

end OMA.MDO4.SpectralHeight
