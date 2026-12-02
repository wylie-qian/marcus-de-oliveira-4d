import MDO4.ReducedHeightData

/-! Integer evaluation with the height kernel columns descaled before elimination. -/

namespace OMA.MDO4.ReducedHeightValue

open scoped BigOperators Matrix
open Matrix SpectralMatching SpectralCubic SpectralHeight SpectralEliminant
open BlockGapCoordinates (exceptionalInt ordinaryInt)
open ExactDeterminant
open TripleKroneckerValue (gap cleared eliminant_eq_of_evaluate_cleared)

private abbrev Vec := Fin 14 → ℤ
private abbrev Mat := Matrix (Fin 14) (Fin 14) ℤ

private def rotate : Fin 14 ≃ Fin 14 where
  toFun i := i + 4
  invFun i := i - 4
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem rotate_kernel (j : Fin 14) (hj : j.val < 10) : 4 ≤ (rotate j).val := by
  revert j
  decide +kernel

private def adapted (A : Mat) : Mat :=
  (basisᵀ * A * basis).submatrix rotate rotate

private theorem det_adapted (A : Mat) : (adapted A).det = A.det := by
  have h := congrArg Matrix.det (basis_inverse (K := ℤ))
  rw [Matrix.det_mul, Matrix.det_one] at h
  have hs : (basis : Mat).det ^ 2 = 1 := by
    obtain hb | hb := Int.isUnit_eq_one_or (IsUnit.of_mul_eq_one _ h)
    · rw [hb, one_pow]
    · rw [hb]; norm_num
  unfold adapted
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  calc
    _ = (basis : Mat).det ^ 2 * A.det := by ring
    _ = _ := by rw [hs, one_mul]

private def adaptedHessian : Vec →ₗ[ℤ] Mat where
  toFun g := adapted (hessian g)
  map_add' x y := by
    ext i j
    simp [adapted, hessian_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' r g := by
    change adapted (hessian (r • g)) = r • adapted (hessian g)
    unfold adapted
    rw [hessian_smul, Matrix.mul_smul, Matrix.smul_mul]
    rfl

private def e : Vec := fun j => exceptionalInt (basisIndex j)
private def axis (a : Fin 13) : Vec := fun j => ordinaryInt a (basisIndex j)

private theorem gap_eq {s : ℕ} (axes : Fin s → Fin 13) (x : Fin s → ℤ) :
    gap axes x = e + ∑ a, x a • axis (axes a) := by
  funext j
  simp [gap, e, axis, Finset.sum_apply]

private theorem adapted_shift_zero (i j : Fin 14) (hj : j.val < 10) :
    adapted shift i j = 0 :=
  transformed_shift_kernel (rotate i) (rotate j) (rotate_kernel j hj)

set_option maxRecDepth 15000
set_option maxHeartbeats 10000000

private theorem shift_data : ReducedHeightData.matrices 0 = adapted shift := by
  decide +kernel

private theorem exceptional_data : ReducedHeightData.matrices 1 = adaptedHessian e := by
  decide +kernel

private theorem axes_data (a : Fin 13) :
    ReducedHeightData.matrices a.succ.succ = adaptedHessian (axis a) := by
  fin_cases a <;> decide +kernel

private abbrev compressionIndex (i : Fin 9) : Fin 14 := Fin.castLE (by decide : 9 ≤ 14) i

private theorem compression_apply (g : Vec) (i j : Fin 9) :
    adaptedHessian g (compressionIndex i) (compressionIndex j) = compression g i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The exceptional compression is the leading nine-by-nine block of the integer basis table. -/
theorem compression_reference (i j : Fin 9) :
    compression (fun k => exceptionalInt (basisIndex k)) i j =
      ReducedHeightData.matrices 1 (compressionIndex i) (compressionIndex j) := by
  rw [exceptional_data]
  exact (compression_apply e i j).symm

/-- Each ordinary compression is the leading nine-by-nine block of the corresponding table. -/
theorem compression_ordinary (a : Fin 13) (i j : Fin 9) :
    compression (fun k => ordinaryInt a (basisIndex k)) i j =
      ReducedHeightData.matrices a.succ.succ (compressionIndex i) (compressionIndex j) := by
  rw [axes_data]
  exact (compression_apply (axis a) i j).symm

private def heightHessian {s : ℕ} (axes : Fin s → Fin 13) (x : Fin s → ℤ) : Mat :=
  ReducedHeightData.matrices 1 +
    ∑ a, x a • ReducedHeightData.matrices (axes a).succ.succ

private theorem heightHessian_eq {s : ℕ} (axes : Fin s → Fin 13) (x : Fin s → ℤ) :
    heightHessian axes x = adaptedHessian (gap axes x) := by
  rw [heightHessian, gap_eq, map_add, map_sum, exceptional_data]
  simp only [map_smul, axes_data]

/-- Ten linear columns followed by the four cleared-height columns. -/
def matrix {s : ℕ} (axes : Fin s → Fin 13) (x : Fin s → ℤ) : Mat :=
  let g := gap axes x
  let G := heightHessian axes x
  Matrix.of fun i j =>
    if j.val < 10 then -G i j
    else cubic g * ReducedHeightData.matrices 0 i j - (3 * quadratic g) * G i j

private theorem matrix_product {s : ℕ} (axes : Fin s → Fin 13) (x : Fin s → ℤ) :
    matrix axes x * Matrix.diagonal (fun j => if j.val < 10 then 3 * quadratic (gap axes x) else 1) =
      adapted (cleared (gap axes x)) := by
  let g := gap axes x
  have he : adapted (cleared g) = cubic g • adapted shift - (3 * quadratic g) • adaptedHessian g := by
    change adaptedHessian (cubic g • ones - (3 * quadratic g) • g) = _
    rw [map_sub, map_smul, map_smul]
    rfl
  rw [he]
  ext i j
  rw [Matrix.mul_diagonal]
  change (matrix axes x) i j * (if j.val < 10 then 3 * quadratic g else 1) =
    cubic g * adapted shift i j - (3 * quadratic g) * adaptedHessian g i j
  by_cases hj : j.val < 10
  · simp only [matrix, Matrix.of_apply, if_pos hj, heightHessian_eq,
      adapted_shift_zero i j hj, mul_zero, zero_sub]
    ring
  · simp only [matrix, Matrix.of_apply, if_neg hj, heightHessian_eq, shift_data, mul_one]
    rfl

private theorem product_scalars (k : ℤ) : (∏ j : Fin 14, if j.val < 10 then k else 1) = k^10 := by
  norm_num [Fin.prod_univ_succ]
  ring

/-- Rescaling the ten kernel columns restores the determinant of the cleared Hessian. -/
theorem cleared_det {s : ℕ} (axes : Fin s → Fin 13) (x : Fin s → ℤ) :
    (cleared (gap axes x)).det = (matrix axes x).det * (3 * quadratic (gap axes x))^10 := by
  have h := congrArg Matrix.det (matrix_product axes x)
  rw [Matrix.det_mul, Matrix.det_diagonal, det_adapted, product_scalars] at h
  exact h.symm

/-- A reduced integer determinant gives the exact matching-eliminant value. -/
theorem eliminant_eq_of_reduced {s : ℕ} (axes : Fin s → Fin 13) (x : Fin s → ℤ) (q : ℤ)
    (hk : quadratic (gap axes x) ≠ 0)
    (hdet : evaluateFast (matrix axes x) = -(3 : ℤ)^4 * (quadratic (gap axes x))^2 * (4*q)^2) :
    eliminant (gap axes x) = -(432 : ℤ) * q^2 := by
  apply eliminant_eq_of_evaluate_cleared _ _ hk
  rw [evaluate_eq_det, cleared_det, ← evaluateFast_eq_det, hdet]
  ring

end OMA.MDO4.ReducedHeightValue
