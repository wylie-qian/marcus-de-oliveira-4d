import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! A common denominator for all minors of a matrix fraction. At order four
the replacement determinants of a linear matrix pencil are quartics. -/

namespace OMA.MDO4

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Replace column `j ∈ I` of `C` by column `k j` of `B`. -/
def replaceColumns (C B : Matrix n n R) (I : Finset n) (k : n → n) : Matrix n n R :=
  Matrix.of fun i j => if j ∈ I then B i (k j) else C i j

/-- Generalized Cramer's rule without division or an invertibility assumption. -/
theorem det_replaceColumns_mul (C X : Matrix n n R) (I : Finset n) (k : n → n) :
    (replaceColumns C (C * X) I k).det =
    C.det * (X.submatrix (fun i : I => (i : n)) (fun j : I => k j)).det := by
  have hh : replaceColumns C (C * X) I k = C * replaceColumns 1 X I k := by
    ext i j
    by_cases hj : j ∈ I
    · simp [replaceColumns, hj, Matrix.mul_apply]
    · simp [replaceColumns, hj, Matrix.mul_apply, Matrix.one_apply]
  rw [hh, Matrix.det_mul]
  congr 1
  let M := X.transpose.submatrix k id
  have hpiece : (replaceColumns 1 X I k).transpose =
      Matrix.of (I.piecewise M.row (1 : Matrix n n R).row) := by
    ext i j
    by_cases hi : i ∈ I <;> simp [replaceColumns, M, Finset.piecewise, hi, Matrix.one_apply, eq_comm]
  rw [← Matrix.det_transpose, hpiece, Matrix.det_piecewise_one_eq_submatrix_det]
  exact Matrix.det_transpose (X.submatrix (fun i : I => (i : n)) (fun j : I => k j))

end OMA.MDO4
