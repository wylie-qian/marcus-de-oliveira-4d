import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.UnitaryGroup

/-! First-order marginals of the real determinant weights in the four-dimensional reduction. -/

namespace OMA.MDO4

open scoped BigOperators ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The signed real weight of a term in the determinant expansion of a unitary matrix. -/
noncomputable def weight (U : unitary (Matrix n n ℂ)) (σ : Equiv.Perm n) : ℝ :=
  (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ r, U.val r (σ r)) * (star U.val).det).re

/-- The sum of the weights of permutations sending row `i` to column `j`. -/
noncomputable def rowMarginal (U : unitary (Matrix n n ℂ)) (i j : n) : ℝ :=
  ∑ σ : Equiv.Perm n, if σ i = j then weight U σ else 0

/-- Keeping only column `j` in row `i` selects the corresponding terms of the Leibniz sum. -/
theorem rowMarginal_eq_normSq (U : unitary (Matrix n n ℂ)) (i j : n) :
    rowMarginal U i j = Complex.normSq (U.val i j) := by
  let v (t : n) : ℂ := if t = j then U.val i j else 0
  let A := U.val.updateRow i v
  let c (r : n) : ℂ := U.val i j * (star U.val) j r
  have hstarMul : star U.val * U.val = 1 := Unitary.coe_star_mul_self U
  have hmulStar : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
  have hv : v = ∑ r, c r • U.val r := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, mul_assoc, ← Finset.mul_sum,
      ← Matrix.mul_apply, hstarMul, Matrix.one_apply, mul_ite, mul_one, mul_zero, v]
    by_cases ht : t = j
    · simp [ht]
    · simp [ht, Ne.symm ht]
  have hdet : A.det = c i * U.val.det := by
    change (U.val.updateRow i v).det = _
    rw [hv]
    simpa only [smul_eq_mul] using Matrix.det_updateRow_sum U.val i c
  have hm : A.det * (star U.val).det = (Complex.normSq (U.val i j) : ℂ) := by
    rw [hdet, mul_assoc, ← Matrix.det_mul, hmulStar, Matrix.det_one, mul_one]
    simpa only [c, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def]
      using Complex.mul_conj (U.val i j)
  have hsum : A.det * (star U.val).det = ∑ σ : Equiv.Perm n,
      if σ i = j then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ r, U.val r (σ r)) * (star U.val).det
      else 0 := by
    rw [← Matrix.det_transpose A, Matrix.det_apply', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Matrix.transpose_apply]
    by_cases h : σ i = j
    · rw [if_pos h]
      congr 2
      apply Finset.prod_congr rfl
      intro r _
      by_cases hr : r = i
      · subst r
        simp [A, v, h]
      · simp [A, hr]
    · rw [if_neg h]
      have hzero : (∏ r, A r (σ r)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [A, v, h])
      rw [hzero, mul_zero, zero_mul]
  simpa only [rowMarginal, weight, Complex.re_sum, apply_ite Complex.re, Complex.zero_re,
    Complex.ofReal_re] using congrArg Complex.re (hsum.symm.trans hm)

/-- Squaring the real part is bounded by the product of squared entry moduli. -/
theorem weight_sq_le_prod_normSq (U : unitary (Matrix n n ℂ)) (σ : Equiv.Perm n) :
    weight U σ ^ 2 ≤ ∏ i, Complex.normSq (U.val i (σ i)) := by
  have hsign : Complex.normSq ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hu : (star U.val).det ∈ unitary ℂ :=
    Matrix.det_of_mem_unitary (Unitary.star_mem U.property)
  have hdet : Complex.normSq (star U.val).det = 1 := by
    have h := (Unitary.mem_iff.mp hu).2
    rw [Complex.star_def, Complex.mul_conj] at h
    simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re h
  rw [weight, pow_two]
  refine (Complex.re_sq_le_normSq _).trans_eq ?_
  rw [Complex.normSq_mul, Complex.normSq_mul, hsign, hdet, one_mul, mul_one, map_prod]

/-- The squared signed weight is bounded by the product of its first-order marginals. -/
theorem weight_sq_le_prod_rowMarginal (U : unitary (Matrix n n ℂ)) (σ : Equiv.Perm n) :
    weight U σ ^ 2 ≤ ∏ i, rowMarginal U i (σ i) := by
  simp_rw [rowMarginal_eq_normSq]
  exact weight_sq_le_prod_normSq U σ

end OMA.MDO4
