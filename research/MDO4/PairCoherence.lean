import MDO4.PairMarginal

/-! The two possible assignments of a pair of columns have a relative
complex phase. Its imaginary part is the exact slack in a constraint on
the unordered block mass and the four singleton masses. -/

namespace OMA.MDO4

open scoped BigOperators ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem pair_interference_slack (U : unitary (Matrix n n ℂ)) (i j a b : n)
    (hij : i ≠ j) (hab : a ≠ b) :
    let X := rowMarginal U i a * rowMarginal U j b
    let Y := rowMarginal U i b * rowMarginal U j a
    let Q := ∑ σ : Equiv.Perm n, if ({σ i, σ j} : Finset n) = {a, b} then weight U σ else 0
    4 * X * Y - (Q - X - Y)^2 =
      4 * ((U.val i a * U.val j b) * conj (U.val i b * U.val j a)).im^2 := by
  dsimp only
  rw [pairMarginal_eq_normSq U i j a b hij hab]
  simp only [rowMarginal_eq_normSq, ← Complex.normSq_mul]
  let z := U.val i a * U.val j b
  let t := U.val i b * U.val j a
  change 4 * Complex.normSq z * Complex.normSq t -
    (Complex.normSq (z - t) - Complex.normSq z - Complex.normSq t)^2 =
    4 * (z * conj t).im^2
  simp only [Complex.normSq_apply, Complex.mul_im, Complex.conj_im, Complex.conj_re,
    Complex.sub_re, Complex.sub_im]
  ring

theorem pair_interference_bound (U : unitary (Matrix n n ℂ)) (i j a b : n)
    (hij : i ≠ j) (hab : a ≠ b) :
    let X := rowMarginal U i a * rowMarginal U j b
    let Y := rowMarginal U i b * rowMarginal U j a
    let Q := ∑ σ : Equiv.Perm n, if ({σ i, σ j} : Finset n) = {a, b} then weight U σ else 0
    (Q - X - Y)^2 ≤ 4 * X * Y := by
  apply sub_nonneg.mp
  rw [show _ = _ from pair_interference_slack U i j a b hij hab]
  positivity

end OMA.MDO4
