import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Ring

/-! Weighted two-row Gram identity for the facet certificates. -/

namespace OMA.MDO4
open scoped BigOperators ComplexConjugate

/-- Entrywise polarization of a two-by-two squared minor. -/
private theorem minor_normSq_expand (a b c d : ℂ) :
    Complex.normSq (a * d - b * c) =
      Complex.normSq a * Complex.normSq d + Complex.normSq b * Complex.normSq c -
      2 * ((a * conj c).re * (b * conj d).re + (a * conj c).im * (b * conj d).im) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- For any real column scores, the weighted minor sum differs from the product
of the two diagonal entries by a squared off-diagonal entry. The double sum
counts each unordered pair twice. No orthogonality or sign of the scores is required. -/
theorem weighted_gram_identity {n : Type*} [Fintype n] (x y : n → ℂ) (t : n → ℝ) :
    2 * (∑ a, t a * Complex.normSq (x a)) * (∑ b, t b * Complex.normSq (y b)) -
      (∑ a, ∑ b, t a * t b * Complex.normSq (x a * y b - x b * y a)) =
      2 * Complex.normSq (∑ a, (t a : ℂ) * (x a * conj (y a))) := by
  let p a := t a * Complex.normSq (x a)
  let q a := t a * Complex.normSq (y a)
  let re a := t a * (x a * conj (y a)).re
  let im a := t a * (x a * conj (y a)).im
  have term (a b : n) :
      t a * t b * Complex.normSq (x a * y b - x b * y a) =
        (p a * q b + q a * p b) - 2 * (re a * re b + im a * im b) := by
    rw [minor_normSq_expand]
    dsimp only [p, q, re, im]
    ring
  have hre : (∑ a, (t a : ℂ) * (x a * conj (y a))).re = ∑ a, re a := by
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, re]
  have him : (∑ a, (t a : ℂ) * (x a * conj (y a))).im = ∑ a, im a := by
    simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, im]
  change 2 * (∑ a, p a) * (∑ b, q b) - _ = _
  simp_rw [term]
  rw [Complex.normSq_apply, hre, him]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

end OMA.MDO4
