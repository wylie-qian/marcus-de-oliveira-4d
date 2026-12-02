import MDO4.BudgetSymmetry
import MDO4.MixedCycleThirdPolynomial
import MDO4.SectionBudget
import MDO4.SpectralFiveCycles

/-! The section square excludes the third mixed five-cycle case. -/

namespace OMA.MDO4.MixedCycleThird

open scoped BigOperators Matrix
open BlockGapCoordinates (ordinary exceptional)
open BudgetSymmetry (BudgetOn)
open MixedCycleThirdPolynomial (axisEmbedding map_factor)
open MixedCycleThirdValues (axes factor heightPart cubicPart signedPart)
open SectionBudget (evaluate evaluate_sectionGap)
open SevenContactTarget (positiveSupport)
open SpectralCubic (coordinates quadratic products)
open SpectralEliminant (eliminant)
open SpectralFiveCycles (mixedGapBasis mixedGap24 mixed_quadratic no_rank_two_of_mixed_scaled_gap)

/-- The third mixed five-cycle support in the original ordinary indices. -/
def support : Finset (Fin 13) := {0,7,8,9,11,12}

private theorem support_eq : support = Finset.univ.map axisEmbedding := by decide +kernel

private theorem sum_on_support (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : positiveSupport x = support) (p : Fin 24) :
    (∑ i, x i * ordinary i p) = ∑ i : Fin 6, x (axes i) * ordinary (axes i) p := by
  classical
  have h : (∑ i, x i * ordinary i p) = ∑ i ∈ support, x i * ordinary i p := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hn : ¬0 < x i := by
      intro hp
      have hmem : i ∈ positiveSupport x := by simpa [positiveSupport] using hp
      exact hi (hs ▸ hmem)
    rw [le_antisymm (le_of_not_gt hn) (hx i), zero_mul]
  rw [h, support_eq, Finset.sum_map]
  rfl

private theorem factor_pos_of_large_principal (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : 1+x 1+x 2 ≤ x 0) : 0 < factor x := by
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let e := x 4
  let f := x 5
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have hc : 0 ≤ c := hx 2
  have hd : 0 ≤ d := hx 3
  have he : 0 ≤ e := hx 4
  have hf : 0 ≤ f := hx 5
  have habc : b+c ≤ a-1 := by linarith only [h]
  have hquad : (1+a)*(b+c) ≤ a^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left habc (show 0 ≤ 1+a by positivity)]
  have hP₀ : (b+c)*e*f ≤ heightPart b c e f := by
    unfold heightPart
    nlinarith only [show 0 ≤ (1+b)*(1+c)*(1+e+f) by positivity, mul_nonneg he hf]
  have hP : 0 < cubicPart b c d e f := by unfold cubicPart heightPart; positivity
  have hprod : 4*(1+a)*b*c*e*f ≤ a^2*heightPart b c e f := by
    have h₁ : 4*(1+a)*b*c*e*f ≤ (1+a)*(b+c)^2*e*f := by
      nlinarith only [mul_nonneg (show 0 ≤ (1+a)*e*f by positivity) (sq_nonneg (b-c))]
    have h₂ : (1+a)*(b+c)^2*e*f ≤ a^2*((b+c)*e*f) := by
      nlinarith only [mul_le_mul_of_nonneg_right hquad (show 0 ≤ (b+c)*e*f by positivity)]
    exact h₁.trans (h₂.trans (mul_le_mul_of_nonneg_left hP₀ (sq_nonneg a)))
  have hR : 0 < signedPart a b c d e f := by
    unfold signedPart
    nlinarith only [mul_le_mul_of_nonneg_left hprod hd, mul_pos (by positivity : 0 < 1+a) hP]
  exact mul_pos hP hR

/-- Every genuine rank-two gap on this support is excluded once the exact section identity is checked. -/
theorem budgetOn_of_square (hSquare : eliminant (SpectralCoefficientBound.sectionGap axes) =
    -(432 : MvPolynomial (Fin 6) ℤ) * (factor MvPolynomial.X)^2) : BudgetOn support := by
  intro U A M μ x hA hμ hx hg hs _
  let y := x ∘ axes
  have hy (i : Fin 6) : 0 ≤ y i := hx (axes i)
  have hd : 0 < y 3 := by
    change 0 < x 9
    have hi : (9 : Fin 13) ∈ support := by decide +kernel
    rw [← hs] at hi
    simpa [positiveSupport] using hi
  have hg₀ (i : Fin 14) : M - (coordinates A i).re = μ * evaluate y (SpectralCoefficientBound.sectionGap axes i) := by
    have h := hg (SpectralMatching.basisIndex i)
    change M - (coordinates A i).re = _ at h
    rw [evaluate_sectionGap]
    rw [sum_on_support x hx hs] at h
    exact h
  let g := evaluate y ∘ SpectralCoefficientBound.sectionGap axes
  have hz : eliminant g = 0 := SectionBudget.eliminant_zero_of_scaled_gap A M μ g hA hμ hg₀
  have hEval : evaluate y (eliminant (SpectralCoefficientBound.sectionGap axes)) = 0 :=
    (SpectralEliminant.map_eliminant _ _).trans hz
  rw [hSquare, map_mul, map_neg, map_ofNat, map_pow, map_factor] at hEval
  have hEvalX : evaluate y ∘ MvPolynomial.X = y := by
    funext i
    exact MvPolynomial.eval₂Hom_X' _ _ _
  rw [hEvalX] at hEval
  have hZero : factor y = 0 := by
    by_contra h
    exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 h)) hEval
  have hK : 0 < quadratic (mixedGapBasis (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)) := by
    have hb := hy 1
    have hc := hy 2
    have he := hy 4
    have hf := hy 5
    by_contra! hn
    rw [mixed_quadratic] at hn
    have hineq : 1+y 1+y 2 ≤ y 0 := by
      apply (mul_le_mul_iff_of_pos_right hd).mp
      nlinarith only [hn, show 0 ≤ (1+y 1+y 2)*(1+y 4+y 5) by positivity,
        mul_nonneg hd.le (add_nonneg he hf)]
    exact (factor_pos_of_large_principal y hy hineq).ne' hZero
  apply False.elim (no_rank_two_of_mixed_scaled_gap (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) M μ
    (hy 0) (hy 1) (hy 2) hd (hy 4) (hy 5) hK hμ A hA ?_)
  intro p
  change BlockGapRelabel.rankTwoGap A M p = _
  rw [hg, sum_on_support x hx hs]
  simp [mixedGap24, y, axes, Fin.sum_univ_succ, add_assoc]

/-- The signed square identity for this six-axis section. -/
theorem section_square : eliminant (SpectralCoefficientBound.sectionGap axes) =
    -(432 : MvPolynomial (Fin 6) ℤ) * (factor MvPolynomial.X)^2 :=
  MixedCycleThirdPolynomial.square_of_checked (b₀ := (2 : ℤ)^214)
    (by decide +kernel)
    (SpectralCoefficientBound.eliminant_coeff_bound axes (by decide +kernel)) MixedCycleThirdValues.samples

/-- The entire third mixed five-cycle support passes the original unitary budget. -/
theorem budgetOn : BudgetOn support := budgetOn_of_square section_square

end OMA.MDO4.MixedCycleThird
