import MDO4.TwoPrincipalTriangleDCFCover
import MDO4.TwoPrincipalTriangleDCFSigns
import MDO4.TwoPrincipalTriangleRadial

/-! Every strict budget root lies inside the ordered square-root triangle. -/

namespace OMA.MDO4.TwoPrincipalTriangleDCFPositive

open LaurentSection (Represents scalarProduct)
open TwoPrincipalTriangleCertificate (check lower part terms)
open TwoPrincipalTriangleParameters (gapDiscriminant)
open TwoPrincipalTriangleRadial (anchor_le leading value_split)
open TwoPrincipalTriangleDCFData
open SectionPolynomial (value)
open FiveChamberCertificate (constant_value)
open Polynomial
open scoped BigOperators Polynomial

noncomputable section

private def unitPoint (x : Fin 6 → ℝ) : Fin 6 → ℝ := Function.update x 3 1

private theorem liftUnit (j : Fin 6) (x z : Fin 6 → ℝ) (h : Represents (chart j) x z) :
    Represents (unitChart j) (unitPoint x) z := by
  refine ⟨h.positive,?_⟩
  intro i
  by_cases hi : i=3
  · subst i
    have hden : ∀ k : Fin 19, denominators j 3 k = 0 := by
      fin_cases j <;> decide +kernel
    have hnum : (unitChart j).numerator 3 = 0 := by
      change (if (3:Fin 6) = 3 then (0:Fin 19 → ℕ) else numerators j 3) = 0
      simp
    rw [hnum]
    simp only [unitPoint,Function.update_self,unitChart,one_mul,scalarProduct,hden,Pi.zero_apply,
      pow_zero,Finset.prod_const_one]
  · have hn : (unitChart j).numerator i = (chart j).numerator i := if_neg hi
    rw [hn,show unitPoint x i = x i from Function.update_of_ne hi _ _]
    exact h.coordinate i

private theorem scaleUnit (x : Fin 6 → ℝ) : CrossedScalePolynomial.scale {3} (unitPoint x) (x 3) = x := by
  funext i
  by_cases hi : i=3
  · subst i
    simp [CrossedScalePolynomial.scale,unitPoint]
  · simp only [CrossedScalePolynomial.scale,Finset.mem_singleton,if_neg hi,unitPoint,Function.update_of_ne hi]

set_option maxRecDepth 45000 in
private theorem width_used (j : Fin 6) (i : Fin 3) (k : Fin 19) (h : 0 < widths j i k) :
    ∃ m : Fin 6, 0 < denominators j m k := by
  have hcheck : ∀ (j : Fin 6) (i : Fin 3) (k : Fin 19),
      0 < widths j i k → ∃ m : Fin 6, 0 < denominators j m k := by decide +kernel
  exact hcheck j i k h

private theorem cutPolynomial_pos (j : Fin 6) (x z : Fin 6 → ℝ) (hx : ∀ i, 0 < x i)
    (hz : ∀ i, 0 ≤ z i) (hr : Represents (chart j) x z) (ha : 0 < (anchors j).value z) :
    0 < value x lower := by
  let p := CrossedScalePolynomial.polynomial {3} lower (unitPoint x)
  have hDegree : p.natDegree < 3 := (CrossedScalePolynomial.natDegree_le {3} lower _ 2 slice_degree).trans_lt (by decide)
  have hval : p.eval (x 3) = value x lower := by
    dsimp only [p]
    rw [CrossedScalePolynomial.eval_polynomial,scaleUnit]
  have hScale (i : Fin 3) : 0 < scalarProduct (unitChart j) z (widths j i) := by
    unfold scalarProduct
    apply Finset.prod_pos
    intro k _
    by_cases hk : widths j i k = 0
    · rw [hk,pow_zero]
      exact zero_lt_one
    obtain ⟨m,hm⟩ := width_used j i k (Nat.pos_of_ne_zero hk)
    have hne : (factors k).value z ≠ 0 := by
      intro hn
      have h := (hr.positive m).ne'
      apply h
      unfold scalarProduct
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      change (factors k).value z^denominators j m k = 0
      rw [hn,zero_pow hm.ne']
    exact pow_pos (lt_of_le_of_ne (TwoPrincipalTriangleDCFCoordinates.factors_nonneg z hz k) hne.symm) _
  have hTerms (i : Fin 3) :
      (sliceAnchor j i).value z ≤ scalarProduct (unitChart j) z (widths j i) * p.coeff i.val := by
    dsimp only [p]
    rw [CrossedScalePolynomial.coeff_polynomial]
    exact anchor_le _ _ _ _ _ (tested j i) _ z hz (liftUnit j x z hr)
  have hCoeff0 : 0 < p.coeff 0 := by
    have hg := hTerms 0
    simp only [sliceAnchor] at hg
    exact pos_of_mul_pos_right (ha.trans_le hg) (hScale 0).le
  have hCoeff (i : ℕ) (hi : i < 3) : 0 ≤ p.coeff i := by
    by_cases h : i=0
    · subst i
      exact hCoeff0.le
    let k : Fin 3 := ⟨i,hi⟩
    have he : k ≠ 0 := fun he => h (congrArg Fin.val he)
    have hSign := hTerms k
    simp only [sliceAnchor,if_neg he,constant_value,Int.cast_zero] at hSign
    exact nonneg_of_mul_nonneg_right hSign (hScale k)
  rw [← hval,Polynomial.eval_eq_sum_range' hDegree]
  refine Finset.sum_pos' (fun i hi => ?_) ⟨0,by decide,?_⟩
  · exact mul_nonneg (hCoeff i (Finset.mem_range.mp hi)) (pow_nonneg (hx 3).le _)
  · simpa only [pow_zero,mul_one] using hCoeff0

/-- Positive coefficients under the ordered budget give a strictly positive lower radial sum. -/
theorem lower_pos (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (horder : x 1 ≤ x 0)
    (hc : TwoPrincipalTriangleBudget.Caps x) : 0 < value x lower := by
  obtain ⟨j,z,hz,hr,ha⟩ := TwoPrincipalTriangleDCFCover.covers x hx horder hc
  exact cutPolynomial_pos j x z hx hz hr ha

theorem discriminant_neg (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (horder : x 1 ≤ x 0)
    (hc : TwoPrincipalTriangleBudget.Caps x) (hzero : value x terms = 0) : gapDiscriminant x < 0 := by
  have hl := lower_pos x hx horder hc
  have hp : value x (part 5) < 0 := by linarith only [hzero,value_split x,hl]
  rw [leading] at hp
  have hden : 0 < x 3*x 4*x 5*(x 3*x 4+x 3*x 5+x 4*x 5) := by
    have := hx 3
    have := hx 4
    have := hx 5
    positivity
  exact neg_of_mul_neg_right hp hden.le

end

end OMA.MDO4.TwoPrincipalTriangleDCFPositive
