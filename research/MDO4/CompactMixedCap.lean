import MDO4.CompactMixedCapHigh
import MDO4.CompactMixedCapLowData
import MDO4.DoubleDCFCapLow

/-! Strict positivity for the original six-axis determinant section 22. -/
namespace OMA.MDO4.CompactMixedCap

open SectionPolynomial (Term value)
open CompactMixedCapLowCore (slice value_split)
open MixedCapParameters (axes keep normalized slack)

set_option maxRecDepth 28000
set_option maxHeartbeats 16000000

private theorem anchor (x : Fin 5 → ℝ) :
    value x (slice 0 (SixSectionData.terms 22)) = value x (FiveSectionData.terms 7) :=
  SectionExpression.value_eq_of_check 3 (.table (slice 0 (SixSectionData.terms 22)))
    (.table (FiveSectionData.terms 7)) (by decide +kernel) x

private theorem split_value (x : Fin 6 → ℝ) :
    value x (SixSectionData.terms 22) = value (x ∘ keep) (FiveSectionData.terms 7) +
      x 5 * value (x ∘ keep) (CompactMixedCapLowData.original 0) +
      x 5^2 * value (x ∘ keep) (CompactMixedCapLowData.original 1) := by
  have he : (Fin.castSucc : Fin 5 → Fin 6) = keep := by
    funext j
    fin_cases j <;> rfl
  have hb : (SixSectionData.terms 22).all (fun t => decide (t.powers 5 ≤ 2)) = true := by decide +kernel
  have h := value_split (SixSectionData.terms 22) x
    (fun t ht => of_decide_eq_true ((List.all_eq_true.mp hb) t ht))
  rw [he,anchor] at h
  exact h

theorem evaluate_pos_of_face (face : SectionFactorBudget.PositiveOnBudget (FiveSectionData.axes 7)
    (FiveSectionData.terms 7)) : SectionFactorBudget.PositiveOnBudget axes (SixSectionData.terms 22) := by
  intro U x hx hc
  by_cases hz : x 5 = 0
  · rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial,split_value,hz]
    simp only [zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0)]
    have hb := SectionEmbedding.restrict_budget U 0 (FiveSectionData.axes 7) axes keep (by decide +kernel) x hx hc
    simpa only [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial] using
      face (BudgetSymmetry.stabilizerUnitary 0 U) (x ∘ keep) (fun i => hx (keep i)) hb
  by_cases hcap : x 1*x 2 ≤ 1-x 0*x 1
  · let y := x ∘ keep
    let z := normalized x ∘ keep
    have P := MixedCapParameters.projection U x hx hc
    have hnon (i : Fin 5) : 0 ≤ z i := P.nonneg (keep i)
    have hc' := DoubleDCFCapLow.cap_nonneg P.coordinates hcap
    simp only [DoubleDCFCapLow.cap,FiveChamberCertificate.sub_value,SectionExpression.Expr.value,
      FiveChamberCertificate.coordinate_value,PrincipalNumerator.denominator_value] at hc'
    have hg := CompactMixedCapGenerators.low_nonneg z hnon (MixedCapParameters.first_low_signs U x P) hc'
    have hb := SectionEmbedding.restrict_budget U 0 (FiveSectionData.axes 7) axes keep (by decide +kernel) x hx hc
    have ha := face (BudgetSymmetry.stabilizerUnitary 0 U) y (fun i => hx (keep i)) hb
    rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial,split_value]
    rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial] at ha
    have hQ (r : Fin 2) := CompactMixedCapLowData.nonneg r y z (slack x) P.coordinates hnon hg
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ha (mul_nonneg (hx 5) (hQ 0)))
      (mul_nonneg (sq_nonneg _) (hQ 1))
  · exact CompactMixedCapHigh.evaluate_pos_of_high U x hx hc (lt_of_le_of_ne (hx 5) (Ne.symm hz)) (lt_of_not_ge hcap)

theorem evaluate_pos : SectionFactorBudget.PositiveOnBudget (SixSectionData.axes 22) (SixSectionData.terms 22) :=
  evaluate_pos_of_face (FiveCompleteSigns.evaluate_pos 7)

end OMA.MDO4.CompactMixedCap
