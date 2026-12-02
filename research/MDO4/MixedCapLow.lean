import MDO4.DoubleDCFCapLow
import MDO4.MixedCapParameters
import MDO4.MixedCapLowPart1
import MDO4.MixedCapLowPart2
import MDO4.SectionCombination

/-! Both spectator coefficients have the required sign below the shared singleton cap. -/
namespace OMA.MDO4.MixedCapLow

open SectionPolynomial (Term value)
open SectionEmbedding (liftTable)
open MixedCapParameters (axes keep normalized slack)

private def coefficients : Fin 3 → List (Term 5) :=
  ![FiveSectionData.terms 7,MixedCapLowPart1.original,MixedCapLowPart2.original]
private def lifted (r : Fin 3) := liftTable keep (coefficients r)
private def spectator : List (Term 6 × Fin 3) :=
  [(⟨1,![0,0,0,0,0,1]⟩,1),(⟨1,![0,0,0,0,0,2]⟩,2)]

set_option maxRecDepth 28000
set_option maxHeartbeats 16000000

private theorem identity_checked :
    SectionCombination.check 3 1 1 (SixSectionData.terms 22) lifted 0 [] spectator = true := by
  decide +kernel

theorem evaluate_pos_of_cap (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : MixedCapCosts.Budget U axes x) (hcap : x 1*x 2 ≤ 1-x 0*x 1) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (SixSectionData.terms 22)) := by
  let y := x ∘ keep
  let z := normalized x ∘ keep
  have hy (i : Fin 5) : 0 ≤ y i := hx (keep i)
  have P := MixedCapParameters.projection U x hx hc
  have hz (i : Fin 5) : 0 ≤ z i := P.nonneg (keep i)
  have hcap' := DoubleDCFCapLow.cap_nonneg P.coordinates hcap
  simp only [DoubleDCFCapLow.cap,FiveChamberCertificate.sub_value,SectionExpression.Expr.value,
    FiveChamberCertificate.coordinate_value,PrincipalNumerator.denominator_value] at hcap'
  have hg := MixedCapLowGenerators.nonneg z hz (MixedCapParameters.first_low_signs U x P) hcap'
  have hb := SectionEmbedding.restrict_budget U 0 (FiveSectionData.axes 7) axes keep (by decide +kernel) x hx hc
  have hp := FiveCompleteSigns.evaluate_pos 7 (BudgetSymmetry.stabilizerUnitary 0 U) y hy hb
  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial] at hp ⊢
  have hs (i : Fin 3) : 0 ≤ value y (coefficients i) := by
    fin_cases i
    · exact hp.le
    · exact MixedCapLowPart1.nonneg y z (slack x) P.coordinates hz hg
    · exact MixedCapLowPart2.nonneg y z (slack x) P.coordinates hz hg
  apply SectionCombination.value_pos_of_check 3 1 1 (SixSectionData.terms 22) lifted 0 [] spectator
    identity_checked x hx
  · rw [lifted,SectionEmbedding.value_lift keep keep.injective]
    change 0 < value y (FiveSectionData.terms 7)
    exact hp
  · intro p _
    simpa only [lifted,SectionEmbedding.value_lift keep keep.injective] using hs p.2

theorem evaluate_pos_of_zero (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : MixedCapCosts.Budget U axes x) (h : x 5 = 0) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (SixSectionData.terms 22)) := by
  have hb := SectionEmbedding.restrict_budget U 0 (FiveSectionData.axes 7) axes keep (by decide +kernel) x hx hc
  have hp := FiveCompleteSigns.evaluate_pos 7 (BudgetSymmetry.stabilizerUnitary 0 U) (x ∘ keep)
    (fun i => hx (keep i)) hb
  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial] at hp ⊢
  have he := SectionExpression.value_eq_of_check 3 _ _ (show SectionExpression.check 3
    (FiveChamberCoordinates.replace 5 (FiveChamberCertificate.constant 0) (.table (SixSectionData.terms 22)))
    (.table (lifted 0)) = true by decide +kernel) x
  rw [FiveChamberCoordinates.replace_value] at he
  have hupdate : Function.update x 5 ((FiveChamberCertificate.constant 0).value x) = x := by
    rw [FiveChamberCertificate.constant_value]
    simpa only [Int.cast_zero,← h] using Function.update_eq_self 5 x
  rw [hupdate] at he
  change value x (SixSectionData.terms 22) = value x (lifted 0) at he
  rw [he,lifted,SectionEmbedding.value_lift keep keep.injective]
  exact hp

end OMA.MDO4.MixedCapLow
