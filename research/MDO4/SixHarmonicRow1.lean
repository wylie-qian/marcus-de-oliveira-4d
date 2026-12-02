import MDO4.SixHarmonic1Slice0
import MDO4.SixHarmonic1Slice1
import MDO4.SixHarmonic1Slice2
import MDO4.SixHarmonic1Slice3
import MDO4.SixSectionData
import MDO4.SectionCombination

/-! Assemble all spectator coefficients on the actual interior of the six-axis unitary support. -/

namespace OMA.MDO4.SixHarmonicRow1

open SectionPolynomial (Term value)
open SixSectionData (terms axes)

set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

private def keep : Fin 5 ↪ Fin 6 := ⟨![0, 1, 2, 3, 5],by decide +kernel⟩
private def low : Fin 4 → List (Term 5) := ![SixHarmonic1Slice0.p, SixHarmonic1Slice1.p, SixHarmonic1Slice2.p, SixHarmonic1Slice3.p]
private def high (i : Fin 4) := SectionEmbedding.liftTable keep (low i)
private def pieces : List (Term 6 × Fin 4) := [(⟨1, ![0, 0, 0, 0, 1, 0]⟩,1), (⟨1, ![0, 0, 0, 0, 2, 0]⟩,2), (⟨1, ![0, 0, 0, 0, 3, 0]⟩,3)]

private theorem identity_checked : SectionCombination.check 3 1 1 (terms 1) high 0 [] pieces = true := by
  decide +kernel

theorem evaluate_pos (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i)
    (hc : (∑ i, x i * BlockGapCoordinates.ordinaryCost (weight U) (axes 1 i)) <
      -BlockGapCoordinates.expectation (weight U) BlockGapCoordinates.exceptional) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (terms 1)) := by
  have hcost := SectionEmbedding.restrict_budget U 0 HarmonicPrincipalBudget.axes (axes 1) keep
    (by decide +kernel) x (fun i => (hx i).le) hc
  let V := BudgetSymmetry.stabilizerUnitary 0 U
  let y := x ∘ keep
  have hy (i) : 0 < y i := hx (keep i)
  obtain ⟨z,hz⟩ := HarmonicSection.exists_parameters y hy (HarmonicPrincipalBudget.reserve V y hy hcost)
  have hcost₃ := SectionEmbedding.restrict_budget V 0 PrincipalCharts.firstThree HarmonicPrincipalBudget.axes
    HarmonicSection.first (by decide +kernel) y (fun i => (hy i).le) hcost
  have cover := PrincipalCharts.unitary_three (BudgetSymmetry.stabilizerUnitary 0 V) (y ∘ HarmonicSection.first)
    (fun i => (hy _).le) hcost₃
  rw [show y ∘ HarmonicSection.first = z ∘ HarmonicSection.first from funext hz.principal] at cover
  have hpos : 0 < value y (low 0) := SixHarmonic1Slice0.sign y z hz cover
  have hn (i : Fin 4) : 0 ≤ value y (low i) := by
    fin_cases i
    · exact hpos.le
    · exact SixHarmonic1Slice1.sign y z hz cover
    · exact SixHarmonic1Slice2.sign y z hz cover
    · exact SixHarmonic1Slice3.sign y z hz cover
  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial]
  apply SectionCombination.value_pos_of_check 3 1 1 (terms 1) high 0 [] pieces identity_checked x (fun i => (hx i).le)
  · simpa only [high,SectionEmbedding.value_lift keep keep.injective] using hpos
  · intro p _
    simpa only [high,SectionEmbedding.value_lift keep keep.injective] using hn p.2

end OMA.MDO4.SixHarmonicRow1
