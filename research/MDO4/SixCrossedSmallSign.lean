import MDO4.SixCrossedSmall0
import MDO4.SixCrossedSmall1
import MDO4.SixCrossedSmall2
import MDO4.SixCrossedSmall3
import MDO4.FiveCompleteSigns
import MDO4.SixSectionData
import MDO4.SectionCombination

/-! Strict row 8 sign below the distinguished principal threshold. -/

namespace OMA.MDO4.SixCrossedSmallSign

open SectionPolynomial (Term value)
open SixSectionData (axes terms)

set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

private def first : Fin 3 ↪ Fin 6 := ⟨![0,1,2],by decide +kernel⟩
def face : Fin 5 ↪ Fin 6 := ⟨![0,1,2,3,4],by decide +kernel⟩

def anchor := SectionEmbedding.liftTable face (FiveSectionData.terms 3)

theorem anchor_pos : SectionFactorBudget.PositiveOnBudget (axes 8) anchor :=
  SectionEmbedding.positive_lift 0 (FiveSectionData.axes 3) (axes 8) face face.injective
    (by decide +kernel) _ (FiveCompleteSigns.evaluate_pos 3)

private def low : Fin 12 → List (Term 3) := ![SixCrossedSmall0.p0, SixCrossedSmall0.p1, SixCrossedSmall0.p2, SixCrossedSmall1.p3, SixCrossedSmall1.p4, SixCrossedSmall1.p5, SixCrossedSmall2.p6, SixCrossedSmall2.p7, SixCrossedSmall2.p8, SixCrossedSmall3.p9, SixCrossedSmall3.p10, SixCrossedSmall3.p11]
private def g : Fin 13 → List (Term 6) := Fin.cons anchor (fun j => SectionEmbedding.liftTable first (low j))
private def pieces : List (Term 6 × Fin 13) := [(⟨1, ![0, 0, 0, 0, 0, 1]⟩, 1), (⟨1, ![0, 0, 0, 0, 0, 2]⟩, 2), (⟨1, ![0, 0, 0, 0, 1, 1]⟩, 3), (⟨1, ![0, 0, 0, 0, 1, 2]⟩, 4), (⟨1, ![0, 0, 0, 0, 2, 1]⟩, 5), (⟨1, ![0, 0, 0, 0, 2, 2]⟩, 6), (⟨1, ![0, 0, 0, 1, 0, 1]⟩, 3), (⟨1, ![0, 0, 0, 1, 0, 2]⟩, 4), (⟨1, ![0, 0, 0, 1, 1, 1]⟩, 7), (⟨1, ![0, 0, 0, 1, 1, 2]⟩, 8), (⟨1, ![0, 0, 0, 1, 2, 1]⟩, 9), (⟨1, ![0, 0, 0, 1, 2, 2]⟩, 10), (⟨1, ![0, 0, 0, 2, 0, 1]⟩, 5), (⟨1, ![0, 0, 0, 2, 0, 2]⟩, 6), (⟨1, ![0, 0, 0, 2, 1, 1]⟩, 9), (⟨1, ![0, 0, 0, 2, 1, 2]⟩, 10), (⟨1, ![0, 0, 0, 2, 2, 1]⟩, 11), (⟨1, ![0, 0, 0, 2, 2, 2]⟩, 12)]

private theorem checked : SectionCombination.check 2 1 1 (terms 8) g 0 [] pieces = true := by decide +kernel

theorem sign (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (h : x 2 < 1)
    (hc : (∑ i, x i * BlockGapCoordinates.ordinaryCost (weight U) (axes 8 i)) <
      -BlockGapCoordinates.expectation (weight U) BlockGapCoordinates.exceptional) : 0 < value x (terms 8) := by
  have H := SectionEmbedding.restrict_budget U 0 PrincipalCharts.firstThree (axes 8) first
    (by decide +kernel) x hx hc
  have hcover := ThreePrincipalCrossed.small_cover (x ∘ first) h
    (PrincipalCharts.unitary_three _ _ (fun i => hx (first i)) H)
  have anchor0 : 0 < value x anchor := by
    simpa only [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial] using anchor_pos U x hx hc
  have hlow (j : Fin 12) : 0 ≤ value (x ∘ first) (low j) := by
    fin_cases j
    · exact SixCrossedSmall0.p0_nonneg _ hcover
    · exact SixCrossedSmall0.p1_nonneg _ hcover
    · exact SixCrossedSmall0.p2_nonneg _ hcover
    · exact SixCrossedSmall1.p3_nonneg _ hcover
    · exact SixCrossedSmall1.p4_nonneg _ hcover
    · exact SixCrossedSmall1.p5_nonneg _ hcover
    · exact SixCrossedSmall2.p6_nonneg _ hcover
    · exact SixCrossedSmall2.p7_nonneg _ hcover
    · exact SixCrossedSmall2.p8_nonneg _ hcover
    · exact SixCrossedSmall3.p9_nonneg _ hcover
    · exact SixCrossedSmall3.p10_nonneg _ hcover
    · exact SixCrossedSmall3.p11_nonneg _ hcover
  have hg (j : Fin 13) : 0 ≤ value x (g j) := by
    refine Fin.cases anchor0.le (fun i => ?_) j
    change 0 ≤ value x (SectionEmbedding.liftTable first (low i))
    rw [SectionEmbedding.value_lift first first.injective]
    exact hlow i
  exact SectionCombination.value_pos_of_check 2 1 1 (terms 8) g 0 [] pieces checked x hx anchor0 (fun p _ => hg p.2)

end OMA.MDO4.SixCrossedSmallSign
