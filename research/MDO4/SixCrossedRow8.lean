import MDO4.SixCrossedSmallSign
import MDO4.SixCrossedLarge1
import MDO4.SixCrossedLarge2

/-! Reassemble the original six-variable section on both sides of the principal threshold. -/
namespace OMA.MDO4.SixCrossedRow8

open SectionPolynomial (Term value)
open SixSectionData (axes terms)
open SixCrossedSmallSign (anchor anchor_pos face)

set_option maxRecDepth 32000

private def g : Fin 3 → List (Term 6) := ![anchor,
  SectionEmbedding.liftTable face SixCrossedLarge1.p,SectionEmbedding.liftTable face SixCrossedLarge2.p]

private def pieces : List (Term 6 × Fin 3) :=
  [(⟨1,![0,0,0,0,0,1]⟩,0),(⟨1,![0,0,0,0,0,1]⟩,1),(⟨1,![0,0,0,0,0,2]⟩,2)]

private theorem checked : SectionCombination.check 2 1 1 (terms 8) g 0 [] pieces = true := by decide +kernel

theorem evaluate_pos : SectionFactorBudget.PositiveOnBudget (axes 8) (terms 8) := by
  intro U x hx hc
  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial]
  by_cases h : x 2 < 1
  · exact SixCrossedSmallSign.sign U x hx h hc
  have hcost := SectionEmbedding.restrict_budget U 0 (FiveSectionData.axes 3) (axes 8) face
    (by decide +kernel) x hx hc
  let y := x ∘ face
  obtain ⟨z,hz,rep,hg⟩ := ThreePrincipalCrossed.large_cover _ y (fun i => hx (face i)) (le_of_not_gt h) hcost
  have hA : 0 < value x anchor := by
    simpa only [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial] using anchor_pos U x hx hc
  have H (j : Fin 3) : 0 ≤ value x (g j) := by
    fin_cases j
    · exact hA.le
    · change 0 ≤ value x (SectionEmbedding.liftTable face SixCrossedLarge1.p)
      rw [SectionEmbedding.value_lift face face.injective]
      exact SixCrossedLarge1.nonneg y z hz rep hg
    · change 0 ≤ value x (SectionEmbedding.liftTable face SixCrossedLarge2.p)
      rw [SectionEmbedding.value_lift face face.injective]
      exact SixCrossedLarge2.nonneg y z hz rep hg
  exact SectionCombination.value_pos_of_check 2 1 1 (terms 8) g 0 [] pieces checked x hx hA (fun w _ => H w.2)

end OMA.MDO4.SixCrossedRow8
