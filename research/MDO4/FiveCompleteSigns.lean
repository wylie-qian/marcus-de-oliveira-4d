import MDO4.FiveSignCases
import MDO4.FiveChamberStraight
import MDO4.FiveChamberOrder
import MDO4.FiveChamberFractional

/-! The strict sign on every genuine five-axis residual budget. -/
namespace OMA.MDO4.FiveCompleteSigns

open FiveSectionData (axes terms)
open SectionFactorBudget (PositiveOnBudget)

private theorem cover : ∀ j : Fin 73, j ∈ FiveSignCases.cases ∨ j ∈ FiveChamberStraight.cases ∨
    j ∈ FiveChamberOrder.cases ∨ j = 37 := by decide +kernel

/-- Every residual five-axis matching factor is strictly positive, including coordinate boundaries. -/
theorem evaluate_pos (j : Fin 73) : PositiveOnBudget (axes j) (terms j) := by
  rcases cover j with h | h | h | rfl
  · exact FiveSignCases.evaluate_pos j h
  · exact FiveChamberStraight.evaluate_pos j h
  · exact FiveChamberOrder.evaluate_pos j h
  · exact FiveChamberFractional.evaluate_pos

end OMA.MDO4.FiveCompleteSigns
