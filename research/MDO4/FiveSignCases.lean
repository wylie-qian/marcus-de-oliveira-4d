import MDO4.FiveFactorBudget
import MDO4.FiveGraphPrincipal
import MDO4.FivePrincipalBernstein
import MDO4.FiveSubfaceBudget

/-! The five-axis rows whose strict sign already holds for every genuine unitary. -/
namespace OMA.MDO4.FiveSignCases

open SectionFactorBudget (PositiveOnBudget)
open FiveSectionData (axes terms)

def cases : Finset (Fin 73) :=
  FiveSectionPositivity.covered ∪ FiveSectionDeletion.cases ∪ FiveFactorBudget.cases ∪
    FiveSectionProjection.cases ∪ FiveSubfaceBudget.cases ∪ {18,3}

theorem cases_card : cases.card = 62 := by decide +kernel

/-- Strict positivity retains zero-coordinate faces and the full unitary budget in all 62 rows. -/
theorem evaluate_pos (j : Fin 73) (hj : j ∈ cases) : PositiveOnBudget (axes j) (terms j) := by
  simp only [cases, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with ((((h | h) | h) | h) | h) | rfl | rfl
  · exact fun U => FiveSectionPositivity.evaluate_pos U j h
  · exact fun U => FiveSectionDeletion.evaluate_pos U j h
  · exact FiveFactorBudget.evaluate_pos j h
  · exact fun U => FiveSectionProjection.evaluate_pos U j h
  · exact FiveSubfaceBudget.evaluate_pos j h
  · exact FivePrincipalBernstein.evaluate_pos
  · exact FiveGraphPrincipal.evaluate_pos

end OMA.MDO4.FiveSignCases
