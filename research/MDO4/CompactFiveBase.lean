import MDO4.CompactFiveFractional
import MDO4.FiveFactorBudget
import MDO4.FiveSectionProjection
import MDO4.FivePrincipalBernstein
import MDO4.FiveGraphPrincipal

/-! The small independent five-axis signs and the single fractional seed. -/

namespace OMA.MDO4.CompactFiveBase

open FiveSectionData (axes terms)
open SectionFactorBudget (PositiveOnBudget)

abbrev Sign (j : Fin 73) : Prop := PositiveOnBudget (axes j) (terms j)

def cases : Finset (Fin 73) := FiveSectionPositivity.covered ∪ FiveSectionDeletion.cases ∪
  FiveFactorBudget.cases ∪ FiveSectionProjection.cases ∪ {3, 18}

theorem cases_card : cases.card = 48 := by decide +kernel

theorem evaluate_pos (j : Fin 73) (h : j ∈ cases) : Sign j := by
  simp only [cases, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with (((h | h) | h) | h) | (rfl | rfl)
  · exact fun U => FiveSectionPositivity.evaluate_pos U j h
  · exact fun U => FiveSectionDeletion.evaluate_pos U j h
  · exact FiveFactorBudget.evaluate_pos j h
  · exact fun U => FiveSectionProjection.evaluate_pos U j h
  · exact FiveGraphPrincipal.evaluate_pos
  · exact FivePrincipalBernstein.evaluate_pos

theorem seed37 : Sign 37 := CompactFiveFractional.evaluate_pos

end OMA.MDO4.CompactFiveBase
