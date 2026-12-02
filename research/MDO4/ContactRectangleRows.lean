import MDO4.ContactRectangleBudget
import MDO4.SectionSupportTable
import MDO4.SixSectionData

/-! Six-axis sections and faces with a complete contact rectangle. -/
namespace OMA.MDO4.ContactRectangleRows

open BudgetSymmetry (BudgetOn budgetOn_map_iff)
open ContactOrbitData (axis)
open ContactRectangleBudget (rectangleSupport)
open SectionSupportTable (activeSet)
open SixSectionData (axes)

def cases : Finset (Fin 103) := {47,49,52,53,56,60,67,68,74,83,89,90,91,92,97}

theorem cases_card : cases.card = 15 := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 16000000 in
private theorem covers : ∀ j ∈ cases, ∃ r : Fin 24,
    (activeSet (axes j)).map (axis r).toEmbedding ⊆ rectangleSupport := by
  decide +kernel

/-- The rectangle survives whenever any of the ordinary coefficients of the section vanish. -/
theorem budgetOn_subset (j : Fin 103) (hj : j ∈ cases) {S : Finset (Fin 13)}
    (hS : S ⊆ activeSet (axes j)) : BudgetOn S := by
  obtain ⟨r, hr⟩ := covers j hj
  apply (budgetOn_map_iff r S).mp
  exact ContactRectangleBudget.budgetOn ((Finset.map_subset_map.mpr hS).trans hr)

theorem budgetOn (j : Fin 103) (hj : j ∈ cases) : BudgetOn (activeSet (axes j)) :=
  budgetOn_subset j hj (Finset.Subset.refl _)

end OMA.MDO4.ContactRectangleRows
