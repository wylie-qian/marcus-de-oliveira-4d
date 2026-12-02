import MDO4.ContactRectangleRows
import MDO4.RectangleRemainderSigns
import MDO4.SixKroneckerValue

/-! Budget bounds on closed sections from rectangle symmetry or a positive section factor. -/
namespace OMA.MDO4.RectangleBudgetCover

open BudgetSymmetry (BudgetOn)
open SectionSupportTable (activeSet)
open SixSectionData (axes)

def cases : Finset (Fin 103) := ContactRectangleRows.cases ∪ RectangleRemainderSigns.cases

theorem budgetOn_subset (j : Fin 103) (hj : j ∈ cases) {S : Finset (Fin 13)}
    (hs : S ⊆ activeSet (axes j)) : BudgetOn S := by
  rcases Finset.mem_union.mp hj with hr | hp
  · exact ContactRectangleRows.budgetOn_subset j hr hs
  · exact SectionBudget.budgetOn_of_section_square (axes j) hs _
      (SixKroneckerValue.square j) (RectangleRemainderSigns.evaluate_pos j hp)

end OMA.MDO4.RectangleBudgetCover
