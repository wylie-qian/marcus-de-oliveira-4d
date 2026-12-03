import MDO4.ContactRectangleRows
import MDO4.PrincipalCrossedGroups

/-! One contact-rectangle certificate covers three closed one-principal sections. -/
namespace OMA.MDO4.PrincipalCrossedRectangle1

open PrincipalCrossedCover (code inClosed)
open PrincipalCrossedGroups (RawBudget closed_of_rows full_of_rows raw_of_budget rowCodes)

private def rows : List (Fin 103) := [49,60,83]

private theorem rectangles : ∀ j ∈ rows, j ∈ ContactRectangleRows.cases := by decide +kernel

private theorem codes : rowCodes rows = [5040,4914,4659] := by decide +kernel

theorem budget : RawBudget (fun S => inClosed (code S) [5040,4914,4659]) :=
  raw_of_budget _ fun _ hs =>
    closed_of_rows rows (fun j hj _ h => ContactRectangleRows.budgetOn_subset j (rectangles j hj) h)
      (codes.symm ▸ hs)

theorem full (rows : List (Fin 103)) (rectangles : ∀ j ∈ rows, j ∈ ContactRectangleRows.cases) :
    RawBudget (fun S => code S ∈ rowCodes rows) :=
  raw_of_budget _ fun _ hs =>
    full_of_rows rows (fun j hj => ContactRectangleRows.budgetOn j (rectangles j hj)) hs

end OMA.MDO4.PrincipalCrossedRectangle1

#print axioms OMA.MDO4.PrincipalCrossedRectangle1.budget
