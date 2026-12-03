import MDO4.PrincipalCrossedGroups
import MDO4.PrincipalCrossedSectionChecks
import MDO4.RecursiveSectionProgram

/-! The two dense catalog rows certified by one principal-slack test. -/
namespace OMA.MDO4.PrincipalCrossedDenseElementary

open BudgetSymmetry (BudgetOn)
open GaleNumeratorSection.Six (boundsCheck)
open GaleNumeratorSection.Six.Peeling (comparisonCheck)
open PrincipalCrossedCover (code)
open PrincipalCrossedGroups (RawBudget full_of_rows raw_of_budget rowCodes)
open RecursiveSectionProgram (Easy)
open SectionFactorBudget (PositiveOnBudget)
open SectionSupportTable (activeSet)
open SixSectionData (axes terms)

private def rows : List (Fin 103) := [32,36]
private def index : Fin 2 → Fin 103 := ![32,36]
private theorem codes : rowCodes rows = [6708,6693] := by decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem signs (r : Fin 2) : PositiveOnBudget (axes (index r)) (terms (index r)) :=
  (Easy.principal 0 1 2).positive _ _ (by fin_cases r <;> decide +kernel)

set_option maxRecDepth 48000 in
private theorem bounds (r : Fin 2) : boundsCheck (index r) = true := by
  fin_cases r <;> decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem comparison (r i : Fin 2) : comparisonCheck (index r) i = true := by
  fin_cases r <;> fin_cases i <;> decide +kernel

private theorem rows_budget (j : Fin 103) (hj : j ∈ rows) : BudgetOn (activeSet (axes j)) := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · exact PrincipalCrossedSectionChecks.closed 32 (bounds 0) (comparison 0) (signs 0) (Finset.Subset.refl _)
  · exact PrincipalCrossedSectionChecks.closed 36 (bounds 1) (comparison 1) (signs 1) (Finset.Subset.refl _)

theorem budget : RawBudget (fun S => code S ∈ [6708,6693]) :=
  raw_of_budget _ fun _ hs => full_of_rows rows rows_budget (codes.symm ▸ hs)

end OMA.MDO4.PrincipalCrossedDenseElementary

#print axioms OMA.MDO4.PrincipalCrossedDenseElementary.budget
