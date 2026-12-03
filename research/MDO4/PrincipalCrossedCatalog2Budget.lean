import MDO4.PrincipalCrossedCatalog2Signs
import MDO4.PrincipalCrossedGroups
import MDO4.PrincipalCrossedSectionChecks

/-! The shared catalog certifies the full closed faces of the five chosen sections. -/
namespace OMA.MDO4.PrincipalCrossedCatalog2Budget

open BudgetSymmetry (BudgetOn)
open GaleNumeratorSection.Six (boundsCheck)
open GaleNumeratorSection.Six.Peeling (comparisonCheck)
open PrincipalCrossedCover (code inClosed)
open PrincipalCrossedGroups (RawBudget rowCodes closed_of_rows raw_of_budget)
open SectionFactorBudget (PositiveOnBudget)
open SectionSupportTable (activeSet)
open SixSectionData (axes terms)

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def rows : List (Fin 103) := [14,18,23,25,31]
private def indices : Fin 5 → Fin 103 := OMA.MDO4.PrincipalCrossedCatalog2.indices0
private theorem row_codes : rowCodes rows = [7048,6948,6918,6768,6712] := by decide +kernel

private theorem signs (r : Fin 5) : PositiveOnBudget (axes (indices r)) (terms (indices r)) :=
  OMA.MDO4.PrincipalCrossedCatalog2.signs0 r

private theorem bounds (r : Fin 5) : boundsCheck (indices r) = true := by
  fin_cases r <;> decide +kernel

private theorem comparison (r : Fin 5) (a : Fin 2) : comparisonCheck (indices r) a = true := by
  fin_cases r <;> fin_cases a <;> decide +kernel

private theorem closed (j : Fin 103) (hj : j ∈ rows) (S : Finset (Fin 13))
    (hS : S ⊆ activeSet (axes j)) : BudgetOn S := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · exact PrincipalCrossedSectionChecks.closed 14 (bounds 0) (comparison 0) (signs 0) hS
  · exact PrincipalCrossedSectionChecks.closed 18 (bounds 1) (comparison 1) (signs 1) hS
  · exact PrincipalCrossedSectionChecks.closed 23 (bounds 2) (comparison 2) (signs 2) hS
  · exact PrincipalCrossedSectionChecks.closed 25 (bounds 3) (comparison 3) (signs 3) hS
  · exact PrincipalCrossedSectionChecks.closed 31 (bounds 4) (comparison 4) (signs 4) hS

theorem budget : RawBudget (fun S => inClosed (code S) [7048,6948,6918,6768,6712]) :=
  raw_of_budget _ fun _ h => closed_of_rows rows closed (row_codes.symm ▸ h)

end OMA.MDO4.PrincipalCrossedCatalog2Budget

#print axioms OMA.MDO4.PrincipalCrossedCatalog2Budget.budget
