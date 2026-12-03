import MDO4.PrincipalCrossedDenseFaceSigns
import MDO4.PrincipalCrossedGroups
import MDO4.PrincipalCrossedSectionChecks

/-! The shared catalog certifies the complete supports of the selected sections. -/
namespace OMA.MDO4.PrincipalCrossedDenseFaceBudget

open BudgetSymmetry (BudgetOn)
open GaleNumeratorSection.Six (boundsCheck)
open GaleNumeratorSection.Six.Peeling (comparisonCheck)
open PrincipalCrossedCover (code)
open PrincipalCrossedGroups (RawBudget rowCodes full_of_rows raw_of_budget)
open SectionFactorBudget (PositiveOnBudget)
open SectionSupportTable (activeSet)
open SixSectionData (axes terms)

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def rows : List (Fin 103) := [39,40,44]
private def indices : Fin 3 → Fin 103 := OMA.MDO4.PrincipalCrossedDenseFace.indices0
private theorem row_codes : rowCodes rows = [6681,6677,6202] := by decide +kernel

private theorem signs (r : Fin 3) : PositiveOnBudget (axes (indices r)) (terms (indices r)) :=
  OMA.MDO4.PrincipalCrossedDenseFace.signs0 r

private theorem bounds (r : Fin 3) : boundsCheck (indices r) = true := by
  fin_cases r <;> decide +kernel

private theorem comparison (r : Fin 3) (a : Fin 2) : comparisonCheck (indices r) a = true := by
  fin_cases r <;> fin_cases a <;> decide +kernel

private theorem full (j : Fin 103) (hj : j ∈ rows) : BudgetOn (activeSet (axes j)) := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact PrincipalCrossedSectionChecks.closed 39 (bounds 0) (comparison 0) (signs 0) (Finset.Subset.refl _)
  · exact PrincipalCrossedSectionChecks.closed 40 (bounds 1) (comparison 1) (signs 1) (Finset.Subset.refl _)
  · exact PrincipalCrossedSectionChecks.closed 44 (bounds 2) (comparison 2) (signs 2) (Finset.Subset.refl _)

theorem budget : RawBudget (fun S => code S ∈ [6681,6677,6202]) :=
  raw_of_budget _ fun _ h => full_of_rows rows full (row_codes.symm ▸ h)

end OMA.MDO4.PrincipalCrossedDenseFaceBudget

#print axioms OMA.MDO4.PrincipalCrossedDenseFaceBudget.budget
