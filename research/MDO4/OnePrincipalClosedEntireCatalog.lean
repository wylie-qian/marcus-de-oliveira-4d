import MDO4.OnePrincipalClosedTwoGuards
import MDO4.OnePrincipalClosedProjected66
import MDO4.OnePrincipalClosedMixed70
import MDO4.OnePrincipalClosedCrossed78And84
import MDO4.CompactChamberTable
import MDO4.FiveChamberGenerators
import MDO4.PrincipalCrossedGroups
import MDO4.PrincipalCrossedSectionChecks

/-! Direct unitary cost inequalities and their strictly positive factors certify the selected closed faces. -/
namespace OMA.MDO4.OnePrincipalClosedEntireCatalog

open scoped Matrix
open SectionExpression (Expr)
open CompactChamberTable FiveChamberGenerators
open SectionFactorBudget (PositiveOnBudget)
open SixSectionData (axes terms)
open BudgetSymmetry (BudgetOn)
open GaleNumeratorSection.Six (boundsCheck)
open GaleNumeratorSection.Six.Peeling (comparisonCheck)
open PrincipalCrossedCover (code inClosed)
open PrincipalCrossedGroups (RawBudget rowCodes closed_of_rows raw_of_budget)
open SectionSupportTable (activeSet)

set_option Elab.async false
set_option maxRecDepth 140000
set_option maxHeartbeats 0

private def rows : List (Fin 103) := [66,70,71,78,80,84]
private def indices : Fin 6 → Fin 103 := ![66,70,71,78,80,84]
private theorem row_codes : rowCodes rows = [4792,4778,4777,4668,4665,4654] := by decide +kernel
private theorem bounds (r : Fin 6) : boundsCheck (indices r) = true := by
  fin_cases r <;> decide +kernel
private theorem comparison (r : Fin 6) (a : Fin 2) : comparisonCheck (indices r) a = true := by
  fin_cases r <;> fin_cases a <;> decide +kernel

private theorem checked_faces (j : Fin 103) (hj : j ∈ rows) (S : Finset (Fin 13))
    (hS : S ⊆ activeSet (axes j)) : BudgetOn S := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact PrincipalCrossedSectionChecks.closed 66 (bounds 0) (comparison 0) OnePrincipalClosedProjected66.row66_pos hS
  · exact PrincipalCrossedSectionChecks.closed 70 (bounds 1) (comparison 1) OnePrincipalClosedMixed70.row70_pos hS
  · exact PrincipalCrossedSectionChecks.closed 71 (bounds 2) (comparison 2) OnePrincipalClosedTwoGuards.row71_pos hS
  · exact PrincipalCrossedSectionChecks.closed 78 (bounds 3) (comparison 3) OnePrincipalClosedCrossed78And84.row78_pos hS
  · exact PrincipalCrossedSectionChecks.closed 80 (bounds 4) (comparison 4) OnePrincipalClosedTwoGuards.row80_pos hS
  · exact PrincipalCrossedSectionChecks.closed 84 (bounds 5) (comparison 5) OnePrincipalClosedCrossed78And84.row84_pos hS

theorem budget : RawBudget (fun S => inClosed (code S) [4792,4778,4777,4668,4665,4654]) :=
  raw_of_budget _ fun _ h => closed_of_rows rows checked_faces (row_codes.symm ▸ h)

end OMA.MDO4.OnePrincipalClosedEntireCatalog
