import MDO4.CompactChamberTable
import MDO4.FiveChamberGenerators
import MDO4.PrincipalCrossedGroups
import MDO4.PrincipalCrossedSectionChecks

/-! On section 66 the projected unitary cost controls both negative terms of a common factor. -/
namespace OMA.MDO4.OnePrincipalClosedProjected66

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

private def projection : Fin 3 ↪ Fin 6 := ⟨![0,1,5], by decide +kernel⟩
private def generators66 : Fin 1 → Expr 6 := ![dcf projection]
private def strict66 : Fin 1 → Bool := ![false]
private def certificate66 : Certificate 6 1 :=
  ⟨terms 66,
   constTable 1,
   ![[⟨1, ![0,1,0,0,0,0]⟩, ⟨1, ![0,0,0,1,0,0]⟩]],
   [[⟨1, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0, 0]⟩], [⟨1, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0, 0]⟩], [⟨1, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 0, 1]⟩,
    ⟨1, ![0, 1, 0, 0, 0, 0]⟩]],
   1, ![2, 3, 3, 2, 2, 2], 14⟩

private theorem checked66 : check generators66 strict66 certificate66 = true := by
  decide +kernel

theorem row66_pos : PositiveOnBudget (axes 66) (terms 66) := by
  intro U x hx hc
  have hf := dcf_nonneg U (axes 66) 0 projection (by decide +kernel) x hx hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  apply section_pos _ _ _ checked66 x hx
  · intro i
    fin_cases i
    exact hf
  · intro i hi
    fin_cases i
    change false = true at hi
    cases hi

private theorem bounds : boundsCheck 66 = true := by decide +kernel
private theorem comparison (a : Fin 2) : comparisonCheck 66 a = true := by
  fin_cases a <;> decide +kernel
private def rows : List (Fin 103) := [66]
private theorem row_codes : rowCodes rows = [4792] := by decide +kernel

theorem budget : RawBudget (fun S => inClosed (code S) [4792]) := by
  apply raw_of_budget
  intro S hS
  apply closed_of_rows rows _ (row_codes.symm ▸ hS)
  intro j hj T hT
  have h : j = 66 := List.mem_singleton.mp hj
  subst j
  exact PrincipalCrossedSectionChecks.closed 66 bounds comparison row66_pos hT

end OMA.MDO4.OnePrincipalClosedProjected66
