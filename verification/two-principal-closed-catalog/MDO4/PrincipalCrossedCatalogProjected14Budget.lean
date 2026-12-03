import MDO4.CompactCheckedProjected0
import MDO4.FiveSectionProjection
import MDO4.PrincipalCrossedGroups
import MDO4.PrincipalCrossedSectionChecks

/-! Seven projected cost terms certify the closed row-14 budget. -/
namespace OMA.MDO4.PrincipalCrossedCatalogProjected14Budget

open GaleNumeratorSection.Six (boundsCheck)
open GaleNumeratorSection.Six.Peeling (comparisonCheck)
open PrincipalCrossedCover (closed_code_iff code inClosed)
open PrincipalCrossedGroups (RawBudget raw_of_budget)
open SectionSupportTable (activeSet)
open SixSectionData (axes)

private theorem cases14 : code (activeSet (axes 14)) = 7048 := by decide +kernel

set_option maxRecDepth 48000 in
private theorem bounds : boundsCheck 14 = true := by decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem comparisons (i : Fin 2) : comparisonCheck 14 i = true := by
  fin_cases i <;> decide +kernel

theorem budget : RawBudget (fun S => inClosed (code S) [7048]) := by
  apply raw_of_budget
  intro S hS
  obtain ⟨m, hm, hh⟩ := hS
  rw [List.mem_singleton] at hm
  rw [hm, ← cases14] at hh
  exact PrincipalCrossedSectionChecks.closed 14 bounds comparisons
    (CompactCheckedProjected0.row14_pos_of_lower FiveSectionProjection.evaluate_pos_two_principals_ccf)
    ((closed_code_iff _ _).mp hh)

end OMA.MDO4.PrincipalCrossedCatalogProjected14Budget

#print axioms OMA.MDO4.PrincipalCrossedCatalogProjected14Budget.budget
