import MDO4.PairedCycles46
import MDO4.PairedTriangle38
import MDO4.PrincipalCrossedGroups
import MDO4.PrincipalCrossedSectionChecks

/-! The two-principal matching exclusions share the same exact section evaluator. -/
namespace OMA.MDO4.PrincipalCrossedMatching2

open BudgetSymmetry (BudgetOn)
open GaleNumeratorSection.Six (boundsCheck)
open GaleNumeratorSection.Six.Peeling (comparisonCheck)
open PrincipalCrossedCover (code code_injective)
open PrincipalCrossedGroups (RawBudget raw_of_budget)
open SixSectionData (axes terms)

private def rows : Fin 2 → Fin 103 := ![38,46]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds (r : Fin 2) : boundsCheck (rows r) = true := by
  fin_cases r <;> decide +kernel

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparison (r a : Fin 2) : comparisonCheck (rows r) a = true := by
  fin_cases r <;> fin_cases a <;> decide +kernel

private theorem identity (r : Fin 2) : GaleNumeratorBudget.SectionIdentity (axes (rows r))
    (fun x => SectionPolynomial.value x (terms (rows r))) :=
  PrincipalCrossedSectionChecks.identity (rows r) (bounds r) (comparison r)

private theorem row_budget (S : Finset (Fin 13)) (hs : code S ∈ ([6682,6159] : List ℕ)) : BudgetOn S := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h
  · have e : code S = code ({0,1,3,8,9,11} : Finset (Fin 13)) :=
      h.trans (by decide +kernel)
    rw [code_injective e]
    exact PairedTriangle38.budgetOn_of_identity (identity 0)
  · have e : code S = code ({0,1,9,10,11,12} : Finset (Fin 13)) :=
      h.trans (by decide +kernel)
    rw [code_injective e]
    exact PairedCycles46.budgetOn_of_identity (identity 1)

theorem budget : RawBudget (fun S => code S ∈ [6682,6159]) :=
  raw_of_budget _ row_budget

end OMA.MDO4.PrincipalCrossedMatching2

#print axioms OMA.MDO4.PrincipalCrossedMatching2.budget
