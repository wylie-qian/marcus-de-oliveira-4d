import MDO4.PrincipalDenseCoded
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck
import MDO4.SectionSupportTable
import MDO4.PrincipalMiddleCrossed54

/-! The original unitary cost on the specified catalog supports. -/
namespace OMA.MDO4.PrincipalMiddleCrossed

open scoped BigOperators Matrix
open BudgetSymmetry (BudgetOn)
open SectionFactorBudget (PositiveOnBudget)
open SixSectionData (axes terms)
open PrincipalDenseCoded (Raw code use_budget)
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

set_option maxRecDepth 140000
set_option maxHeartbeats 0

private theorem row54_pos : PositiveOnBudget (axes 54) (terms 54) :=
  PrincipalMiddleCrossed54.row54_pos

private theorem bounds54 : boundsCheck 54 = true := by decide +kernel

private theorem comparison54 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 54) (terms 54) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity54 : GaleNumeratorBudget.SectionIdentity (axes 54)
    (fun x => SectionPolynomial.value x (terms 54)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 54 bounds54 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison54

private theorem budget54 : BudgetOn (Finset.univ.map (axes 54)) :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 54) (Finset.Subset.refl _) (terms 54) identity54 row54_pos

private theorem code54 : code (Finset.univ.map (axes 54)) = 5016 := by decide +kernel

theorem certified : Raw [5016] := by
  intro V A M μ x hA hμ hx hg hn hcode
  exact use_budget budget54 V A M μ x hA hμ hx hg hn ((List.mem_singleton.mp hcode).trans code54.symm)

end OMA.MDO4.PrincipalMiddleCrossed
