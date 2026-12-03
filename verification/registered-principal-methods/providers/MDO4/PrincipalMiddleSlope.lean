import MDO4.PrincipalDenseCoded
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck
import MDO4.SectionSupportTable
import MDO4.PrincipalMiddleSlopeSign

/-! The original unitary cost on the specified catalog supports. -/
namespace OMA.MDO4.PrincipalMiddleSlope

open scoped BigOperators Matrix
open BudgetSymmetry (BudgetOn)
open SectionFactorBudget (PositiveOnBudget)
open SixSectionData (axes terms)
open PrincipalDenseCoded (Raw code use_budget)
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

set_option maxRecDepth 140000
set_option maxHeartbeats 0

private theorem row72_pos : PositiveOnBudget (axes 72) (terms 72) :=
  PrincipalMiddleSlopeSign.evaluate_pos

private theorem bounds72 : boundsCheck 72 = true := by decide +kernel

private theorem comparison72 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 72) (terms 72) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity72 : GaleNumeratorBudget.SectionIdentity (axes 72)
    (fun x => SectionPolynomial.value x (terms 72)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 72 bounds72 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison72

private theorem budget72 : BudgetOn (Finset.univ.map (axes 72)) :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 72) (Finset.Subset.refl _) (terms 72) identity72 row72_pos

private theorem code72 : code (Finset.univ.map (axes 72)) = 4774 := by decide +kernel

theorem certified : Raw [4774] := by
  intro V A M μ x hA hμ hx hg hn hcode
  exact use_budget budget72 V A M μ x hA hμ hx hg hn ((List.mem_singleton.mp hcode).trans code72.symm)

end OMA.MDO4.PrincipalMiddleSlope
