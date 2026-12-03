import MDO4.PrincipalDenseCoded
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck
import MDO4.SectionSupportTable
import MDO4.PrincipalMiddleProjectedSigns

/-! The original unitary cost on the specified catalog supports. -/
namespace OMA.MDO4.PrincipalMiddleProjected

open scoped BigOperators Matrix
open BudgetSymmetry (BudgetOn)
open SectionFactorBudget (PositiveOnBudget)
open SixSectionData (axes terms)
open PrincipalDenseCoded (Raw code use_budget)
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

set_option maxRecDepth 140000
set_option maxHeartbeats 0

private theorem row58_pos : PositiveOnBudget (axes 58) (terms 58) :=
  PrincipalMiddleProjectedSigns.row58_pos

private theorem row62_pos : PositiveOnBudget (axes 62) (terms 62) :=
  PrincipalMiddleProjectedSigns.row62_pos

private theorem bounds58 : boundsCheck 58 = true := by decide +kernel

private theorem comparison58 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 58) (terms 58) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity58 : GaleNumeratorBudget.SectionIdentity (axes 58)
    (fun x => SectionPolynomial.value x (terms 58)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 58 bounds58 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison58

private theorem budget58 : BudgetOn (Finset.univ.map (axes 58)) :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 58) (Finset.Subset.refl _) (terms 58) identity58 row58_pos

private theorem code58 : code (Finset.univ.map (axes 58)) = 4920 := by decide +kernel

private theorem bounds62 : boundsCheck 62 = true := by decide +kernel

private theorem comparison62 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 62) (terms 62) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity62 : GaleNumeratorBudget.SectionIdentity (axes 62)
    (fun x => SectionPolynomial.value x (terms 62)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 62 bounds62 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison62

private theorem budget62 : BudgetOn (Finset.univ.map (axes 62)) :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 62) (Finset.Subset.refl _) (terms 62) identity62 row62_pos

private theorem code62 : code (Finset.univ.map (axes 62)) = 4906 := by decide +kernel

theorem certified : Raw [4920,4906] := by
  intro V A M μ x hA hμ hx hg hn hcode
  rcases List.mem_cons.mp hcode with h | h
  · exact use_budget budget58 V A M μ x hA hμ hx hg hn (h.trans code58.symm)
  · exact use_budget budget62 V A M μ x hA hμ hx hg hn ((List.mem_singleton.mp h).trans code62.symm)

end OMA.MDO4.PrincipalMiddleProjected
