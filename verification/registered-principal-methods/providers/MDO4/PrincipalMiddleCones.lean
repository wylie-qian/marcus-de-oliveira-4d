import MDO4.PrincipalDenseCoded
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck
import MDO4.SectionSupportTable
import MDO4.PrincipalMiddleMixedConeSigns

/-! The original unitary cost on the specified catalog supports. -/
namespace OMA.MDO4.PrincipalMiddleCones

open scoped BigOperators Matrix
open BudgetSymmetry (BudgetOn)
open SectionFactorBudget (PositiveOnBudget)
open SixSectionData (axes terms)
open PrincipalDenseCoded (Raw code use_budget)
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

set_option maxRecDepth 140000
set_option maxHeartbeats 0

private theorem row50_pos : PositiveOnBudget (axes 50) (terms 50) :=
  PrincipalMiddleMixedConeSigns.row50_pos

private theorem row69_pos : PositiveOnBudget (axes 69) (terms 69) :=
  PrincipalMiddleMixedConeSigns.row69_pos

private theorem row76_pos : PositiveOnBudget (axes 76) (terms 76) :=
  PrincipalMiddleMixedConeSigns.row76_pos

private theorem bounds50 : boundsCheck 50 = true := by decide +kernel

private theorem comparison50 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 50) (terms 50) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity50 : GaleNumeratorBudget.SectionIdentity (axes 50)
    (fun x => SectionPolynomial.value x (terms 50)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 50 bounds50 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison50

private theorem budget50 : BudgetOn (Finset.univ.map (axes 50)) :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 50) (Finset.Subset.refl _) (terms 50) identity50 row50_pos

private theorem code50 : code (Finset.univ.map (axes 50)) = 5032 := by decide +kernel

private theorem bounds69 : boundsCheck 69 = true := by decide +kernel

private theorem comparison69 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 69) (terms 69) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity69 : GaleNumeratorBudget.SectionIdentity (axes 69)
    (fun x => SectionPolynomial.value x (terms 69)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 69 bounds69 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison69

private theorem budget69 : BudgetOn (Finset.univ.map (axes 69)) :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 69) (Finset.Subset.refl _) (terms 69) identity69 row69_pos

private theorem code69 : code (Finset.univ.map (axes 69)) = 4780 := by decide +kernel

private theorem bounds76 : boundsCheck 76 = true := by decide +kernel

private theorem comparison76 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 76) (terms 76) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity76 : GaleNumeratorBudget.SectionIdentity (axes 76)
    (fun x => SectionPolynomial.value x (terms 76)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 76 bounds76 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison76

private theorem budget76 : BudgetOn (Finset.univ.map (axes 76)) :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 76) (Finset.Subset.refl _) (terms 76) identity76 row76_pos

private theorem code76 : code (Finset.univ.map (axes 76)) = 4749 := by decide +kernel

theorem certified : Raw [5032,4780,4749] := by
  intro V A M μ x hA hμ hx hg hn hcode
  rcases List.mem_cons.mp hcode with h | h
  · exact use_budget budget50 V A M μ x hA hμ hx hg hn (h.trans code50.symm)
  · rcases List.mem_cons.mp h with h | h
    · exact use_budget budget69 V A M μ x hA hμ hx hg hn (h.trans code69.symm)
    · exact use_budget budget76 V A M μ x hA hμ hx hg hn ((List.mem_singleton.mp h).trans code76.symm)

end OMA.MDO4.PrincipalMiddleCones
