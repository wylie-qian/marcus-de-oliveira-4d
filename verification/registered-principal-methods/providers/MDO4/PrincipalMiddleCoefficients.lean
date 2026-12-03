import MDO4.PrincipalDenseCoded
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck
import MDO4.SectionSupportTable

/-! The original unitary cost on the specified catalog supports. -/
namespace OMA.MDO4.PrincipalMiddleCoefficients

open scoped BigOperators Matrix
open BudgetSymmetry (BudgetOn)
open SectionFactorBudget (PositiveOnBudget)
open SixSectionData (axes terms)
open PrincipalDenseCoded (Raw code use_budget)
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

set_option maxRecDepth 140000
set_option maxHeartbeats 0

private theorem row59_pos : PositiveOnBudget (axes 59) (terms 59) :=
  fun _ x hx _ => SectionSupportTable.positive_of_coefficients (terms 59) (by decide +kernel) x hx

private theorem row64_pos : PositiveOnBudget (axes 64) (terms 64) :=
  fun _ x hx _ => SectionSupportTable.positive_of_coefficients (terms 64) (by decide +kernel) x hx

private theorem row65_pos : PositiveOnBudget (axes 65) (terms 65) :=
  fun _ x hx _ => SectionSupportTable.positive_of_coefficients (terms 65) (by decide +kernel) x hx

private theorem bounds59 : boundsCheck 59 = true := by decide +kernel

private theorem comparison59 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 59) (terms 59) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity59 : GaleNumeratorBudget.SectionIdentity (axes 59)
    (fun x => SectionPolynomial.value x (terms 59)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 59 bounds59 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison59

private theorem budget59 : BudgetOn (Finset.univ.map (axes 59)) :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 59) (Finset.Subset.refl _) (terms 59) identity59 row59_pos

private theorem code59 : code (Finset.univ.map (axes 59)) = 4916 := by decide +kernel

private theorem bounds64 : boundsCheck 64 = true := by decide +kernel

private theorem comparison64 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 64) (terms 64) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity64 : GaleNumeratorBudget.SectionIdentity (axes 64)
    (fun x => SectionPolynomial.value x (terms 64)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 64 bounds64 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison64

private theorem budget64 : BudgetOn (Finset.univ.map (axes 64)) :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 64) (Finset.Subset.refl _) (terms 64) identity64 row64_pos

private theorem code64 : code (Finset.univ.map (axes 64)) = 4902 := by decide +kernel

private theorem bounds65 : boundsCheck 65 = true := by decide +kernel

private theorem comparison65 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 65) (terms 65) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity65 : GaleNumeratorBudget.SectionIdentity (axes 65)
    (fun x => SectionPolynomial.value x (terms 65)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 65 bounds65 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison65

private theorem budget65 : BudgetOn (Finset.univ.map (axes 65)) :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 65) (Finset.Subset.refl _) (terms 65) identity65 row65_pos

private theorem code65 : code (Finset.univ.map (axes 65)) = 4901 := by decide +kernel

theorem certified : Raw [4916,4902,4901] := by
  intro V A M μ x hA hμ hx hg hn hcode
  rcases List.mem_cons.mp hcode with h | h
  · exact use_budget budget59 V A M μ x hA hμ hx hg hn (h.trans code59.symm)
  · rcases List.mem_cons.mp h with h | h
    · exact use_budget budget64 V A M μ x hA hμ hx hg hn (h.trans code64.symm)
    · exact use_budget budget65 V A M μ x hA hμ hx hg hn ((List.mem_singleton.mp h).trans code65.symm)

end OMA.MDO4.PrincipalMiddleCoefficients
