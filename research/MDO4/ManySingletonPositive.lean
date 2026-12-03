import MDO4.PrincipalPairClosed
import MDO4.GaleNumeratorBudget
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck
import MDO4.SectionSupportTable

/-! A strictly positive polynomial on the nonnegative coordinates of section 95. -/
namespace OMA.MDO4.ManySingletonPositive

open SixSectionData (axes terms)
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds : boundsCheck 95 = true := by decide +kernel

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 95) (terms 95) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity95 :
    GaleNumeratorBudget.SectionIdentity (axes 95) (fun x => SectionPolynomial.value x (terms 95)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 95 bounds _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparisons

set_option maxRecDepth 36000 in
private theorem allPositive : SectionSupportTable.positiveCoefficients (terms 95) = true := by
  decide +kernel

/-- Nonnegative coordinates in this section give a positive numerator, excluding a strict budget failure. -/
theorem closed : PrincipalPairClosed.RawClosed {3,4,5,7,10,12} := by
  apply PrincipalPairClosed.rawClosed_of_budget
  intro S h
  have eq : (Finset.univ.map (axes 95)) = ({3,4,5,7,10,12} : Finset (Fin 13)) := by decide +kernel
  apply GaleNumeratorBudget.budgetOn_of_positive_terms (axes 95) (eq.symm ▸ h) (terms 95) identity95
  exact fun _ x hx _ => SectionSupportTable.positive_of_coefficients (terms 95) allPositive x hx

end OMA.MDO4.ManySingletonPositive
