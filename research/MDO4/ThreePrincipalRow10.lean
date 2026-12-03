import MDO4.PrincipalPairClosed
import MDO4.GaleNumeratorBudget
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck
import MDO4.PairedPrincipalBudget

/-! The unitary budget on the three-principal section with ordinary support {0,1,2,7,9,12}. -/
namespace OMA.MDO4.ThreePrincipalRow10

open SixSectionData (axes terms)
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds : boundsCheck 10 = true := by decide +kernel

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 10) (terms 10) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identityOn :
    GaleNumeratorBudget.SectionIdentity (axes 10) (fun x => SectionPolynomial.value x (terms 10)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 10 bounds _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparisons

theorem closed : PrincipalPairClosed.RawClosed {0,1,2,7,9,12} := by
  apply PrincipalPairClosed.rawClosed_of_budget
  intro S h
  have eq : (Finset.univ.map (axes 10)) = ({0,1,2,7,9,12} : Finset (Fin 13)) := by decide +kernel
  apply GaleNumeratorBudget.budgetOn_of_excluded (axes 10) (eq.symm ▸ h) identityOn
  intro U A m x hA hx _ hc hm hz
  exact PairedPrincipalBudget.excluded_of_unitary_root U A m x hA hx hc hm hz

end OMA.MDO4.ThreePrincipalRow10
