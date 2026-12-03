import MDO4.PrincipalPairClosed
import MDO4.GaleNumeratorBudget
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck
import MDO4.PrincipalFiberRows

/-! The unitary budget on the three-principal section with ordinary support {0,1,2,7,9,11}. -/
namespace OMA.MDO4.ThreePrincipalRow9

open SixSectionData (axes terms)
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds : boundsCheck 9 = true := by decide +kernel

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 9) (terms 9) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identityOn :
    GaleNumeratorBudget.SectionIdentity (axes 9) (fun x => SectionPolynomial.value x (terms 9)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 9 bounds _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparisons

theorem closed : PrincipalPairClosed.RawClosed {0,1,2,7,9,11} := by
  apply PrincipalPairClosed.rawClosed_of_budget
  intro S h
  have eq : (Finset.univ.map (axes 9)) = ({0,1,2,7,9,11} : Finset (Fin 13)) := by decide +kernel
  exact GaleNumeratorBudget.budgetOn_of_positive_terms (axes 9) (eq.symm ▸ h) (terms 9)
    identityOn PrincipalFiberRows.row9_pos

end OMA.MDO4.ThreePrincipalRow9
