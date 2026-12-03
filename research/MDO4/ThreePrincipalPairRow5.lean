import MDO4.ThreePrincipalPairFullSupport
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck
import MDO4.Row5Budget

/-! The full-support unitary budget on canonical ordered section 5. -/
namespace OMA.MDO4.ThreePrincipalPairRow5

open SixSectionData (axes terms)
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

set_option maxRecDepth 60000
set_option maxHeartbeats 0

private theorem bounds : boundsCheck 5 = true := by decide +kernel

private theorem comparisons (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 5) (terms 5) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identityOn : GaleNumeratorBudget.SectionIdentity (axes 5)
    (fun x => SectionPolynomial.value x (terms 5)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 5 bounds _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparisons

theorem certified : ThreePrincipalPairFullSupport.RawFull {0,1,2,3,7,9} := by
  have he : (Finset.univ.map (axes 5)) = ({0,1,2,3,7,9} : Finset (Fin 13)) := by decide +kernel
  rw [← he]
  exact ThreePrincipalPairFullSupport.of_section 5 identityOn Row5Budget.evaluate_pos

end OMA.MDO4.ThreePrincipalPairRow5
