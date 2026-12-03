import MDO4.ThreePrincipalPairFullSupport
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck
import MDO4.PackedSixHarmonicRow6

/-! The full-support unitary budget on canonical ordered section 6. -/
namespace OMA.MDO4.ThreePrincipalPairRow6

open SixSectionData (axes terms)
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

set_option maxRecDepth 60000
set_option maxHeartbeats 0

private theorem bounds : boundsCheck 6 = true := by decide +kernel

private theorem comparisons (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 6) (terms 6) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identityOn : GaleNumeratorBudget.SectionIdentity (axes 6)
    (fun x => SectionPolynomial.value x (terms 6)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 6 bounds _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparisons

theorem certified : ThreePrincipalPairFullSupport.RawFull {0,1,2,3,7,10} := by
  have he : (Finset.univ.map (axes 6)) = ({0,1,2,3,7,10} : Finset (Fin 13)) := by decide +kernel
  rw [← he]
  exact ThreePrincipalPairFullSupport.of_section 6 identityOn PackedSixHarmonicRow6.evaluate_pos

end OMA.MDO4.ThreePrincipalPairRow6
