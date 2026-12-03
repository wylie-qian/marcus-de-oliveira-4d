import MDO4.GaleNumeratorSectionSixPositive0
import MDO4.GaleNumeratorSectionSixPositive1

/-! The numerator identities on the ten six-axis tables with strictly positive coefficients. -/
namespace OMA.MDO4.GaleNumeratorSection.Six.Positive

open GaleHeightNumerator (numerator)
open GaleMatchingCoordinates (extend)
open SixSectionData (axes terms)

def cases : Finset (Fin 103) := Positive0.cases ∪ Positive1.cases

theorem identity (j : Fin 103) (hj : j ∈ cases) (x : Fin 6 → ℝ) :
    numerator (sectionGap (axes j) x) =
      (-12:ℝ)*12^10*extend (sectionGap (axes j) x) 2*SectionPolynomial.value x (terms j) := by
  rcases Finset.mem_union.mp hj with h | h
  · exact Positive0.identity j h x
  · exact Positive1.identity j h x

end OMA.MDO4.GaleNumeratorSection.Six.Positive
