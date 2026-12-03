import MDO4.GaleNumeratorSectionSixPeelingAll
import MDO4.GalePeelingCheck

/-! The two short projections certify the signed numerator on every six-axis section. -/
namespace OMA.MDO4.GaleNumeratorSection.Six.Peeling

open GaleHeightNumerator (numerator)
open GaleMatchingCoordinates (extend)
open SixSectionData (axes terms)

/-- The actual sparse matching factor agrees with the height numerator at every real input. -/
theorem verified_identity (j : Fin 103) (x : Fin 6 → ℝ) :
    numerator (sectionGap (axes j) x) =
      (-12:ℝ)*12^10*extend (sectionGap (axes j) x) 2*SectionPolynomial.value x (terms j) :=
  identity GalePeelingCheck.separatesSubsets j x

end OMA.MDO4.GaleNumeratorSection.Six.Peeling
