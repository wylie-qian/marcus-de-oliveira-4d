import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GaleNumeratorSectionSixBounds
import MDO4.GaleNumeratorSectionSixPeelingComparisons

/-! The full family of six-axis numerator identities from the two packed comparisons per row. -/
namespace OMA.MDO4.GaleNumeratorSection.Six.Peeling

open GaleHeightNumerator (numerator)
open GaleMatchingCoordinates (extend)
open GalePackedHomogeneous (SeparatesSubsets)
open SixSectionData (axes terms)

private theorem last_zero (r : Fin 2) : weights r (Fin.last 6) = 0 := by
  revert r
  decide +kernel

/-- The compiled comparisons apply to every real point on every physical six-axis section. -/
theorem identity (hweights : SeparatesSubsets weights 10) (j : Fin 103) (x : Fin 6 → ℝ) :
    numerator (sectionGap (axes j) x) =
      (-12:ℝ)*12^10*extend (sectionGap (axes j) x) 2*SectionPolynomial.value x (terms j) :=
  identity_of_subset_checks weights hweights last_zero j (allBounds j) (comparison_checked j) x

end OMA.MDO4.GaleNumeratorSection.Six.Peeling
