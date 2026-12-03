import MDO4.GaleNumeratorSectionHorner
import MDO4.GaleNumeratorSectionHornerBounds
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck

/-! Replace the arithmetic checks on a six-axis term list by checks on its packed tree. -/
namespace OMA.MDO4.GaleNumeratorSection.Six.Horner

open GaleHeightNumerator (numerator)
open GaleMatchingCoordinates (extend)
open GalePeelingCheck (weights)
open SectionTree (Level)
open SixSectionData (axes terms)

private theorem last_zero (r : Fin 2) : weights r (Fin.last 6) = 0 := by
  revert r
  decide +kernel

/-- Two Horner comparisons and the tree bound give the real identity for the original row. -/
theorem identity_of_checks (levels : Array Level) (root : ℕ) (j : Fin 103)
    (htable : SectionTree.terms 6 levels root = terms j)
    (hb : hornerBounds (axes j) levels root bits = true)
    (hp : ∀ r, hornerCheck (axes j) levels root (weights r) bits = true) (x : Fin 6 → ℝ) :
    numerator (sectionGap (axes j) x) =
      (-12:ℝ)*12^10*extend (sectionGap (axes j) x) 2*SectionPolynomial.value x (terms j) := by
  apply identity_of_subset_checks weights GalePeelingCheck.separatesSubsets last_zero j _ _ x
  · simpa only [hornerBounds_eq, htable, boundsCheck] using hb
  · intro r
    simpa only [hornerCheck_eq, htable] using hp r

end OMA.MDO4.GaleNumeratorSection.Six.Horner
