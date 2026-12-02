import MDO4.CompactSectionDegrees
import MDO4.CompactSectionArithmetic
import MDO4.SixKroneckerSquare

/-! Recover a matching square from the two evaluations of just the requested row. -/

namespace OMA.MDO4.CompactSectionSixSquare

open MvPolynomial SpectralCoefficientBound SpectralEliminant SectionPolynomial
open CompactSectionMixedBases (place)
open CompactSectionMixedSquare (base38 base40)
open SixSectionData (axes terms)

def box (j : Fin 103) (i : Fin 6) : ℕ := CompactSectionDegreeOf.degree (axes j i)

def point (j : Fin 103) (b : ℤ) (i : Fin 6) : ℤ := b^(place (box j) i)

def Sample (j : Fin 103) (b : ℤ) : Prop :=
  eliminant (MvPolynomial.eval (point j b) ∘ sectionGap (axes j)) =
    -(432:ℤ)*(value (point j b) (terms j))^2

set_option maxRecDepth 96000 in
set_option maxHeartbeats 0 in
private theorem terms_fit (j : Fin 103) :
    ∀ t ∈ terms j, ∀ i, 2*t.powers i ≤ box j i := by
  fin_cases j <;> decide +kernel

/-- No other sampled row is required for this conclusion. -/
theorem square_of_samples (j : Fin 103) (h38 : Sample j base38) (h40 : Sample j base40) :
    eliminant (sectionGap (axes j)) =
      -(432 : MvPolynomial (Fin 6) ℤ)*(polynomial (terms j))^2 := by
  apply CompactSectionMixedSquare.square_of_two (box j) (axes j) (terms j)
  · exact CompactSectionDegreeOf.eliminant_degreeOf (axes j)
  · exact terms_fit j
  · exact CompactSectionArithmetic.section_difference_bound (axes j) (polynomial (terms j))
      (PolynomialBounds.mono (majorized_polynomial _) (SixKroneckerSquare.terms_mass_le j))
  · exact h38
  · exact h40

end OMA.MDO4.CompactSectionSixSquare
