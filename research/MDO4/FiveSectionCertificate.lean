import MDO4.FiveKroneckerValue
import MDO4.TripleSectionCertificate

/-! Exact signed square identities on the seventy-three residual five-axis sections. -/
namespace OMA.MDO4.FiveSectionCertificate

open MvPolynomial SpectralEliminant SpectralCoefficientBound SectionPolynomial
open FiveSectionData (axes terms)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem mass_bound : ∀ j, mass (terms j) ≤ 2^100 := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem degrees_bound : ∀ j i, ∀ t ∈ terms j, t.powers i ≤ 3 := by decide +kernel

/-- Each five-axis square is an equality of integral polynomials for all coefficient values. -/
theorem residual_squares (j : Fin 73) :
    eliminant (sectionGap (axes j)) = -(432 : MvPolynomial (Fin 5) ℤ)*(polynomial (terms j))^2 := by
  apply SectionSquareCertificate.square_of_integer_evaluation (by decide) _ _
    (mass_bound j) (degrees_bound j)
  dsimp only
  rw [TripleSectionCertificate.eval_section_gap]
  exact FiveKroneckerValue.eliminant_residual_encoding j

end OMA.MDO4.FiveSectionCertificate
