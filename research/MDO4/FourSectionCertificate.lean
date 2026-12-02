import MDO4.FourKroneckerValue
import MDO4.TripleSectionCertificate

/-! Exact signed square identities on all forty residual four-axis sections. -/
namespace OMA.MDO4.FourSectionCertificate

open MvPolynomial SpectralEliminant SpectralCoefficientBound SectionPolynomial
open FourSectionData (axes terms)

set_option maxRecDepth 16000 in
private theorem mass_bound : ∀ j, mass (terms j) ≤ 2^100 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem degrees_bound : ∀ j i, ∀ t ∈ terms j, t.powers i ≤ 3 := by decide +kernel

/-- Each four-axis square is an equality of integral polynomials for all coefficient values. -/
theorem residual_squares (j : Fin 40) :
    eliminant (sectionGap (axes j)) = -(432 : MvPolynomial (Fin 4) ℤ)*(polynomial (terms j))^2 := by
  apply SectionSquareCertificate.square_of_integer_evaluation (by decide) _ _
    (mass_bound j) (degrees_bound j)
  dsimp only
  rw [TripleSectionCertificate.eval_section_gap]
  exact FourKroneckerValue.eliminant_residual_encoding j

end OMA.MDO4.FourSectionCertificate
