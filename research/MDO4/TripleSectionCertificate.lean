import MDO4.TripleKroneckerValue
import MDO4.TripleSectionData
import MDO4.SectionSquareCertificate

/-! Recover the three-axis matching factors from exact integer determinants. -/
namespace OMA.MDO4.TripleSectionCertificate

open MvPolynomial SpectralEliminant SpectralCoefficientBound SectionPolynomial
open TripleKroneckerValue (gap point base)

private theorem mass_bound : ∀ j, mass (TripleSectionData.terms j) ≤ 2^100 := by decide +kernel

set_option maxRecDepth 12000 in
private theorem powers_bound : ∀ j i, ∀ t ∈ TripleSectionData.terms j, t.powers i ≤ 3 := by
  decide +kernel

/-- Integer specialization of the affine section agrees with the actual integral gap coordinates. -/
theorem eval_section_gap {s : ℕ} (axes : Fin s → Fin 13) (x : Fin s → ℤ) :
    MvPolynomial.eval x ∘ sectionGap axes = gap axes x := by
  funext i
  simp [sectionGap, gap, map_sum]

/-- Each residual three-axis identity follows from its single exact determinant value. -/
theorem square_of_value (j : Fin 16)
    (hv : eliminant (gap (TripleSectionData.axes j) (point 6 base)) =
      -(432 : ℤ)*(value (point 6 base) (TripleSectionData.terms j))^2) :
    eliminant (sectionGap (TripleSectionData.axes j)) =
      -(432 : MvPolynomial (Fin 3) ℤ)*(polynomial (TripleSectionData.terms j))^2 := by
  apply SectionSquareCertificate.square_of_integer_evaluation (by decide) _ _
    (mass_bound j) (powers_bound j)
  dsimp only
  rw [eval_section_gap]
  exact hv

/-- The three principal blocks give an exact polynomial identity for arbitrary coefficients. -/
theorem principal_square :
    eliminant (sectionGap (TripleSectionData.axes 0)) =
      -(432 : MvPolynomial (Fin 3) ℤ)*(polynomial (TripleSectionData.terms 0))^2 := by
  apply square_of_value
  change eliminant (gap TripleKroneckerValue.principalAxes (point 6 base)) = _
  rw [TripleKroneckerValue.eliminant_principal_encoding]
  have h : TripleKroneckerValue.principalRoot (point 6 base) =
      value (point 6 base) (TripleSectionData.terms 0) := by decide +kernel
  rw [h]

/-- The signed square holds over the entire integral polynomial ring on every residual triple. -/
theorem residual_squares (j : Fin 16) :
    eliminant (sectionGap (TripleSectionData.axes j)) =
      -(432 : MvPolynomial (Fin 3) ℤ)*(polynomial (TripleSectionData.terms j))^2 :=
  square_of_value j (TripleKroneckerValue.eliminant_residual_encoding j)

end OMA.MDO4.TripleSectionCertificate
