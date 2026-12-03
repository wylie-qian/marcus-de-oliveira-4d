import MDO4.GaleNumeratorSectionRow34Values
import MDO4.GaleSectionWeights

/-! The complete real polynomial identity on the six-axis support of row 34. -/
namespace OMA.MDO4.GaleNumeratorSection

open GaleHeightNumerator (numerator)
open GaleMatchingCoordinates (extend)
open GalePackedHomogeneous (checkShifted)
open GaleSectionWeights (weights)

private theorem weights_last (j : Fin 4) : weights j (Fin.last 6) = 0 := by
  revert j
  decide +kernel

private theorem row34_checks (j : Fin 4) :
    checkShifted (weights j) 68 (sectionNumerator Row34.axes) (comparison Row34.axes Row34.terms) = true := by
  apply checkShifted_of_fastCheck _ _ _ _ (weights_last j) Row34.degree_check Row34.mass_check
  fin_cases j
  · exact Row34.cross₀
  · exact Row34.cross₁
  · exact Row34.cross₂
  · exact Row34.cross₃

/-- The true height numerator equals the existing signed section polynomial times its exact factors. -/
theorem row34_identity (x : Fin 6 → ℝ) :
    numerator (sectionGap (SixSectionData.axes 34) x) =
      (-12:ℝ)*12^10*extend (sectionGap (SixSectionData.axes 34) x) 2*
        SectionPolynomial.value x (SixSectionData.terms 34) := by
  rw [Row34.axes_eq]
  exact real_identity_of_checks _ _ Row34.degree_check _ GaleSectionWeights.isolates 68 row34_checks x

end OMA.MDO4.GaleNumeratorSection
