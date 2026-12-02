import MDO4.CompactSectionBasis
import MDO4.CompactSectionValue
import MDO4.SixKroneckerSquare

/-! A full polynomial square checked with the common-kernel evaluator. -/
namespace OMA.MDO4.CompactSectionCheck

open SpectralCubic (quadratic)
open TripleKroneckerValue (gap)
open SectionPolynomial (Term)
open SixKroneckerKernel (CheckedAt Checked base exponent)
open CompactSectionBasis (axisZero)

/-- Test the original integer identity with the faster evaluators. -/
def FastCheckedAt (axes : Fin 6 → Fin 13) (terms : List (Term 6)) (i : Fin 3) : Prop :=
  let w := exponent i
  let x := CompactSectionValue.point 6 w
  let k := (CompactSectionHeight.invariants axes x).1
  let q := CompactSectionValue.evaluate 6 w terms
  k ≠ 0 ∧ CompactSectionHeight.evaluate axisZero axes x =
    -(3:ℤ)^4*k^2*(4*q)^2

instance (axes : Fin 6 → Fin 13) (terms : List (Term 6)) (i : Fin 3) :
    Decidable (FastCheckedAt axes terms i) := by
  unfold FastCheckedAt
  infer_instance

theorem check_of_fast (axes : Fin 6 → Fin 13) (terms : List (Term 6)) (i : Fin 3)
    (haxis : axes (Fin.last 5) = 0) (h : FastCheckedAt axes terms i) :
    CheckedAt axes terms i := by
  have hx : CompactSectionValue.point (s := 6) 6 (exponent i) = TripleKroneckerValue.point 6 (base i) :=
    funext (CompactSectionValue.point_eq 6 (exponent i))
  unfold FastCheckedAt at h
  dsimp only at h
  rw [CompactSectionHeight.invariants_eq,hx,CompactSectionValue.evaluate_eq,CompactSectionHeight.evaluate_eq_det _ _ _ haxis,
    ← ExactDeterminant.evaluateFast_eq_det] at h
  exact h

private def zeroAxes : Fin 6 → Fin 13 := ![5,1,2,3,4,0]

set_option maxRecDepth 96000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sample31 : FastCheckedAt zeroAxes (SixSectionData.terms 0) 0 := by decide +kernel
private theorem sample32 : FastCheckedAt zeroAxes (SixSectionData.terms 0) 1 := by decide +kernel
private theorem sample34 : FastCheckedAt zeroAxes (SixSectionData.terms 0) 2 := by decide +kernel

/-- The hard first six-axis section at the same three bases as the original calculation. -/
theorem checked_zero (i : Fin 3) : Checked 0 i := by
  have ha : (SixSectionData.axes 0 : Fin 6 → Fin 13) = zeroAxes := by decide +kernel
  change CheckedAt (SixSectionData.axes 0) (SixSectionData.terms 0) i
  rw [ha]
  apply check_of_fast _ _ _ (by decide)
  fin_cases i
  · exact sample31
  · exact sample32
  · exact sample34

/-- Three faster kernel evaluations recover the exact six-variable eliminant identity. -/
theorem square_zero :
    SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap (SixSectionData.axes 0)) =
      -(432 : MvPolynomial (Fin 6) ℤ)*(SectionPolynomial.polynomial (SixSectionData.terms 0))^2 :=
  SixKroneckerSquare.square_of_checked 0 checked_zero

end OMA.MDO4.CompactSectionCheck
