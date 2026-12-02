import MDO4.ReducedHeightValue

/-! Integer determinant checks for the seven slices of the third mixed five-cycle section. -/

namespace OMA.MDO4.MixedCycleThirdValues

open SpectralCubic (quadratic)
open TripleKroneckerValue (point gap)

/-- Ordinary axes of the third mixed five-cycle section. -/
def axes : Fin 6 → Fin 13 := ![0, 7, 8, 9, 11, 12]

def heightPart {R : Type*} [CommRing R] (b c e f : R) : R :=
  (1 + b) * (1 + c) * (1 + e + f) + (1 + b + c) * e * f

def cubicPart {R : Type*} [CommRing R] (b c d e f : R) : R :=
  heightPart b c e f + d * (1 + b + f) * (1 + c + e)

def signedPart {R : Type*} [CommRing R] (a b c d e f : R) : R :=
  (1 + a) * (cubicPart b c d e f - 4 * b * c * d * e * f) + a ^ 2 * d * heightPart b c e f

/-- The signed square root with constant one. -/
def factor {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  cubicPart (x 1) (x 2) (x 3) (x 4) (x 5) *
    signedPart (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

/-- Base for the five encoded coordinates. -/
abbrev base : ℤ := 2 ^ 216

/-- One sample fixes the principal coefficient to a small integer. -/
abbrev samplePoint (j : Fin 7) : Fin 6 → ℤ := Fin.cases (j.val : ℤ) (point 6 base)

/-- Exact reduced determinant condition at a sample. -/
def checked (j : Fin 7) : Prop :=
  let x := Fin.cases (j.val : ℤ) (point 6 base : Fin 5 → ℤ)
  let g := gap axes x
  quadratic g ≠ 0 ∧ ExactDeterminant.evaluateFast (ReducedHeightValue.matrix axes x) =
    -(3 : ℤ) ^ 4 * (quadratic g) ^ 2 * (4 * factor x) ^ 2

instance (j : Fin 7) : Decidable (checked j) := by
  unfold checked
  infer_instance

section Checks

set_option maxRecDepth 100000
set_option maxHeartbeats 160000000
set_option Elab.async false

private theorem sample_zero : checked 0 := by decide +kernel
private theorem sample_one : checked 1 := by decide +kernel
private theorem sample_two : checked 2 := by decide +kernel
private theorem sample_three : checked 3 := by decide +kernel
private theorem sample_four : checked 4 := by decide +kernel
private theorem sample_five : checked 5 := by decide +kernel
private theorem sample_six : checked 6 := by decide +kernel

/-- All seven principal-coordinate sample values are certified by the kernel. -/
theorem samples (j : Fin 7) : checked j := by
  fin_cases j
  · exact sample_zero
  · exact sample_one
  · exact sample_two
  · exact sample_three
  · exact sample_four
  · exact sample_five
  · exact sample_six

end Checks

end OMA.MDO4.MixedCycleThirdValues
