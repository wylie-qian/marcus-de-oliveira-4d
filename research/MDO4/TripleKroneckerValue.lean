import MDO4.ExactDeterminant
import MDO4.SpectralTangent
import MDO4.TripleSectionData

/-! Integer evaluations for Kronecker recovery of the three-axis sections. -/

namespace OMA.MDO4.TripleKroneckerValue

open scoped BigOperators Matrix
open Matrix SpectralMatching SpectralCubic
open SpectralEliminant (eliminant)
open ExactDeterminant (evaluate evaluate_eq_det)
open BlockGapCoordinates (exceptionalInt ordinaryInt)

/-- Matching coordinates for a choice of ordinary axes and integer coefficients. -/
def gap {s : ℕ} (axes : Fin s → Fin 13) (v : Fin s → ℤ) : Fin 14 → ℤ :=
  fun i => exceptionalInt (basisIndex i) + ∑ a, v a * ordinaryInt (axes a) (basisIndex i)

/-- The integer point for the radix-`d+1` positional substitution. -/
def point {s : ℕ} (d : ℕ) (b : ℤ) (a : Fin s) : ℤ := b^((d+1)^a.val)

/-- The Hessian with the common-height denominator cleared. -/
def cleared (g : Fin 14 → ℤ) : Matrix (Fin 14) (Fin 14) ℤ :=
  hessian (cubic g • ones - (3 * quadratic g) • g)

/-- A verified integer determinant at nonzero matching quadratic gives the eliminant value. -/
theorem eliminant_eq_of_evaluate_cleared (g : Fin 14 → ℤ) (q : ℤ) (hk : quadratic g ≠ 0)
    (hdet : evaluate (cleared g) = -(3 : ℤ)^14 * (quadratic g)^12 * (4*q)^2) :
    eliminant g = -(432 : ℤ)*q^2 := by
  have h := SpectralTangent.cleared_determinant_eq_eliminant g
  change (27 : ℤ) * (cleared g).det = _ at h
  rw [← evaluate_eq_det, hdet] at h
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (by decide : (3 : ℤ) ≠ 0)) (pow_ne_zero _ hk))
  rw [← h]
  ring

/-- The first residual three-axis section, comprising the three principal blocks. -/
def principalAxes : Fin 3 → Fin 13 := ![0, 1, 2]

/-- The normalized section root for the three principal blocks. -/
def principalRoot {R : Type*} [CommRing R] (v : Fin 3 → R) : R :=
  let x := v 0
  let y := v 1
  let z := v 2
  (1+x)*(1+y)*(1+z)*(1 - x*y - x*z - y*z + 2*x*y*z)

/-- The base used in the integer certificate. -/
def base : ℤ := 2^216

private def quadraticFactor (v : Fin 3 → ℤ) : ℤ :=
  1 + v 0*v 1 + v 0*v 2 + v 1*v 2

private def cubicFactor (v : Fin 3 → ℤ) : ℤ := 1 + v 0*v 1*v 2

private def refColumn : Fin 14 → ℤ := ![2, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0]
private def firstColumn : Fin 14 → ℤ := ![1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0]
private def secondColumn : Fin 14 → ℤ := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
private def thirdColumn : Fin 14 → ℤ := ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem principal_columns (i : Fin 14) :
    exceptionalInt (basisIndex i) = refColumn i ∧ ordinaryInt 0 (basisIndex i) = firstColumn i ∧
      ordinaryInt 1 (basisIndex i) = secondColumn i ∧ ordinaryInt 2 (basisIndex i) = thirdColumn i := by
  revert i
  decide +kernel

private theorem principal_entries (v : Fin 3 → ℤ) :
    gap principalAxes v = ![2+v 0+v 1+v 2, 1+v 0, 1+v 2, 1, 0, 1+v 0, v 0, 0, 0, 0, 1, 0, v 1, 0] := by
  funext i
  obtain ⟨he, h₀, h₁, h₂⟩ := principal_columns i
  rw [gap, Fin.sum_univ_three, show principalAxes 0 = 0 from rfl, show principalAxes 1 = 1 from rfl,
    show principalAxes 2 = 2 from rfl, he, h₀, h₁, h₂]
  fin_cases i <;> norm_num [refColumn, firstColumn, secondColumn, thirdColumn]
  all_goals ring

private theorem principal_quadratic (v : Fin 3 → ℤ) :
    quadratic (gap principalAxes v) = 2 * quadraticFactor v := by
  simp [principal_entries, quadratic, polar, hessian, Matrix.mulVec, dotProduct, sum14, ones, quadraticFactor]
  ring

private theorem principal_cubic (v : Fin 3 → ℤ) :
    cubic (gap principalAxes v) = 6 * cubicFactor v := by
  simp [principal_entries, cubic, polar, hessian, Matrix.mulVec, dotProduct, sum14, cubicFactor]
  ring

private theorem principal_quadratic_ne_zero : quadratic (gap principalAxes (point 6 base)) ≠ 0 := by
  rw [principal_quadratic]
  have h (i : Fin 3) : 0 < point 6 base i := pow_pos (by unfold base; positivity) _
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  unfold quadraticFactor
  positivity

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
/-- Kernel computation at the first three-axis Kronecker point. -/
theorem evaluate_principal_encoding :
    let v := point 6 base
    let g := gap principalAxes v
    evaluate (cleared g) = -(3 : ℤ)^14 * (quadratic g)^12 * (4*principalRoot v)^2 := by
  dsimp only
  rw [cleared, principal_quadratic, principal_cubic]
  decide +kernel

/-- The eliminant at `(b,b^7,b^49)` on the three principal axes, with `b=2^216`. -/
theorem eliminant_principal_encoding :
    eliminant (gap principalAxes (point 6 base)) = -(432 : ℤ)*(principalRoot (point 6 base))^2 :=
  eliminant_eq_of_evaluate_cleared _ _ principal_quadratic_ne_zero evaluate_principal_encoding

section KernelValues

set_option maxRecDepth 64000
set_option maxHeartbeats 40000000
set_option Elab.async false

private def checked (j : Fin 16) : Prop :=
  let v := point 6 base
  let g := gap (TripleSectionData.axes j) v
  let q := SectionPolynomial.value v (TripleSectionData.terms j)
  quadratic g ≠ 0 ∧ evaluate (cleared g) = -(3 : ℤ)^14 * (quadratic g)^12 * (4*q)^2

private instance (j : Fin 16) : Decidable (checked j) := by
  unfold checked
  infer_instance

private theorem check0 : checked 0 := by decide +kernel
private theorem check1 : checked 1 := by decide +kernel
private theorem check2 : checked 2 := by decide +kernel
private theorem check3 : checked 3 := by decide +kernel
private theorem check4 : checked 4 := by decide +kernel
private theorem check5 : checked 5 := by decide +kernel
private theorem check6 : checked 6 := by decide +kernel
private theorem check7 : checked 7 := by decide +kernel
private theorem check8 : checked 8 := by decide +kernel
private theorem check9 : checked 9 := by decide +kernel
private theorem check10 : checked 10 := by decide +kernel
private theorem check11 : checked 11 := by decide +kernel
private theorem check12 : checked 12 := by decide +kernel
private theorem check13 : checked 13 := by decide +kernel
private theorem check14 : checked 14 := by decide +kernel
private theorem check15 : checked 15 := by decide +kernel

private theorem checked_residual (j : Fin 16) : checked j := by
  fin_cases j
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15

end KernelValues

/-- The checked determinants and nonzero quadratics for all sixteen encoded residual triples. -/
theorem evaluate_residual_encoding (j : Fin 16) :
    let v := point 6 base
    let g := gap (TripleSectionData.axes j) v
    let q := SectionPolynomial.value v (TripleSectionData.terms j)
    quadratic g ≠ 0 ∧ evaluate (cleared g) = -(3 : ℤ)^14 * (quadratic g)^12 * (4*q)^2 :=
  checked_residual j

/-- The integer eliminant equals the normalized square at each residual triple's encoded point. -/
theorem eliminant_residual_encoding (j : Fin 16) :
    eliminant (gap (TripleSectionData.axes j) (point 6 base)) =
      -(432 : ℤ)*(SectionPolynomial.value (point 6 base) (TripleSectionData.terms j))^2 := by
  obtain ⟨hk, hdet⟩ := evaluate_residual_encoding j
  exact eliminant_eq_of_evaluate_cleared _ _ hk hdet

end OMA.MDO4.TripleKroneckerValue
