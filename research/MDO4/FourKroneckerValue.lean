import MDO4.TripleKroneckerValue
import MDO4.FourSectionData

/-! Kernel checks of the encoded matching eliminants for all residual four-axis supports. -/

namespace OMA.MDO4.FourKroneckerValue

open SpectralCubic (quadratic)
open SpectralEliminant (eliminant)
open ExactDeterminant (evaluate)
open TripleKroneckerValue (base point gap cleared eliminant_eq_of_evaluate_cleared)

section KernelValues

set_option maxRecDepth 64000
set_option maxHeartbeats 40000000
set_option Elab.async false

private def checked (j : Fin 40) : Prop :=
  let v := point 6 base
  let g := gap (FourSectionData.axes j) v
  let q := SectionPolynomial.value v (FourSectionData.terms j)
  quadratic g ≠ 0 ∧ evaluate (cleared g) = -(3 : ℤ)^14 * (quadratic g)^12 * (4*q)^2

private instance (j : Fin 40) : Decidable (checked j) := by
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
private theorem check16 : checked 16 := by decide +kernel
private theorem check17 : checked 17 := by decide +kernel
private theorem check18 : checked 18 := by decide +kernel
private theorem check19 : checked 19 := by decide +kernel
private theorem check20 : checked 20 := by decide +kernel
private theorem check21 : checked 21 := by decide +kernel
private theorem check22 : checked 22 := by decide +kernel
private theorem check23 : checked 23 := by decide +kernel
private theorem check24 : checked 24 := by decide +kernel
private theorem check25 : checked 25 := by decide +kernel
private theorem check26 : checked 26 := by decide +kernel
private theorem check27 : checked 27 := by decide +kernel
private theorem check28 : checked 28 := by decide +kernel
private theorem check29 : checked 29 := by decide +kernel
private theorem check30 : checked 30 := by decide +kernel
private theorem check31 : checked 31 := by decide +kernel
private theorem check32 : checked 32 := by decide +kernel
private theorem check33 : checked 33 := by decide +kernel
private theorem check34 : checked 34 := by decide +kernel
private theorem check35 : checked 35 := by decide +kernel
private theorem check36 : checked 36 := by decide +kernel
private theorem check37 : checked 37 := by decide +kernel
private theorem check38 : checked 38 := by decide +kernel
private theorem check39 : checked 39 := by decide +kernel

private theorem checked_residual (j : Fin 40) : checked j := by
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
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39

end KernelValues

/-- The checked determinants and nonzero quadratics for all forty encoded residual supports. -/
theorem evaluate_residual_encoding (j : Fin 40) :
    let v := point 6 base
    let g := gap (FourSectionData.axes j) v
    let q := SectionPolynomial.value v (FourSectionData.terms j)
    quadratic g ≠ 0 ∧ evaluate (cleared g) = -(3 : ℤ)^14 * (quadratic g)^12 * (4*q)^2 :=
  checked_residual j

/-- The integer eliminant equals the normalized square at every encoded residual four-axis point. -/
theorem eliminant_residual_encoding (j : Fin 40) :
    eliminant (gap (FourSectionData.axes j) (point 6 base)) =
      -(432 : ℤ)*(SectionPolynomial.value (point 6 base) (FourSectionData.terms j))^2 := by
  obtain ⟨hk, hdet⟩ := evaluate_residual_encoding j
  exact eliminant_eq_of_evaluate_cleared _ _ hk hdet

end OMA.MDO4.FourKroneckerValue
