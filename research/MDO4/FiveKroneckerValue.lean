import MDO4.TripleKroneckerValue
import MDO4.FiveSectionData

/-! Kernel checks of the encoded matching eliminants for all residual five-axis supports. -/

namespace OMA.MDO4.FiveKroneckerValue

open SpectralCubic (quadratic)
open SpectralEliminant (eliminant)
open ExactDeterminant (evaluate evaluateFast evaluate_eq_det evaluateFast_eq_det)
open TripleKroneckerValue (base point gap cleared eliminant_eq_of_evaluate_cleared)

section KernelValues

set_option maxRecDepth 96000
set_option maxHeartbeats 160000000
set_option Elab.async false

private def checked (j : Fin 73) : Prop :=
  let v := point 6 base
  let g := gap (FiveSectionData.axes j) v
  let q := SectionPolynomial.value v (FiveSectionData.terms j)
  quadratic g ≠ 0 ∧ evaluateFast (cleared g) = -(3 : ℤ)^14 * (quadratic g)^12 * (4*q)^2

private instance (j : Fin 73) : Decidable (checked j) := by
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
private theorem check40 : checked 40 := by decide +kernel
private theorem check41 : checked 41 := by decide +kernel
private theorem check42 : checked 42 := by decide +kernel
private theorem check43 : checked 43 := by decide +kernel
private theorem check44 : checked 44 := by decide +kernel
private theorem check45 : checked 45 := by decide +kernel
private theorem check46 : checked 46 := by decide +kernel
private theorem check47 : checked 47 := by decide +kernel
private theorem check48 : checked 48 := by decide +kernel
private theorem check49 : checked 49 := by decide +kernel
private theorem check50 : checked 50 := by decide +kernel
private theorem check51 : checked 51 := by decide +kernel
private theorem check52 : checked 52 := by decide +kernel
private theorem check53 : checked 53 := by decide +kernel
private theorem check54 : checked 54 := by decide +kernel
private theorem check55 : checked 55 := by decide +kernel
private theorem check56 : checked 56 := by decide +kernel
private theorem check57 : checked 57 := by decide +kernel
private theorem check58 : checked 58 := by decide +kernel
private theorem check59 : checked 59 := by decide +kernel
private theorem check60 : checked 60 := by decide +kernel
private theorem check61 : checked 61 := by decide +kernel
private theorem check62 : checked 62 := by decide +kernel
private theorem check63 : checked 63 := by decide +kernel
private theorem check64 : checked 64 := by decide +kernel
private theorem check65 : checked 65 := by decide +kernel
private theorem check66 : checked 66 := by decide +kernel
private theorem check67 : checked 67 := by decide +kernel
private theorem check68 : checked 68 := by decide +kernel
private theorem check69 : checked 69 := by decide +kernel
private theorem check70 : checked 70 := by decide +kernel
private theorem check71 : checked 71 := by decide +kernel
private theorem check72 : checked 72 := by decide +kernel

private theorem checked_residual (j : Fin 73) : checked j := by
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
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
  · exact check56
  · exact check57
  · exact check58
  · exact check59
  · exact check60
  · exact check61
  · exact check62
  · exact check63
  · exact check64
  · exact check65
  · exact check66
  · exact check67
  · exact check68
  · exact check69
  · exact check70
  · exact check71
  · exact check72

end KernelValues

/-- The checked determinants and nonzero quadratics for all seventy-three encoded supports. -/
theorem evaluate_residual_encoding (j : Fin 73) :
    let v := point 6 base
    let g := gap (FiveSectionData.axes j) v
    let q := SectionPolynomial.value v (FiveSectionData.terms j)
    quadratic g ≠ 0 ∧ evaluate (cleared g) = -(3 : ℤ)^14 * (quadratic g)^12 * (4*q)^2 := by
  simpa only [checked, evaluate_eq_det, evaluateFast_eq_det] using checked_residual j

/-- The integer eliminant equals the normalized square at each encoded residual five-axis point. -/
theorem eliminant_residual_encoding (j : Fin 73) :
    eliminant (gap (FiveSectionData.axes j) (point 6 base)) =
      -(432 : ℤ)*(SectionPolynomial.value (point 6 base) (FiveSectionData.terms j))^2 := by
  obtain ⟨hk, hdet⟩ := evaluate_residual_encoding j
  exact eliminant_eq_of_evaluate_cleared _ _ hk hdet

end OMA.MDO4.FiveKroneckerValue
