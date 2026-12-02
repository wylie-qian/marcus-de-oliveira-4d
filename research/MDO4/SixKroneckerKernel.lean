import MDO4.ReducedHeightValue
import MDO4.SixSectionData

/-! Shared kernel certificate at three bases for the six-axis integer evaluations. -/

namespace OMA.MDO4.SixKroneckerKernel

open scoped BigOperators
open SpectralCubic (quadratic)
open SpectralEliminant (eliminant)
open TripleKroneckerValue (point gap)
open SectionPolynomial (Term value)

/-- The individual bit widths keep each six-coordinate sample small. -/
def exponent : Fin 3 → ℕ := ![31, 32, 34]

/-- Distinct nonzero integer bases used together for coefficient recovery. -/
def base (i : Fin 3) : ℤ := 2^(exponent i)

theorem base_injective : Function.Injective base := by decide +kernel

theorem base_ne_zero (i : Fin 3) : base i ≠ 0 := by
  fin_cases i <;> decide +kernel

theorem base_product : (∏ i : Fin 3, base i) = (2 : ℤ)^97 := by
  decide +kernel

/-- Exact determinant check with the six axes written as a closed integer vector. -/
def CheckedAt (axes : Fin 6 → Fin 13) (terms : List (Term 6)) (i : Fin 3) : Prop :=
  let v := point 6 (base i)
  let g := gap axes v
  let q := value v terms
  quadratic g ≠ 0 ∧
    ExactDeterminant.evaluateFast (ReducedHeightValue.matrix axes v) =
      -(3 : ℤ)^4 * (quadratic g)^2 * (4*q)^2

instance (axes : Fin 6 → Fin 13) (terms : List (Term 6)) (i : Fin 3) :
    Decidable (CheckedAt axes terms i) := by
  unfold CheckedAt
  infer_instance

/-- The same check indexed by the common coefficient table. -/
def Checked (j : Fin 103) (i : Fin 3) : Prop :=
  CheckedAt (SixSectionData.axes j) (SixSectionData.terms j) i

/-- A checked determinant gives the eliminant value using the standard signed factor evaluator. -/
theorem eliminant_eq_of_checked (j : Fin 103) (i : Fin 3) (h : Checked j i) :
    let v := point 6 (base i)
    eliminant (gap (SixSectionData.axes j) v) =
      -(432 : ℤ)*(value v (SixSectionData.terms j))^2 := by
  exact ReducedHeightValue.eliminant_eq_of_reduced _ _ _ h.1 h.2

end OMA.MDO4.SixKroneckerKernel
