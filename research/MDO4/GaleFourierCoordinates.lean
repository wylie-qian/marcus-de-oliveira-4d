import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Thirteen Fourier coordinates and a constant for the fourteen matching scores. -/
namespace OMA.MDO4.GaleFourierChart

open scoped BigOperators Matrix

/-- The integer Fourier coordinate map in the fourteen matching coordinates. -/
def basisData : Fin 14 → Fin 13 → ℤ :=
![
  ![1,0,0,0,1,0,0,0,1,0,0,0,1],
  ![0,0,-1,-1,0,0,1,0,1,0,1,0,0],
  ![0,0,0,1,0,1,0,1,0,0,0,0,1],
  ![0,1,0,0,0,1,0,0,0,1,1,0,0],
  ![-1,-1,0,0,0,0,1,1,0,0,0,1,0],
  ![0,0,-1,-1,0,0,-1,0,1,0,-1,0,0],
  ![1,0,0,0,-1,0,0,0,1,0,0,0,-1],
  ![-1,-1,0,0,0,0,-1,1,0,0,0,-1,0],
  ![0,0,1,0,-1,0,0,0,0,1,0,-1,0],
  ![0,0,0,1,0,-1,0,1,0,0,0,0,-1],
  ![0,1,0,0,0,1,0,0,0,-1,-1,0,0],
  ![0,0,0,1,0,1,0,-1,0,0,0,0,-1],
  ![1,0,0,0,1,0,0,0,-1,0,0,0,-1],
  ![0,0,1,0,-1,0,0,0,0,-1,0,1,0]]

/-- The four intercepts and the nine character coefficients in row-major order. -/
def chart {R : Type*} [CommRing R] (u : Fin 13 → R) (i : Fin 14) : R :=
  ∑ j, (basisData i j : R)*u j

private def augmented : Matrix (Fin 14) (Fin 14) ℤ :=
  Matrix.of fun i => Fin.cons 1 (basisData i)

/-- The integer inverse of the augmented Fourier matrix, multiplied by twelve. -/
def reverseTimesTwelve : Matrix (Fin 14) (Fin 14) ℤ :=
  Matrix.of ![
  ![0,3,2,-1,-1,3,-4,-1,3,2,-1,2,2,3],
  ![0,0,4,-2,-2,0,4,-2,0,-2,-2,-2,4,0],
  ![0,0,-2,4,-2,0,-2,-2,0,4,4,-2,-2,0],
  ![6,-6,-8,4,4,-6,4,4,0,-2,4,-2,-2,0],
  ![0,0,4,-2,-2,0,-2,-2,0,4,-2,4,-2,0],
  ![6,-3,-6,3,3,-3,0,3,-3,0,3,0,0,-3],
  ![0,-3,0,3,3,-3,6,3,-3,-6,3,0,0,-3],
  ![0,3,0,-3,3,-3,0,-3,3,0,3,0,0,-3],
  ![0,-3,0,3,3,-3,6,3,-3,0,3,-6,0,-3],
  ![6,-3,-6,3,3,-3,6,3,-3,0,3,0,-6,-3],
  ![0,-3,0,3,3,3,0,-3,3,0,-3,0,0,-3],
  ![0,3,0,3,-3,-3,0,3,-3,0,-3,0,0,3],
  ![0,-3,0,3,3,3,0,-3,-3,0,-3,0,0,3],
  ![0,3,6,-3,-3,3,-6,-3,3,0,-3,0,0,3]]

set_option maxHeartbeats 12000000 in
private theorem product_entry (i j : Fin 14) :
    ((List.finRange 14).map fun k => augmented i k*reverseTimesTwelve k j).sum =
      12*(if i=j then 1 else 0) := by
  revert i j
  decide +kernel

private theorem product_integer : augmented * reverseTimesTwelve =
    (12 : ℤ) • (1 : Matrix (Fin 14) (Fin 14) ℤ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  simpa only [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange] using
    product_entry i j

variable {R : Type*} [CommRing R]

private theorem product_cast :
    augmented.map (Int.castRingHom R) * reverseTimesTwelve.map (Int.castRingHom R) =
      (12 : R) • (1 : Matrix (Fin 14) (Fin 14) R) := by
  rw [← Matrix.map_mul, product_integer]
  ext i j
  by_cases h : i = j <;> simp [Matrix.map_apply, Matrix.ofNat_apply, h]

private theorem forward_chart (x : Fin 14 → R) (i : Fin 14) :
    (augmented.map (Int.castRingHom R) *ᵥ x) i = x 0 + chart (x ∘ Fin.succ) i := by
  simp only [augmented, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, chart,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Int.coe_castRingHom, Int.cast_one, one_mul,
    Function.comp_apply]

private def inverseCoordinates (g : Fin 14 → R) : Fin 14 → R :=
  reverseTimesTwelve.map (Int.castRingHom R) *ᵥ g

/-- The constant in the Fourier decomposition of a score multiplied by twelve. -/
def constantTimesTwelve (g : Fin 14 → R) : R := inverseCoordinates g 0

/-- The thirteen Fourier parameters of a score multiplied by twelve. -/
def parametersTimesTwelve (g : Fin 14 → R) (j : Fin 13) : R := inverseCoordinates g j.succ

theorem parametersTimesTwelve_apply (g : Fin 14 → R) (j : Fin 13) :
    parametersTimesTwelve g j = ∑ i, (reverseTimesTwelve j.succ i : R) * g i := rfl

theorem recover_timesTwelve (g : Fin 14 → R) (i : Fin 14) :
    12 * g i = constantTimesTwelve g + chart (parametersTimesTwelve g) i := by
  have h : augmented.map (Int.castRingHom R) *ᵥ inverseCoordinates g = (12 : R) • g := by
    rw [inverseCoordinates, Matrix.mulVec_mulVec, product_cast, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact (congrFun h i).symm.trans (forward_chart (inverseCoordinates g) i)

set_option maxHeartbeats 1800000 in
private theorem reverse_row_sum (j : Fin 13) : ∑ i, reverseTimesTwelve j.succ i = 0 := by
  have h : ∀ j : Fin 13, ((List.finRange 14).map (reverseTimesTwelve j.succ)).sum = 0 := by
    decide +kernel
  simpa only [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange] using h j

/-- The recovered Fourier parameters are invariant under adding a common constant. -/
theorem parametersTimesTwelve_add_constant (g : Fin 14 → R) (s : R) :
    parametersTimesTwelve (fun i => s + g i) = parametersTimesTwelve g := by
  funext j
  have hs : ∑ i, (reverseTimesTwelve j.succ i : R) = 0 := by
    rw [← Int.cast_sum, reverse_row_sum, Int.cast_zero]
  simp only [parametersTimesTwelve_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    hs, zero_mul, zero_add]

theorem chart_smul (s : R) (u : Fin 13 → R) : chart (s • u) = s • chart u := by
  funext i
  simp only [chart, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The inverse table gives an exact decomposition of any real matching score. -/
theorem decompose (g : Fin 14 → ℝ) (i : Fin 14) :
    g i = constantTimesTwelve g / 12 + chart ((1/12 : ℝ) • parametersTimesTwelve g) i := by
  rw [chart_smul, Pi.smul_apply, smul_eq_mul]
  linarith only [recover_timesTwelve g i]

/-- Every real matching vector has thirteen Fourier coordinates after subtracting
a common constant. -/
theorem exists_constant_add_chart (g : Fin 14 → ℝ) :
    ∃ s : ℝ, ∃ x : Fin 13 → ℝ, g = fun i => s + chart x i := by
  exact ⟨constantTimesTwelve g / 12, (1/12 : ℝ) • parametersTimesTwelve g, funext (decompose g)⟩

end OMA.MDO4.GaleFourierChart
