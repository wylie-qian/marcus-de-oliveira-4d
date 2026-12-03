import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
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

private def reverseTimesTwelve : Matrix (Fin 14) (Fin 14) ℤ :=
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

private noncomputable def forwardℝ := augmented.map (Int.castRingHom ℝ)
private noncomputable def reverseℝ := reverseTimesTwelve.map (Int.castRingHom ℝ)

private theorem product_real : forwardℝ * reverseℝ =
    (12 : ℝ) • (1 : Matrix (Fin 14) (Fin 14) ℝ) := by
  rw [forwardℝ, reverseℝ, ← Matrix.map_mul, product_integer]
  ext i j
  by_cases h : i = j <;> simp [Matrix.map_apply, Matrix.ofNat_apply, h]

private theorem forward_chart (x : Fin 14 → ℝ) (i : Fin 14) :
    (forwardℝ *ᵥ x) i = x 0 + chart (x ∘ Fin.succ) i := by
  simp only [forwardℝ, augmented, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, chart,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Int.coe_castRingHom, Int.cast_one, one_mul,
    Function.comp_apply]

/-- Every real matching vector has thirteen Fourier coordinates after subtracting
a common constant. -/
theorem exists_constant_add_chart (g : Fin 14 → ℝ) :
    ∃ s : ℝ, ∃ x : Fin 13 → ℝ, g = fun i => s + chart x i := by
  let v := ((1/12 : ℝ) • (reverseℝ *ᵥ g))
  have h : forwardℝ *ᵥ v = g := by
    change forwardℝ *ᵥ ((1/12 : ℝ) • (reverseℝ *ᵥ g)) = g
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, product_real, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  exact ⟨v 0, v ∘ Fin.succ, funext fun i => (congrFun h i).symm.trans (forward_chart v i)⟩

end OMA.MDO4.GaleFourierChart
