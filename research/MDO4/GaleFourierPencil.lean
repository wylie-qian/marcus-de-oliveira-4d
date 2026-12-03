import MDO4.GaleFourierCoordinates
import MDO4.GaleCubicHeight

/-! Affine height on the indexed rectangles in the real Fourier chart. -/
namespace OMA.MDO4.GaleFourierChart

open scoped BigOperators Matrix
open GaleIndexedQuartic (cells rectangleValues indexedQuartic)
open GaleMatchingCoordinates (linear extend)
open GaleCubicHeight (slopes heightCoefficient)

private def active (j : Fin 35) : Bool :=
  (9 ≤ j.val && j.val ≤ 14) || (19 ≤ j.val && j.val ≤ 30)

private def heightUnit (m : Fin 105) : ℤ := ((List.finRange 14).map fun i => linear m i).sum

private theorem heightUnit_eq (m : Fin 105) : heightUnit m = ∑ i, linear m i := by
  simp only [heightUnit, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
private theorem heightCells (j : Fin 35) (i : Fin 4) :
    heightUnit (cells j i) = if active j && i.val == 3 then 1 else 0 := by
  revert i
  fin_cases j <;> decide +kernel

variable {R : Type*} [CommRing R]

private theorem extend_shift (g : Fin 14 → R) (t : R) (m : Fin 105) :
    extend (fun i => t-g i) m = t*(heightUnit m : R)-extend g m := by
  rw [heightUnit_eq]
  simp only [extend, Int.cast_sum, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Which first cell contributes the linear height term of a covering rectangle. -/
def actualSlope (g : Fin 14 → R) (j : Fin 35) : R :=
  if active j then extend g (cells j 0) else 0

theorem rectangle_affine (g : Fin 14 → R) (t : R) (j : Fin 35) :
    rectangleValues (fun i => t-g i) j = rectangleValues g j+t*actualSlope g j := by
  simp only [rectangleValues, extend_shift, heightCells, Fin.val_zero, Fin.val_one,
    actualSlope]
  cases active j
  · simp
  · simp
    ring

private def slopeCoeff (j : Fin 35) (i : Fin 13) : ℤ :=
  if active j then ((List.finRange 14).map fun k => linear (cells j 0) k*basisData k i).sum else 0

private def unit (i j : Fin 13) : ℤ := if i.val=j.val then 1 else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 28000000 in
private theorem slopeCoeff_eq (j : Fin 35) (i : Fin 13) :
    slopeCoeff j i = slopes (unit i 0) (unit i 1) (unit i 2) (unit i 3) j := by
  revert i
  fin_cases j <;> decide +kernel

private theorem slopeCoeff_sum (j : Fin 35) (u : Fin 13 → R) :
    actualSlope (chart u) j = ∑ i, (slopeCoeff j i : R)*u i := by
  by_cases hj : active j
  · simp only [actualSlope, slopeCoeff, if_pos hj, extend, chart, Finset.mul_sum,
      ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Int.cast_sum, Finset.sum_mul, Int.cast_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [actualSlope, slopeCoeff, hj]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem actualSlope_chart (u : Fin 13 → R) (j : Fin 35) :
    actualSlope (chart u) j = slopes (u 0) (u 1) (u 2) (u 3) j := by
  rw [slopeCoeff_sum]
  simp only [slopeCoeff_eq]
  fin_cases j <;>
    norm_num [slopes, unit, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ] <;>
    ring!

/-- The selected matching is twice the negative sum of the indicated intercepts. -/
theorem matching_of_chart (u : Fin 13 → R) :
    extend (chart u) 2 = -2*(u 0+u 1+u 2) := by
  have h := actualSlope_chart u 11
  change extend (chart u) 2 = -2*(u 0+u 1+u 2) at h
  exact h

theorem rectangle_of_chart (u : Fin 13 → R) (t : R) (j : Fin 35) :
    rectangleValues (fun i => t-chart u i) j =
      rectangleValues (chart u) j+t*slopes (u 0) (u 1) (u 2) (u 3) j := by
  rw [rectangle_affine, actualSlope_chart]

/-- The actual indexed pencil has no fourth height term. Its cubic term separates
into a linear expression of the rectangle constants and an intercept factor. -/
theorem indexedQuartic_of_chart (u : Fin 13 → R) (t : R) :
    let v := slopes (u 0) (u 1) (u 2) (u 3)
    let r := rectangleValues (chart u)
    let coeff := heightCoefficient r v
    indexedQuartic (fun i => t-chart u i) =
      coeff 0+t*coeff 1+t^2*coeff 2+
      t^3*(64*(u 0+u 1+u 2)*GaleCubicHeight.κ (u 0) (u 1) (u 2) (u 3)*GaleCubicHeight.addConst r) := by
  dsimp only
  rw [GaleCubicHeight.indexedQuartic_affine _ _ _ t (rectangle_of_chart u t),
    GaleCubicHeight.heightCoefficient_three, GaleCubicHeight.cubic_from_slopes,
    GaleCubicHeight.heightCoefficient_four, GaleCubicHeight.fourth_from_slopes, mul_zero, add_zero]

end OMA.MDO4.GaleFourierChart
