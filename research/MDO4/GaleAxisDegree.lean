import MDO4.EliminantAxisDegree
import MDO4.GaleCubicHeight
import MDO4.GaleEvaluationCorrect

/-! The indexed rectangle is affine, and the matching quartic has degree at most four,
along each physical ordinary block direction. -/
namespace OMA.MDO4.GaleAxisDegree

open scoped BigOperators
open EliminantAxisDegree (direction)
open GaleCubicHeight (heightCoefficient indexedQuartic_affine)
open GaleIndexedQuartic (cells indexedQuartic rectangleValues)
open GaleMatchingCoordinates (extend)

variable {R : Type*} [CommRing R]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cached_zero (a : Fin 13) (j : Fin 35) :
    let z := fun i => (GaleSectionValue.rowAxes GaleSectionValue.cachedRows[(cells j i).val]!)[a.val]!
    z 1 * z 2 - z 0 * z 3 = 0 := by
  revert a j
  decide +kernel

private theorem ordinary_int (a : Fin 13) (j : Fin 35) :
    rectangleValues (direction a : Fin 14 → ℤ) j = 0 := by
  have hd : (direction a : Fin 14 → ℤ) =
      fun i => BlockGapCoordinates.ordinaryInt a (SpectralMatching.basisIndex i) := by
    funext i
    exact Int.cast_id
  rw [hd]
  simpa only [rectangleValues, GaleEvaluationCorrect.ordinary_matching] using cached_zero a j

theorem map_rectangle {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 14 → R) (j : Fin 35) :
    f (rectangleValues x j) = rectangleValues (f ∘ x) j := by
  simp [rectangleValues, extend]

/-- All 35 quadratic rectangles vanish on each of the thirteen physical block rays. -/
theorem ordinary_rectangles (a : Fin 13) (j : Fin 35) :
    rectangleValues (direction a : Fin 14 → R) j = 0 := by
  have h := map_rectangle (Int.castRingHom R) (direction a : Fin 14 → ℤ) j
  rw [ordinary_int, map_zero] at h
  have hd : (direction a : Fin 14 → R) = (Int.castRingHom R) ∘ (direction a : Fin 14 → ℤ) := by
    funext i
    simp [direction]
  rw [hd]
  exact h.symm

/-- Along a null direction of the rectangle its increment is linear in the step size. -/
theorem rectangle_affine (x e : Fin 14 → R) (t : R) (j : Fin 35)
    (hz : rectangleValues e j = 0) :
    rectangleValues (x + t • e) j =
      rectangleValues x j + t * (rectangleValues (x+e) j - rectangleValues x j) := by
  have ext (u : R) (m : Fin 105) :
      extend (x + u • e) m = extend x m + u * extend e m := by
    simp only [extend, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have es (m : Fin 105) : extend (x+e) m = extend x m + extend e m := by
    simpa using ext 1 m
  simp only [rectangleValues, ext, es] at hz ⊢
  linear_combination t*(t-1)*hz

/-- The five coefficients work for every value of the ordinary coordinate, over any
commutative ring and with the other coordinates completely arbitrary. -/
theorem quartic_along_ordinary (x : Fin 14 → R) (a : Fin 13) :
    ∃ c : Fin 5 → R, ∀ t : R, indexedQuartic (x + t • direction a) =
      c 0 + t*c 1 + t^2*c 2 + t^3*c 3 + t^4*c 4 := by
  let u := rectangleValues x
  let v := fun j => rectangleValues (x + direction a) j - u j
  refine ⟨heightCoefficient u v, fun t => indexedQuartic_affine _ u v t ?_⟩
  exact fun j => rectangle_affine x _ t j (ordinary_rectangles a j)

end OMA.MDO4.GaleAxisDegree
