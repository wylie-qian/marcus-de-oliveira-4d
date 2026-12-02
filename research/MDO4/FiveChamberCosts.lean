import MDO4.CanonicalCrossedBudget
import MDO4.ThreeAxisPositivity

/-! The scalar polynomials furnished by the three canonical unitary costs. -/

namespace OMA.MDO4.FiveChamberCosts

open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open CanonicalMatrixBudget (canonicalObstruction)

/-- The common polynomial for the two crossed-pair bounds, ordered with
the distinguished axis first. -/
def crossed {R : Type*} [CommRing R] (a b c : R) : R := (1+b)*(1+c)+a*(1-b*c)

/-- The cleared reciprocal inequality for a principal axis, a singleton,
and a crossed pair. -/
def joint {R : Type*} [CommRing R] (a b c : R) : R := b+c-a*b*c

theorem dcf_nonneg (U : Unitary4) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcost : a*ordinaryCost (weight U) 0+b*ordinaryCost (weight U) 3+c*ordinaryCost (weight U) 9 <
      -expectation (weight U) exceptional) : 0 ≤ joint a b c := by
  rcases hb.eq_or_lt with hz | hb'
  · simp [joint, ← hz, hc]
  rcases hc.eq_or_lt with hz | hc'
  · simp [joint, ← hz, hb]
  have h := CanonicalMatrixBudget.unitary_dcf_reciprocal U a b c ha hb' hc'
    (by unfold canonicalObstruction; linarith only [hcost])
  rw [div_add_div _ _ hb'.ne' hc'.ne', lt_div_iff₀ (mul_pos hb' hc')] at h
  unfold joint
  nlinarith only [h]

theorem dff_pos (U : Unitary4) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcost : a*ordinaryCost (weight U) 0+b*ordinaryCost (weight U) 9+c*ordinaryCost (weight U) 10 <
      -expectation (weight U) exceptional) : 0 < crossed a b c := by
  unfold crossed
  apply SpectralOrbit.crossed_pair_cost_pos (A := Real.sqrt (ordinaryCost (weight U) 0))
    (F := Real.sqrt (ordinaryCost (weight U) 9)) (G := Real.sqrt (ordinaryCost (weight U) 10)) ha hb hc
  · simpa only [Real.sq_sqrt (ordinaryCost_nonneg U 0)] using CanonicalCrossedBudget.unitary_dff U
  · simp only [Real.sq_sqrt (ordinaryCost_nonneg U 0), Real.sq_sqrt (ordinaryCost_nonneg U 9),
      Real.sq_sqrt (ordinaryCost_nonneg U 10)]
    unfold canonicalObstruction
    linarith only [hcost]

theorem ccf_pos (U : Unitary4) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcost : a*ordinaryCost (weight U) 9+b*ordinaryCost (weight U) 3+c*ordinaryCost (weight U) 4 <
      -expectation (weight U) exceptional) : 0 < crossed a b c := by
  have h : b*ordinaryCost (weight U) 3+c*ordinaryCost (weight U) 4+a*ordinaryCost (weight U) 9 <
      -expectation (weight U) exceptional := by linarith only [hcost]
  have hp := ThreeAxisPositivity.mixedFactor_pos U 4 b c a hb hc ha h
  change 0 < b*c+b+c+a+1-b*c*a at hp
  unfold crossed
  nlinarith only [hp]

end OMA.MDO4.FiveChamberCosts
