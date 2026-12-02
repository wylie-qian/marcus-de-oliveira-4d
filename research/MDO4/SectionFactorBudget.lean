import MDO4.SectionFactorization
import MDO4.SectionBudget

/-! Propagate the sign of factors along a genuine unitary budget. -/
namespace OMA.MDO4.SectionFactorBudget

open scoped BigOperators
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open SectionPolynomial (Term polynomial value eval₂_polynomial)
open SpectralOrbit (Unitary4)
variable {s : ℕ}

/-- Strict positivity of a sparse factor throughout its actual unitary cost region. -/
def PositiveOnBudget (axes : Fin s ↪ Fin 13) (l : List (Term s)) : Prop :=
  ∀ (U : Unitary4) (x : Fin s → ℝ), (∀ i, 0 ≤ x i) →
    (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional →
    0 < SectionBudget.evaluate x (polynomial l)

/-- A verified divisor of a strictly positive section inherits its sign from the origin. -/
theorem positive_factor (axes : Fin s ↪ Fin 13) (q f cofactor : List (Term s))
    (hq : PositiveOnBudget axes q) (ident : SectionFactorization.check 3 q [f,cofactor] = true)
    (hconstant : 0 < value (fun _ : Fin s => (0:ℤ)) f) : PositiveOnBudget axes f := by
  intro U x hx hcost
  rw [SectionBudget.evaluate, eval₂_polynomial]
  refine SectionFactorization.factor_pos_on_ray 3 q [f,cofactor] ident f List.mem_cons_self ?_ x ?_
  · have hmap := SectionFactorization.map_value (Int.castRingHom ℝ) (fun _ : Fin s => (0:ℤ)) f
    have hval : ((value (fun _ : Fin s => (0:ℤ)) f : ℤ) : ℝ) =
        value (fun _ : Fin s => (0:ℝ)) f := by
      simpa only [Int.coe_castRingHom, Function.comp_def, Int.cast_zero] using hmap
    rw [← hval]
    exact_mod_cast hconstant
  · intro t ht
    have hsum : 0 ≤ ∑ i, x i * ordinaryCost (weight U) (axes i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (ordinaryCost_nonneg U _)
    have hc : (∑ i, (t*x i) * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional := by
      calc
        _ = t * (∑ i, x i * ordinaryCost (weight U) (axes i)) := by simp [Finset.mul_sum, mul_assoc]
        _ ≤ _ := mul_le_of_le_one_left hsum ht.2
        _ < _ := hcost
    simpa only [SectionBudget.evaluate, eval₂_polynomial] using hq U (fun i => t*x i)
      (fun i => mul_nonneg ht.1 (hx i)) hc

/-- Positive factors with a verified product prove positivity of the complete section. -/
theorem positive_product (axes : Fin s ↪ Fin 13) (q : List (Term s)) (fs : List (List (Term s)))
    (hcheck : SectionFactorization.check 3 q fs = true) (hfs : ∀ f ∈ fs, PositiveOnBudget axes f) :
    PositiveOnBudget axes q := by
  intro U x hx hc
  rw [SectionBudget.evaluate, eval₂_polynomial, SectionFactorization.value_product_of_check 3 q fs hcheck]
  apply List.prod_pos
  intro v hv
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hv
  simpa only [SectionBudget.evaluate, eval₂_polynomial] using hfs f hf U x hx hc

end OMA.MDO4.SectionFactorBudget
