import MDO4.SectionFactorBudget
import MDO4.BudgetSymmetry

/-! Transport a positive face factor to a larger set of ordinary coefficients. -/
namespace OMA.MDO4.SectionEmbedding

open scoped BigOperators
open SectionPolynomial (Term value polynomial eval₂_polynomial)
open SectionFactorBudget (PositiveOnBudget)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open BudgetSymmetry (stabilizerUnitary exceptional_stabilizer ordinaryCost_stabilizer)

variable {m n : ℕ}

private def extendPowers (f : Fin m → Fin n) (a : Fin m → ℕ) (j : Fin n) : ℕ :=
  ∑ i, if f i = j then a i else 0

private theorem extend_at (f : Fin m → Fin n) (hf : Function.Injective f) (a : Fin m → ℕ) (j : Fin m) :
    extendPowers f a (f j) = a j := by simp [extendPowers, hf.eq_iff]

private theorem extend_outside (f : Fin m ↪ Fin n) (a : Fin m → ℕ) (j : Fin n)
    (h : j ∉ Finset.univ.map f) : extendPowers f a j = 0 := by
  have hne (i : Fin m) : f i ≠ j := fun hi => h (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  simp [extendPowers, hne]

/-- Lift a sparse face polynomial to the larger list of variables. -/
def liftTable (f : Fin m → Fin n) (l : List (Term m)) : List (Term n) :=
  l.map fun t => ⟨t.coefficient, extendPowers f t.powers⟩

private theorem prod_lift {R : Type*} [CommRing R] (e : Fin m ↪ Fin n) (x : Fin n → R) (a : Fin m → ℕ) :
    (∏ j, x j ^ extendPowers e a j) = ∏ i, x (e i) ^ a i := by
  let g := fun j => x j ^ extendPowers e a j
  calc
    (∏ j, g j) = ∏ j ∈ Finset.univ.map e, g j := by
      apply Eq.symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro j _ hj
      simp [g, extend_outside e a j hj]
    _ = _ := by simp only [Finset.prod_map, g, extend_at e e.injective]

theorem value_lift {R : Type*} [CommRing R] (f : Fin m → Fin n) (hf : Function.Injective f)
    (l : List (Term m)) (x : Fin n → R) : value x (liftTable f l) = value (x ∘ f) l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    let e : Fin m ↪ Fin n := ⟨f,hf⟩
    change (t.coefficient : R)*(∏ j, x j^extendPowers e t.powers j) + value x (liftTable f l) =
      (t.coefficient : R)*(∏ i, x (e i)^t.powers i) + value (x ∘ f) l
    rw [prod_lift e x t.powers, ih]

/-- Nonnegative block costs keep the strict budget valid after deleting any group of variables. -/
theorem restrict_budget (U : SpectralOrbit.Unitary4) (r : Fin 24) (small : Fin m ↪ Fin 13)
    (large : Fin n ↪ Fin 13) (f : Fin m ↪ Fin n) (haxes : ∀ i, ContactOrbitData.axis r (small i) = large (f i))
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (large i)) < -expectation (weight U) exceptional) :
    (∑ i, (x ∘ f) i * ordinaryCost (weight (stabilizerUnitary r U)) (small i)) <
      -expectation (weight (stabilizerUnitary r U)) exceptional := by
  rw [exceptional_stabilizer]
  simp only [ordinaryCost_stabilizer, haxes, Function.comp_apply]
  apply lt_of_le_of_lt _ hc
  let F := fun i => x i * ordinaryCost (weight U) (large i)
  change (∑ i, F (f i)) ≤ ∑ i, F i
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ =>
    mul_nonneg (hx i) (ordinaryCost_nonneg U _))

/-- Physical relabeling and a coordinate embedding preserve strict budget positivity. -/
theorem positive_lift (r : Fin 24) (small : Fin m ↪ Fin 13) (large : Fin n ↪ Fin 13)
    (f : Fin m → Fin n) (hf : Function.Injective f) (haxes : ∀ i, ContactOrbitData.axis r (small i) = large (f i))
    (l : List (Term m)) (h : PositiveOnBudget small l) : PositiveOnBudget large (liftTable f l) := by
  intro U x hx hc
  let e : Fin m ↪ Fin n := ⟨f,hf⟩
  have hh := h (stabilizerUnitary r U) (x ∘ f) (fun i => hx (f i))
    (restrict_budget U r small large e haxes x hx hc)
  rw [SectionBudget.evaluate, eval₂_polynomial, value_lift f hf]
  simpa only [SectionBudget.evaluate, eval₂_polynomial] using hh

/-- Recognize an embedded factor even if its explicit table uses a different term order. -/
theorem positive_of_equal_table (large : Fin n ↪ Fin 13) (d : ℕ) (g f : List (Term n))
    (he : SectionFactorization.check d g [f] = true) (hf : PositiveOnBudget large f) :
    PositiveOnBudget large g := by
  intro U x hx hc
  have hp := hf U x hx hc
  rw [SectionBudget.evaluate, eval₂_polynomial] at hp ⊢
  simpa only [SectionFactorization.value_product_of_check d g [f] he, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one] using hp

/-- Positive generators can be multiplied, with their finite product identity checked in the kernel. -/
theorem positive_of_two_factors (large : Fin n ↪ Fin 13) (d : ℕ) (g a b : List (Term n))
    (he : SectionFactorization.check d g [a,b] = true) (ha : PositiveOnBudget large a)
    (hb : PositiveOnBudget large b) : PositiveOnBudget large g := by
  intro U x hx hc
  have hp := mul_pos (ha U x hx hc) (hb U x hx hc)
  simpa only [SectionBudget.evaluate, eval₂_polynomial,
    SectionFactorization.value_product_of_check d g [a,b] he, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one] using hp

end OMA.MDO4.SectionEmbedding
