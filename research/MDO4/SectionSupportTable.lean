import MDO4.FiniteBudgetTarget
import MDO4.SectionBudget
import MDO4.SectionPolynomial

/-! From the actual budget on an explicit table to a bound on maximizing permutations. -/
namespace OMA.MDO4.SectionSupportTable

open scoped BigOperators
open ContactOrbitCover (mask listedMask representativesUpTo)
open FiniteBudgetTarget (residualOfSize)
open BudgetSymmetry (BudgetOn budgetOn_map_iff)
open ContactOrbitData (axis)
open SectionPolynomial (Term)

/-- A positive constant followed by nonnegative coefficients. -/
def positiveCoefficients {s : ℕ} : List (Term s) → Bool
  | [] => false
  | t :: l => decide (0 < t.coefficient) &&
      (decide (∀ i : Fin s, t.powers i = 0) && l.all (fun u => decide (0 ≤ u.coefficient)))

theorem positive_of_coefficients {s : ℕ} (l : List (Term s)) (h : positiveCoefficients l = true)
    (u : Fin s → ℝ) (hu : ∀ i, 0 ≤ u i) : 0 < SectionBudget.evaluate u (SectionPolynomial.polynomial l) := by
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  cases l with
  | nil => simp [positiveCoefficients] at h
  | cons t l =>
    have hh : 0 < t.coefficient ∧ (∀ i, t.powers i = 0) ∧ ∀ w ∈ l, 0 ≤ w.coefficient := by
      simpa [positiveCoefficients, List.all_eq_true] using h
    exact SectionPolynomial.value_pos_of_constant u hu t l hh.1 hh.2.1 hh.2.2

/-- The active set enumerated by a row in a coefficient table. -/
def activeSet {s : ℕ} (axes : Fin s ↪ Fin 13) : Finset (Fin 13) := Finset.univ.map axes

/-- Distinct canonical rows of the right cardinality exhaust the residual supports of that size. -/
theorem covers_residual {s n : ℕ} (axes : Fin n → Fin s ↪ Fin 13)
    (hl : ∀ j, listedMask (mask (activeSet (axes j))) = true)
    (hn : ∀ j r, ¬(activeSet (axes j)).map (axis r).toEmbedding ⊆ BudgetFiveCycles.axes)
    (hi : Function.Injective (fun j => mask (activeSet (axes j))))
    (hc : (residualOfSize s).card = n) :
    Finset.univ.image (fun j => activeSet (axes j)) = residualOfSize s := by
  apply Finset.eq_of_subset_of_card_le
  · intro S hS
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨ContactOrbitCover.mem_representatives_of_listedMask (hl j), by simp [activeSet]⟩, hn j⟩
  · have hfun : Function.Injective (fun j => activeSet (axes j)) := fun _ _ h => hi (congrArg mask h)
    rw [hc, Finset.card_image_of_injective _ hfun, Finset.card_univ, Fintype.card_fin]

theorem residual_card {k : ℕ} {S : Finset (Fin 13)} (h : S ∈ residualOfSize k) : S.card = k :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2

theorem residual_disjoint {i j : ℕ} (h : i ≠ j) : Disjoint (residualOfSize i) (residualOfSize j) :=
  Finset.disjoint_left.mpr fun _ hi hj => h ((residual_card hi).symm.trans (residual_card hj))

/-- One verified residual layer extends the support bound by one active axis. -/
theorem budget_on_next {k : ℕ} (hprev : ∀ S : Finset (Fin 13), S.card ≤ k → BudgetOn S)
    (hnext : ∀ S ∈ residualOfSize (k+1), BudgetOn S) (S : Finset (Fin 13)) (hS : S.card ≤ k+1) :
    BudgetOn S := by
  obtain ⟨r,hr⟩ := ContactOrbitCover.representative_cover_upTo (k+1) S hS
  apply (budgetOn_map_iff r S).1
  let T := S.map (axis r).toEmbedding
  change BudgetOn T
  have ht := Finset.mem_filter.mp hr
  have hle : T.card ≤ k+1 := ht.2
  by_cases hsmall : T.card ≤ k
  · exact hprev T hsmall
  by_cases hcovered : ∃ r : Fin 24, T.map (axis r).toEmbedding ⊆ BudgetFiveCycles.axes
  · obtain ⟨r, hr⟩ := hcovered
    exact BudgetFiveCycles.budgetOn_of_mapped_subset T r hr
  exact hnext T (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht.1, by omega⟩,
    fun r h => hcovered ⟨r,h⟩⟩)

end OMA.MDO4.SectionSupportTable
