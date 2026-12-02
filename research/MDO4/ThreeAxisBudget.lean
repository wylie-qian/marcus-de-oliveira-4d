import MDO4.FiniteBudgetTarget
import MDO4.SectionBudget
import MDO4.ThreeAxisPositivity
import MDO4.TripleSectionData

/-! The remaining three-axis budgets, conditional on their exact integer section squares. -/

namespace OMA.MDO4.ThreeAxisBudget

open scoped BigOperators Matrix
open BlockGapCoordinates (expectation exceptional ordinaryCost)
open BlockGapRelabel (Mat contactsAt)
open BudgetSymmetry (BudgetOn budgetOn_map_iff)
open ContactOrbitCover (representatives representativesOfSize representativesUpTo representative_cover_upTo)
open ContactOrbitData (axis)
open FiniteBudgetTarget (residualOfSize)
open SectionBudget (evaluate budgetOn_of_section_square)
open SectionPolynomial (Term value polynomial eval₂_polynomial)
open SevenContactTarget (CanonicalBudgetSupport)
open SpectralCoefficientBound (sectionGap)
open SpectralEliminant (eliminant)
open SpectralOrbit (Perm Unitary4)
open TripleSectionData (axes terms)

private def mixedIndex : Fin 7 → Fin 16 := ![0,1,2,3,15,8,13]

private theorem mixed_axes (t : Fin 7) (i : Fin 3) :
    axes (mixedIndex t) i = ThreeAxisPositivity.mixedAxes t i := by
  have h : ∀ t i, axes (mixedIndex t) i = ThreeAxisPositivity.mixedAxes t i := by decide +kernel
  exact h t i

private theorem vector_three_two {α : Type*} (a b c : α) : (![a,b,c] : Fin 3 → α) 2 = c := rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
private theorem mixed_value (t : Fin 7) (u : Fin 3 → ℝ) :
    4 * value u (terms (mixedIndex t)) = ThreeAxisPositivity.mixedPolynomial t (u 0) (u 1) (u 2) := by
  let x := u 0
  let y := u 1
  let z := u 2
  fin_cases t
  · change 4 * value u (terms ⟨0, by decide⟩) = 4*(1+x)*(1+y)*(1+z)*(2*x*y*z-x*y-x*z-y*z+1)
    norm_num [terms, value, Fin.prod_univ_three, Matrix.cons_val_zero', vector_three_two, x, y, z]
    ring
  · change 4 * value u (terms ⟨1, by decide⟩) = 4*(1+x)*(1+y)*(1+z)^2*(1+z-x*y)
    norm_num [terms, value, Fin.prod_univ_three, Matrix.cons_val_succ', Matrix.cons_val_zero',
      vector_three_two, x, y, z]
    ring
  · change 4 * value u (terms ⟨2, by decide⟩) = 4*(1+x)*(1+y)*(1+z)^2*(1-x*y)
    norm_num [terms, value, Fin.prod_univ_three, Matrix.cons_val_succ', Matrix.cons_val_zero',
      vector_three_two, x, y, z]
    ring
  · change 4 * value u (terms ⟨3, by decide⟩) = 4*(1+y)*(1+z)*(x*(x+1)*z-(x+z+1)*(x*y-1))
    norm_num [terms, value, Fin.prod_univ_three, Matrix.cons_val_succ', Matrix.cons_val_zero',
      vector_three_two, x, y, z]
    ring
  · change 4 * value u (terms ⟨15, by decide⟩) =
      4*(1+x)*(1+y)*(x*y+x+y+z+1)*(x*y+x+y+z+1-x*y*z)
    norm_num [terms, value, Fin.prod_univ_three, Matrix.cons_val_succ', Matrix.cons_val_zero',
      vector_three_two, x, y, z]
    ring
  · change 4 * value u (terms ⟨8, by decide⟩) = 4*(1+y)*(1+y+z)*(x*x*z-x*y*z+x*y+x*z+x+y+z+1)
    norm_num [terms, value, Fin.prod_univ_three, Matrix.cons_val_succ', Matrix.cons_val_zero',
      vector_three_two, x, y, z]
    ring
  · change 4 * value u (terms ⟨13, by decide⟩) = 4*(1+y)*(1+z)*((x*x+x+1)*(y+z)+x+1-(2*x*x-x-1)*y*z)
    norm_num [terms, value, Fin.prod_univ_three, Matrix.cons_val_succ', Matrix.cons_val_zero',
      vector_three_two, x, y, z]
    ring

private def has_positive_constant_and_nonneg_tail : List (Term 3) → Bool
  | [] => false
  | t :: l => decide (0 < t.coefficient) &&
      (decide (∀ i : Fin 3, t.powers i = 0) && l.all (fun u => decide (0 ≤ u.coefficient)))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private theorem table_signs : ∀ j : Fin 16, (∃ t, mixedIndex t = j) ∨
    has_positive_constant_and_nonneg_tail (terms j) = true := by decide +kernel

private theorem positive_of_table_check (u : Fin 3 → ℝ) (hu : ∀ i, 0 ≤ u i) (l : List (Term 3))
    (h : has_positive_constant_and_nonneg_tail l = true) : 0 < value u l := by
  cases l with
  | nil => simp [has_positive_constant_and_nonneg_tail] at h
  | cons t l =>
    have he : 0 < t.coefficient ∧ (∀ i : Fin 3, t.powers i = 0) ∧ ∀ v ∈ l, 0 ≤ v.coefficient := by
      simpa [has_positive_constant_and_nonneg_tail, List.all_eq_true] using h
    exact SectionPolynomial.value_pos_of_constant u hu t l he.1 he.2.1 he.2.2

/-- Every proposed three-axis table is positive on the strict budget of a genuine unitary. -/
theorem evaluate_pos (U : Unitary4) (j : Fin 16) (u : Fin 3 → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hcost : (∑ i, u i*ordinaryCost (weight U) (axes j i)) < -expectation (weight U) exceptional) :
    0 < evaluate u (polynomial (terms j)) := by
  rw [evaluate, eval₂_polynomial]
  rcases table_signs j with h | h
  · obtain ⟨t, rfl⟩ := h
    have hbudget : u 0*ordinaryCost (weight U) (ThreeAxisPositivity.mixedAxes t 0) +
        u 1*ordinaryCost (weight U) (ThreeAxisPositivity.mixedAxes t 1) +
        u 2*ordinaryCost (weight U) (ThreeAxisPositivity.mixedAxes t 2) <
          -expectation (weight U) exceptional := by
      simpa only [Fin.sum_univ_three, mixed_axes] using hcost
    have hp := ThreeAxisPositivity.mixedPolynomial_pos U t (u 0) (u 1) (u 2) (hu 0) (hu 1) (hu 2) hbudget
    rw [← mixed_value t u] at hp
    linarith only [hp]
  · exact positive_of_table_check u hu _ h

/-- The sixteen exact integral identities for the residual sections. -/
def SectionSquares : Prop := ∀ j : Fin 16,
  eliminant (sectionGap (axes j)) = -(432 : MvPolynomial (Fin 3) ℤ) * (polynomial (terms j))^2

/-- An identified table square gives the actual budget for its support. -/
theorem budgetOn_table (hSquares : SectionSquares) (j : Fin 16) :
    BudgetOn (Finset.univ.map (axes j)) :=
  budgetOn_of_section_square (axes j) (Finset.Subset.refl _) (polynomial (terms j)) (hSquares j)
    (fun U u hu hc => evaluate_pos U j u hu hc)

private def tableSupport (j : Fin 16) : Finset (Fin 13) := Finset.univ.map (axes j)

private def tableSupports : Finset (Finset (Fin 13)) := Finset.univ.image tableSupport

private theorem tableMask_lt : ∀ j, ContactOrbitCover.mask (tableSupport j) < 8192 := by
  decide +kernel

private def tableMask (j : Fin 16) : Fin 8192 :=
  ⟨ContactOrbitCover.mask (tableSupport j), tableMask_lt j⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem table_representative (j : Fin 16) : tableSupport j ∈ representatives := by
  unfold representatives
  refine Finset.mem_map.mpr ⟨tableMask j, List.mem_toFinset.mpr ?_, ?_⟩
  · revert j
    decide +kernel
  · revert j
    decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem table_not_five_cycles : ∀ j r, ¬
    (tableSupport j).map (axis r).toEmbedding ⊆ BudgetFiveCycles.axes := by decide +kernel

private theorem table_card : tableSupports.card = 16 := by decide +kernel

private theorem table_covers_residual : residualOfSize 3 = tableSupports := by
  have hsubset : tableSupports ⊆ residualOfSize 3 := by
    intro S hS
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS
    have hcard : (tableSupport j).card = 3 := by simp [tableSupport]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨table_representative j, hcard⟩, table_not_five_cycles j⟩
  exact (Finset.eq_of_subset_of_card_le hsubset (by rw [FiniteBudgetTarget.residual_counts.1, table_card])).symm

private theorem residual_card {k : ℕ} {S : Finset (Fin 13)} (h : S ∈ residualOfSize k) : S.card = k :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2

private theorem budgetOn_representative (hSquares : SectionSquares) {S : Finset (Fin 13)}
    (hS : S ∈ representativesUpTo 3) : BudgetOn S := by
  by_cases hsmall : S.card ≤ 2
  · exact FiniteBudgetTarget.budgetOn_of_card_le_two S hsmall
  by_cases hcovered : ∃ r : Fin 24, S.map (axis r).toEmbedding ⊆ BudgetFiveCycles.axes
  · obtain ⟨r, hr⟩ := hcovered
    exact BudgetFiveCycles.budgetOn_of_mapped_subset S r hr
  have hmem := Finset.mem_filter.mp hS
  have hcard : S.card = 3 := by omega
  have hr : S ∈ residualOfSize 3 := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨hmem.1, hcard⟩, fun r hr => hcovered ⟨r, hr⟩⟩
  rw [table_covers_residual] at hr
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hr
  exact hj ▸ (show BudgetOn (tableSupport j) from budgetOn_table hSquares j)

/-- The sixteen section squares give the actual budget on every support of size at most three. -/
theorem budgetOn_of_card_le_three (hSquares : SectionSquares) (S : Finset (Fin 13))
    (hS : S.card ≤ 3) : BudgetOn S := by
  obtain ⟨r, hr⟩ := representative_cover_upTo 3 S hS
  exact (budgetOn_map_iff r S).mp (budgetOn_representative hSquares hr)

/-- The bounded list of section identities gives signed support at ten or more maximizers. -/
theorem support_of_ten_maximizers (hSquares : SectionSquares) (U : Unitary4) (A : Mat)
    (hr : A.rank ≤ 2) (M : ℝ) (htop : ∀ s : Perm, (∏ i, A i (s i)).re ≤ M)
    (hc : 10 ≤ (contactsAt A M).card) : ∑ s : Perm, weight U s * (∏ i, A i (s i)).re ≤ M :=
  ContactCountBudget.support_of_budget_cases 3 (budgetOn_of_card_le_three hSquares) U A hr M htop (by omega)

/-- The canonical supports left after testing sections on at most three axes. -/
def remainingRepresentatives : Finset (Finset (Fin 13)) :=
  (residualOfSize 4 ∪ residualOfSize 5) ∪ residualOfSize 6

private theorem residual_disjoint {i j : ℕ} (h : i ≠ j) : Disjoint (residualOfSize i) (residualOfSize j) := by
  exact Finset.disjoint_left.mpr (fun S hi hj => h ((residual_card hi).symm.trans (residual_card hj)))

/-- Exactly 216 canonical supports remain at four, five, and six axes. -/
theorem card_remainingRepresentatives : remainingRepresentatives.card = 216 := by
  have h : Disjoint (residualOfSize 4 ∪ residualOfSize 5) (residualOfSize 6) :=
    Finset.disjoint_union_left.mpr ⟨residual_disjoint (by decide), residual_disjoint (by decide)⟩
  obtain ⟨_, h4, h5, h6⟩ := FiniteBudgetTarget.residual_counts
  rw [remainingRepresentatives, Finset.card_union_of_disjoint h,
    Finset.card_union_of_disjoint (residual_disjoint (by decide)), h4, h5, h6]

/-- The target on the 216 remaining canonical budget representatives. -/
def RemainingBudget : Prop := ∀ S ∈ remainingRepresentatives, BudgetOn S

private theorem remaining_iff (S : Finset (Fin 13)) : S ∈ remainingRepresentatives ↔
    S ∈ representativesUpTo 6 ∧ 3 < S.card ∧
      ∀ r : Fin 24, ¬ S.map (axis r).toEmbedding ⊆ BudgetFiveCycles.axes := by
  constructor
  · intro h
    have lift {k : ℕ} (hk : 3 < k) (hupper : k ≤ 6) (hS : S ∈ residualOfSize k) :
        S ∈ representativesUpTo 6 ∧ 3 < S.card ∧
          ∀ r : Fin 24, ¬ S.map (axis r).toEmbedding ⊆ BudgetFiveCycles.axes := by
      have hcard : S.card = k := residual_card hS
      have hm := Finset.mem_filter.mp hS
      exact ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm.1).1, hcard.symm ▸ hupper⟩,
        hcard.symm ▸ hk, hm.2⟩
    simp only [remainingRepresentatives, Finset.mem_union] at h
    rcases h with (h | h) | h
    · exact lift (by decide) (by decide) h
    · exact lift (by decide) (by decide) h
    · exact lift (by decide) (by decide) h
  · rintro ⟨hS, hlarge, hno⟩
    have hmem := Finset.mem_filter.mp hS
    have hsize : S.card = 4 ∨ S.card = 5 ∨ S.card = 6 := by omega
    have lift {k : ℕ} (hcard : S.card = k) : S ∈ residualOfSize k :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem.1, hcard⟩, hno⟩
    simp only [remainingRepresentatives, Finset.mem_union]
    rcases hsize with h | h | h
    · exact Or.inl (Or.inl (lift h))
    · exact Or.inl (Or.inr (lift h))
    · exact Or.inr (lift h)

/-- With the sixteen section squares, the canonical budget is equivalent to the 216 tests. -/
theorem canonical_iff_remaining (hSquares : SectionSquares) : CanonicalBudgetSupport ↔ RemainingBudget := by
  refine FiniteBudgetTarget.canonical_iff_remaining.trans ?_
  constructor
  · intro h S hS
    obtain ⟨hmem, hlarge, hno⟩ := (remaining_iff S).mp hS
    exact h S hmem (by omega) hno
  · intro h S hS _ hno
    by_cases hsmall : S.card ≤ 3
    · exact budgetOn_of_card_le_three hSquares S hsmall
    · exact h S ((remaining_iff S).mpr ⟨hS, lt_of_not_ge hsmall, hno⟩)

/-- The original H2 is equivalent to the 216 tests after checking the sixteen section squares. -/
theorem remaining_H2_iff_remaining (hSquares : SectionSquares) :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 ↔ RemainingBudget :=
  SevenContactTarget.remaining_H2_iff_canonical_budget_support.trans (canonical_iff_remaining hSquares)

/-- The four-dimensional parent has the same conditional reduction. -/
theorem four_iff_remaining (hSquares : SectionSquares) :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1 ↔ RemainingBudget :=
  SevenContactTarget.four_iff_canonical_budget_support.trans (canonical_iff_remaining hSquares)

end OMA.MDO4.ThreeAxisBudget
