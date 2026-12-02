import MDO4.ContactCountBudget
import MDO4.BudgetFiveCycles
import MDO4.BudgetPrincipalMixed
import MDO4.BudgetPrincipalPair
import MDO4.BudgetPrincipalCross

/-! The two-axis support theorem and the remaining canonical budget representatives. -/
namespace OMA.MDO4.FiniteBudgetTarget

open scoped BigOperators
open BudgetSymmetry (BudgetOn budgetOn_map_iff)
open ContactOrbitCover (representativesUpTo representative_cover_upTo)
open ContactOrbitData (axis)
open SevenContactTarget (CanonicalBudgetSupport)
open BlockGapRelabel (Mat contactsAt)
open SpectralOrbit (Perm Unitary4)

private def inSmallTable (S : Finset (Fin 13)) : Prop :=
  S ⊆ {0,1} ∨ S ⊆ {0,3} ∨ S ⊆ {0,7} ∨ S ⊆ {0,9} ∨
    ∃ r : Fin 24, S.map (axis r).toEmbedding ⊆ BudgetFiveCycles.axes

private instance (S : Finset (Fin 13)) : Decidable (inSmallTable S) := by
  unfold inSmallTable
  infer_instance

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 48000 in
private theorem small_table_complete : (representativesUpTo 2).filter (fun S => ¬inSmallTable S) = ∅ := by
  decide +kernel

private theorem check_small_representative {S : Finset (Fin 13)} (hS : S ∈ representativesUpTo 2) :
    BudgetOn S := by
  have htab : inSmallTable S := by
    by_contra hno
    have hmem : S ∈ (representativesUpTo 2).filter (fun s => ¬inSmallTable s) :=
      Finset.mem_filter.mpr ⟨hS,hno⟩
    rw [small_table_complete] at hmem
    exact Finset.notMem_empty S hmem
  rcases htab with h | h | h | h | ⟨r,h⟩
  · exact BudgetPrincipalPair.budgetOn_of_subset h
  · exact BudgetPrincipalMixed.budgetOn_principal_singleton h
  · exact BudgetPrincipalMixed.budgetOn_principal_crossed h
  · exact BudgetPrincipalCross.budgetOn_of_subset h
  · exact BudgetFiveCycles.budgetOn_of_mapped_subset S r h

/-- Every actual canonical budget with at most two ordinary blocks holds. -/
theorem budgetOn_of_card_le_two (S : Finset (Fin 13)) (hs : S.card ≤ 2) : BudgetOn S := by
  obtain ⟨r,hr⟩ := representative_cover_upTo 2 S hs
  exact (budgetOn_map_iff r S).mp (check_small_representative hr)

/-- For every four-dimensional unitary and rank-two score matrix, eleven maximizing
matchings suffice for the full signed support bound. -/
theorem support_of_eleven_maximizers (U : Unitary4) (A : Mat) (hr : A.rank ≤ 2) (M : ℝ)
    (htop : ∀ s : Perm, (∏ i, A i (s i)).re ≤ M) (hc : 11 ≤ (contactsAt A M).card) :
    ∑ s : Perm, weight U s * (∏ i, A i (s i)).re ≤ M :=
  ContactCountBudget.support_of_budget_cases 2 budgetOn_of_card_le_two U A hr M htop (by omega)

/-- Budget assertions left after the two-axis and five-crossed-block theorems. -/
def RemainingBudget : Prop := ∀ S ∈ representativesUpTo 6, 2 < S.card →
  (∀ r : Fin 24, ¬ S.map (axis r).toEmbedding ⊆ BudgetFiveCycles.axes) → BudgetOn S

/-- Residual representatives at a fixed size of at least three. -/
def residualOfSize (k : ℕ) : Finset (Finset (Fin 13)) :=
  (ContactOrbitCover.representativesOfSize k).filter fun S =>
    ∀ r : Fin 24, ¬ S.map (axis r).toEmbedding ⊆ BudgetFiveCycles.axes

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 64000 in
/-- The support sizes three through six have 232 residual representatives in total. -/
theorem residual_counts : (residualOfSize 3).card = 16 ∧ (residualOfSize 4).card = 40 ∧
    (residualOfSize 5).card = 73 ∧ (residualOfSize 6).card = 103 := by
  simp only [residualOfSize, ContactOrbitCover.representativesOfSize, ContactOrbitCover.representatives,
    Finset.filter_map, Finset.card_map]
  decide +kernel

theorem canonical_iff_remaining : CanonicalBudgetSupport ↔ RemainingBudget := by
  rw [ContactCountBudget.canonical_iff_representatives]
  constructor
  · exact fun h S hS _ _ => h S hS
  · intro h S hS
    by_cases hsmall : S.card ≤ 2
    · exact budgetOn_of_card_le_two S hsmall
    by_cases hcovered : ∃ r : Fin 24, S.map (axis r).toEmbedding ⊆ BudgetFiveCycles.axes
    · obtain ⟨r,hr⟩ := hcovered
      exact BudgetFiveCycles.budgetOn_of_mapped_subset S r hr
    · exact h S hS (lt_of_not_ge hsmall) (fun r hr => hcovered ⟨r,hr⟩)

/-- The original H2 is equivalent to the remaining finite list of budget assertions. -/
theorem remaining_H2_iff_remaining : R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 ↔
    RemainingBudget := SevenContactTarget.remaining_H2_iff_canonical_budget_support.trans canonical_iff_remaining

/-- The four-dimensional parent is equivalent to the same list. -/
theorem four_iff_remaining : R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1 ↔
    RemainingBudget := SevenContactTarget.four_iff_canonical_budget_support.trans canonical_iff_remaining

end OMA.MDO4.FiniteBudgetTarget
