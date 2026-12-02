import MDO4.FiveCompleteSigns
import MDO4.FiveSectionCertificate
import MDO4.SixMixedBudget

/-! Eight maximizing permutations suffice for the signed unitary support inequality. -/
namespace OMA.MDO4.EightMaximizers

open scoped BigOperators
open SpectralOrbit (Perm Unitary4)
open BlockGapRelabel (Mat contactsAt)
open BudgetSymmetry (BudgetOn)
open SectionSupportTable (activeSet)
open FiveSectionData (axes)

/-- Each explicit five-axis section and all of its subsets obey the true unitary budget. -/
theorem budgetOn_table (j : Fin 73) {S : Finset (Fin 13)} (hS : S ⊆ activeSet (axes j)) : BudgetOn S :=
  SectionBudget.budgetOn_of_section_square (axes j) hS _ (FiveSectionCertificate.residual_squares j)
    (FiveCompleteSigns.evaluate_pos j)

theorem budgetOn_of_card_le_five (S : Finset (Fin 13)) (hS : S.card ≤ 5) : BudgetOn S :=
  FiveBudgetTable.budgetOn_of_card_le_five (fun j => budgetOn_table j (Finset.Subset.refl _)) S hS

/-- A complex rank-at-most-two score obeys signed unitary support if eight matchings attain its maximum. -/
theorem support_of_eight_maximizers (U : Unitary4) (A : Mat) (hr : A.rank ≤ 2) (M : ℝ)
    (htop : ∀ s : Perm, (∏ i, A i (s i)).re ≤ M) (hc : 8 ≤ (contactsAt A M).card) :
    ∑ s : Perm, weight U s * (∏ i, A i (s i)).re ≤ M :=
  ContactCountBudget.support_of_budget_cases 5 budgetOn_of_card_le_five U A hr M htop (by omega)

/-- Only the six-axis table remains; the third mixed five-cycle support is already excluded. -/
def RemainingBudget : Prop :=
  ∀ j : Fin 103, j ∉ SixMixedBudget.cases → BudgetOn (activeSet (SixSectionData.axes j))

theorem remaining_count : (Finset.univ \ SixMixedBudget.cases).card = 102 := by decide +kernel

private theorem remaining_iff : FourBudgetTable.RemainingBudget ↔ RemainingBudget := by
  have h5 := FiveBudgetTable.remaining_iff_pending Finset.univ (fun j _ => budgetOn_table j (Finset.Subset.refl _))
  refine (h5.trans (SixMixedBudget.pending_iff Finset.univ)).trans ⟨fun h => h.2,fun h => ?_⟩
  exact ⟨fun j hj => False.elim (hj (Finset.mem_univ j)), h⟩

/-- The unchanged H2 declaration is equivalent to the surviving six-axis tests. -/
theorem remaining_H2_iff_remaining : R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 ↔
    RemainingBudget := NineMaximizers.remaining_H2_iff_remaining.trans remaining_iff

/-- The unchanged four-dimensional parent is equivalent to precisely the same tests. -/
theorem four_iff_remaining : R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1 ↔
    RemainingBudget := NineMaximizers.four_iff_remaining.trans remaining_iff

end OMA.MDO4.EightMaximizers
