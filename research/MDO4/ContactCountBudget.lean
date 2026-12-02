import MDO4.BudgetSymmetry
import MDO4.ContactOrbitCover

/-! Translate bounded support budgets back into support at a prescribed number of contacts. -/
namespace OMA.MDO4.ContactCountBudget

open scoped BigOperators
open BlockGapRelabel BlockGapCoordinates
open BudgetSymmetry (BudgetOn)
open SevenContactTarget (positiveSupport CanonicalBudgetSupport)
open SpectralOrbit (Perm Unitary4)
open ContactOrbitCover (representativesUpTo representative_cover_upTo)

/-- The original H2 budget is equivalent to testing its finite list of physical representatives. -/
theorem canonical_iff_representatives : CanonicalBudgetSupport ↔
    ∀ S ∈ representativesUpTo 6, BudgetOn S := by
  constructor
  · intro h S hS
    exact BudgetSymmetry.canonical_budget_support_iff_supports.mp h S (Finset.mem_filter.mp hS).2
  · exact BudgetSymmetry.canonical_budget_support_of_representatives _ (representative_cover_upTo 6)

/-- If all supports on at most b axes pass, support holds whenever the number
of maximizing permutations plus b is at least thirteen. -/
theorem support_of_budget_cases (b : ℕ) (check : ∀ S : Finset (Fin 13), S.card ≤ b → BudgetOn S)
    (U : Unitary4) (A : Mat) (hA : A.rank ≤ 2) (M : ℝ)
    (htop : ∀ s : Perm, (∏ i, A i (s i)).re ≤ M)
    (hcount : 13 ≤ (contactsAt A M).card + b) :
    ∑ s : Perm, weight U s * (∏ i, A i (s i)).re ≤ M := by
  by_contra! hfail
  have hn (p : Fin 24) : 0 ≤ rankTwoGap A M p := sub_nonneg.mpr (htop _)
  have he : expectation (weight U) (rankTwoGap A M) < 0 := by
    rw [expectation_rankTwoGap]
    exact sub_neg.mpr hfail
  obtain ⟨row,col,hB,hg,hneg,hexc,hnc⟩ := exists_canonical_failure U A M hA hn he
  let V := relabelUnitary row col U
  let B := A.submatrix row col
  let g := rankTwoGap B M
  have hK := rankTwo_gap_mem_K B hB M
  obtain ⟨hμ,hx,hd,hlt⟩ := normalized_failure V g hK hg hexc hneg
  have hc := card_zeroPermutations_add_card_positiveAxes g hK hg hμ
  have hh : (zeroPermutations g).card = (contactsAt A M).card :=
    hnc.trans (card_zeroPermutations_rankTwoGap A M)
  have hbound : (positiveSupport (normalized g)).card ≤ b := by
    change (positiveAxes g).card ≤ b
    omega
  exact hlt.not_ge (check _ hbound V B M _ _ hB hμ hx hd rfl hexc)

end OMA.MDO4.ContactCountBudget
