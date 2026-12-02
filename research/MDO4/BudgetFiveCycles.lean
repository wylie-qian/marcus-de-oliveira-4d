import MDO4.BudgetSymmetry
import MDO4.SpectralFiveCycles

/-! Positive supports on which the matching quadrics directly rule out a rank-two gap. -/
namespace OMA.MDO4.BudgetFiveCycles

open scoped BigOperators
open BlockGapCoordinates (ordinary)
open SpectralFiveCycles (gap24)
open SevenContactTarget (positiveSupport)
open BudgetSymmetry (BudgetOn budgetOn_map_iff)

/-- Five crossed blocks and their two compatible singleton blocks. -/
def axes : Finset (Fin 13) := {4, 6, 7, 8, 9, 10, 11}

private theorem sum_on_axes (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : positiveSupport x ⊆ axes) (p : Fin 24) :
    (∑ i, x i * ordinary i p) = ∑ i ∈ axes, x i * ordinary i p := by
  classical
  apply Eq.symm
  apply Finset.sum_subset (Finset.subset_univ axes)
  intro i _ hi
  have hn : ¬ 0 < x i := fun hp => hi (hs (by simpa [positiveSupport] using hp))
  rw [le_antisymm (le_of_not_gt hn) (hx i), zero_mul]

/-- Every subset of the seven listed directions passes the actual unitary budget test. -/
theorem budgetOn_of_subset {S : Finset (Fin 13)} (hs : S ⊆ axes) : BudgetOn S := by
  intro U A M μ x hA hμ hx hgap hS _
  apply False.elim
  apply SpectralFiveCycles.no_rank_two_of_scaled_gap
    (x 7) (x 8) (x 9) (x 10) (x 11) (x 4) (x 6) M μ
    (hx _) (hx _) (hx _) (hx _) (hx _) (hx _) (hx _) hμ A hA
  intro p
  change BlockGapRelabel.rankTwoGap A M p = _
  rw [hgap, sum_on_axes x hx (hS ▸ hs) p]
  simp [axes, gap24, add_comm, add_left_comm, add_assoc]

/-- The same exclusion holds for any physical stabilizer translate of any such subset. -/
theorem budgetOn_of_mapped_subset (S : Finset (Fin 13)) (r : Fin 24)
    (hs : S.map (ContactOrbitData.axis r).toEmbedding ⊆ axes) : BudgetOn S :=
  (budgetOn_map_iff r S).mp (budgetOn_of_subset hs)

end OMA.MDO4.BudgetFiveCycles
