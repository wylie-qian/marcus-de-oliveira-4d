import MDO4.SectionSupportTable
import MDO4.FourSectionData
import MDO4.TenMaximizers

/-! The residual four-axis table and the two larger support sizes. -/
namespace OMA.MDO4.FourBudgetTable

open BudgetSymmetry (BudgetOn)
open ContactOrbitCover (mask listedMask)
open SectionSupportTable (activeSet)
open FiniteBudgetTarget (residualOfSize)
open FourSectionData (axes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem listed : ∀ j, listedMask (mask (activeSet (axes j))) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem no_five_cycle : ∀ j r,
    ¬(activeSet (axes j)).map (ContactOrbitData.axis r).toEmbedding ⊆ BudgetFiveCycles.axes := by
  decide +kernel

private theorem mask_injective : Function.Injective (fun j => mask (activeSet (axes j))) := by
  have h : StrictAnti (fun j => mask (activeSet (axes j))) :=
    Fin.strictAnti_iff_succ_lt.mpr (by decide +kernel)
  exact h.injective

/-- The forty rows cover precisely the residual four-axis representatives. -/
theorem covers : Finset.univ.image (fun j => activeSet (axes j)) = residualOfSize 4 :=
  SectionSupportTable.covers_residual axes listed no_five_cycle mask_injective
    FiniteBudgetTarget.residual_counts.2.1

/-- The target after verifying the forty four-axis rows. -/
def RemainingBudget : Prop := ∀ S ∈ residualOfSize 5 ∪ residualOfSize 6, BudgetOn S

theorem remaining_count : (residualOfSize 5 ∪ residualOfSize 6).card = 176 := by
  obtain ⟨_, _, h5, h6⟩ := FiniteBudgetTarget.residual_counts
  rw [Finset.card_union_of_disjoint (SectionSupportTable.residual_disjoint (by decide : 5 ≠ 6)), h5, h6]

theorem budgetOn_of_card_le_four (ht : ∀ j, BudgetOn (activeSet (axes j)))
    (S : Finset (Fin 13)) (hS : S.card ≤ 4) : BudgetOn S := by
  apply SectionSupportTable.budget_on_next (k := 3) TenMaximizers.budgetOn_of_card_le_three _ S hS
  intro T hT
  rw [← covers] at hT
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hT
  exact ht j

theorem remaining_iff (ht : ∀ j, BudgetOn (activeSet (axes j))) :
    ThreeAxisBudget.RemainingBudget ↔ RemainingBudget := by
  constructor
  · intro h S hS
    apply h S
    rcases Finset.mem_union.mp hS with h5 | h6
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h5)
    · exact Finset.mem_union_right _ h6
  · intro h S hS
    change S ∈ (residualOfSize 4 ∪ residualOfSize 5) ∪ residualOfSize 6 at hS
    rcases Finset.mem_union.mp hS with h45 | h6
    · rcases Finset.mem_union.mp h45 with h4 | h5
      · rw [← covers] at h4
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h4
        exact ht j
      · exact h S (Finset.mem_union_left _ h5)
    · exact h S (Finset.mem_union_right _ h6)

end OMA.MDO4.FourBudgetTable
