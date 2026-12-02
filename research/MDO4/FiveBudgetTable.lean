import MDO4.FiveSectionData
import MDO4.NineMaximizers

/-! The five-axis residual table and the tests left by any verified subset. -/
namespace OMA.MDO4.FiveBudgetTable

open BudgetSymmetry (BudgetOn)
open ContactOrbitCover (mask listedMask)
open SectionSupportTable (activeSet)
open FiniteBudgetTarget (residualOfSize)
open FiveSectionData (axes)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem listed : ∀ j, listedMask (mask (activeSet (axes j))) = true := by decide +kernel

set_option maxHeartbeats 12000000 in
private theorem no_five_cycle : ∀ j r,
    ¬(activeSet (axes j)).map (ContactOrbitData.axis r).toEmbedding ⊆ BudgetFiveCycles.axes := by
  decide +kernel

private theorem mask_injective : Function.Injective (fun j => mask (activeSet (axes j))) := by
  have h : StrictAnti (fun j => mask (activeSet (axes j))) := Fin.strictAnti_iff_succ_lt.mpr (by decide +kernel)
  exact h.injective

/-- The seventy-three table rows cover precisely the residual five-axis representatives. -/
theorem covers : Finset.univ.image (fun j => activeSet (axes j)) = residualOfSize 5 :=
  SectionSupportTable.covers_residual axes listed no_five_cycle mask_injective
    FiniteBudgetTarget.residual_counts.2.2.1

/-- Unchecked five-axis rows and all six-axis representatives. -/
def PendingBudget (doneSet : Finset (Fin 73)) : Prop :=
  (∀ j, j ∉ doneSet → BudgetOn (activeSet (axes j))) ∧ (∀ S ∈ residualOfSize 6, BudgetOn S)

/-- The original four-dimensional support question keeps exactly the unmatched rows. -/
theorem remaining_iff_pending (doneSet : Finset (Fin 73)) (hdone : ∀ j ∈ doneSet, BudgetOn (activeSet (axes j))) :
    FourBudgetTable.RemainingBudget ↔ PendingBudget doneSet := by
  constructor
  · intro h
    refine ⟨fun j _ => h _ (Finset.mem_union_left _ ?_), fun S hS => h S (Finset.mem_union_right _ hS)⟩
    rw [← covers]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  · rintro ⟨h5,h6⟩ S hS
    rcases Finset.mem_union.mp hS with h | h
    · rw [← covers] at h
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      by_cases hj : j ∈ doneSet
      · exact hdone j hj
      · exact h5 j hj
    · exact h6 S h

/-- A full five-axis verification extends the signed support bound to eight contacts. -/
theorem budgetOn_of_card_le_five (ht : ∀ j, BudgetOn (activeSet (axes j)))
    (S : Finset (Fin 13)) (hS : S.card ≤ 5) : BudgetOn S := by
  apply SectionSupportTable.budget_on_next (k := 4) NineMaximizers.budgetOn_of_card_le_four _ S hS
  intro T hT
  rw [← covers] at hT
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hT
  exact ht j

end OMA.MDO4.FiveBudgetTable
