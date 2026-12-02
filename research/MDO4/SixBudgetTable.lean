import MDO4.FiveBudgetTable
import MDO4.SixSectionData

/-! An explicit residual budget predicate for arbitrary verified five- and six-axis rows. -/
namespace OMA.MDO4.SixBudgetTable

open BudgetSymmetry (BudgetOn)
open ContactOrbitCover (mask listedMask)
open SectionSupportTable (activeSet)
open FiniteBudgetTarget (residualOfSize)
open SixSectionData (axes)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 14000000 in
private theorem listed : ∀ j, listedMask (mask (activeSet (axes j))) = true := by decide +kernel

set_option maxHeartbeats 18000000 in
private theorem no_five_cycle : ∀ j r,
    ¬(activeSet (axes j)).map (ContactOrbitData.axis r).toEmbedding ⊆ BudgetFiveCycles.axes := by
  decide +kernel

private theorem mask_injective : Function.Injective (fun j => mask (activeSet (axes j))) :=
  (Fin.strictAnti_iff_succ_lt.mpr (by decide +kernel) :
    StrictAnti (fun j => mask (activeSet (axes j)))).injective

/-- The explicit table represents precisely the 103 six-axis residual supports. -/
theorem covers : Finset.univ.image (fun j => activeSet (axes j)) = residualOfSize 6 :=
  SectionSupportTable.covers_residual axes listed no_five_cycle mask_injective
    FiniteBudgetTarget.residual_counts.2.2.2

def PendingBudget (doneFive : Finset (Fin 73)) (doneSix : Finset (Fin 103)) : Prop :=
  (∀ j, j ∉ doneFive → BudgetOn (activeSet (FiveSectionData.axes j))) ∧
  (∀ j, j ∉ doneSix → BudgetOn (activeSet (axes j)))

theorem pending_iff (doneFive : Finset (Fin 73)) (doneSix : Finset (Fin 103))
    (hdone : ∀ j ∈ doneSix, BudgetOn (activeSet (axes j))) :
    FiveBudgetTable.PendingBudget doneFive ↔ PendingBudget doneFive doneSix := by
  constructor
  · rintro ⟨h5,h6⟩
    refine ⟨h5,fun j _ => h6 _ ?_⟩
    rw [← covers]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  · rintro ⟨h5,h6⟩
    refine ⟨h5,?_⟩
    intro S hS
    rw [← covers] at hS
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hS
    by_cases hj : j ∈ doneSix
    · exact hdone j hj
    · exact h6 j hj

end OMA.MDO4.SixBudgetTable
