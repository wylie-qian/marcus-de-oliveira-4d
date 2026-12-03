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

private def cycleFaces : Fin 3 → Finset (Fin 13) :=
  ![{3,4,7,8,10,11}, {3,4,7,8,11,12}, {3,7,8,9,10,12}]

private def cycleSymmetry : Fin 3 → Fin 24 := ![10,10,7]

private theorem cycle_faces_checked : ∀ k, listedMask (mask (cycleFaces k)) = true ∧
    (cycleFaces k).card = 6 ∧
    (cycleFaces k).map (ContactOrbitData.axis (cycleSymmetry k)).toEmbedding ⊆ BudgetFiveCycles.axes := by
  decide +kernel

private def sixRepresentative : Fin 103 ⊕ Fin 3 → Finset (Fin 13) :=
  Sum.elim (fun j => activeSet (axes j)) cycleFaces

private theorem separate_masks : ∀ i j, mask (activeSet (axes i)) ≠ mask (cycleFaces j) := by
  decide +kernel

private theorem distinct_representatives : Function.Injective sixRepresentative := by
  have he : Function.Injective (fun k => mask (cycleFaces k)) := by decide +kernel
  intro p q h
  rcases p with i | i <;> rcases q with j | j
  · exact congrArg Sum.inl (mask_injective (congrArg mask h))
  · exact False.elim (separate_masks i j (congrArg mask h))
  · exact False.elim (separate_masks j i (congrArg mask h.symm))
  · exact congrArg Sum.inr (he (congrArg mask h))

private theorem representatives_six :
    Finset.univ.image sixRepresentative = ContactOrbitCover.representativesOfSize 6 := by
  apply Finset.eq_of_subset_of_card_le
  · intro S hS
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hS
    rcases p with j | k
    · exact Finset.mem_filter.mpr ⟨ContactOrbitCover.mem_representatives_of_listedMask (listed j),
        by simp [sixRepresentative, activeSet]⟩
    · exact Finset.mem_filter.mpr ⟨ContactOrbitCover.mem_representatives_of_listedMask
        (cycle_faces_checked k).1,(cycle_faces_checked k).2.1⟩
  · rw [Finset.card_image_of_injective _ distinct_representatives, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ContactOrbitCover.representative_counts.2.2]

/-- A residual six-axis representative is one of the 103 table entries.
The other three representatives lie in explicit five-cycle faces. -/
theorem row_of_residual (S : Finset (Fin 13)) (hs : S ∈ residualOfSize 6) :
    ∃ j, activeSet (axes j) = S := by
  obtain ⟨hrep,hn⟩ := Finset.mem_filter.mp hs
  rw [← representatives_six] at hrep
  obtain ⟨p,_,hp⟩ := Finset.mem_image.mp hrep
  rcases p with j | k
  · exact ⟨j,hp⟩
  · change cycleFaces k = S at hp
    exact False.elim (hn (cycleSymmetry k) (hp ▸ (cycle_faces_checked k).2.2))

/-- The explicit table represents precisely the 103 six-axis residual supports. -/
theorem covers : Finset.univ.image (fun j => activeSet (axes j)) = residualOfSize 6 := by
  apply Finset.Subset.antisymm
  · intro S hS
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨ContactOrbitCover.mem_representatives_of_listedMask (listed j),by simp [activeSet]⟩, no_five_cycle j⟩
  · intro S hS
    obtain ⟨j,hj⟩ := row_of_residual S hS
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩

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
