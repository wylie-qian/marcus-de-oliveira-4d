import MDO4.SectionSupportTable
import MDO4.SectionFactorBudget
import MDO4.SixSectionData

/-! A finite cover of the low supports by six-axis sections whose positivity includes their boundary. -/

namespace OMA.MDO4.CompactSupportCover

open ContactOrbitCover (listedMask mask representativesOfSize representative_cover)
open ContactOrbitData (axis)
open BudgetSymmetry (BudgetOn budgetOn_map_iff)
open SectionSupportTable (activeSet)
open SevenContactTarget (CanonicalBudgetSupport)
open SixSectionData (axes terms)
open Matrix

/-- Six-axis sections whose closed-orthant signs suffice for all supports of size at most five. -/
def selectedRows : Finset (Fin 103) := {3,4,7,11,20,22,26,43,45,49,57,61,62,71,80,81,90,98}

private structure Witness where
  face : Finset (Fin 13)
  symmetry : Fin 24
  sectionRow : Option (Fin 103)

private def witnesses : Fin 81 → Witness :=
  ![⟨{0,1,2,3,4}, 0, some 3⟩,
    ⟨{0,1,2,3,7}, 0, some 4⟩,
    ⟨{0,1,2,3,8}, 3, some 3⟩,
    ⟨{0,1,2,7,8}, 0, some 4⟩,
    ⟨{0,1,2,7,9}, 14, some 7⟩,
    ⟨{0,1,3,4,5}, 0, some 11⟩,
    ⟨{0,1,3,4,7}, 0, some 20⟩,
    ⟨{0,1,3,4,9}, 0, some 22⟩,
    ⟨{0,1,3,4,10}, 0, some 3⟩,
    ⟨{0,1,3,4,11}, 7, some 20⟩,
    ⟨{0,1,3,6,7}, 0, some 26⟩,
    ⟨{0,1,3,6,8}, 3, some 3⟩,
    ⟨{0,1,3,6,9}, 0, some 26⟩,
    ⟨{0,1,3,7,8}, 0, some 4⟩,
    ⟨{0,1,3,7,9}, 0, some 26⟩,
    ⟨{0,1,3,7,10}, 2, some 20⟩,
    ⟨{0,1,3,8,9}, 10, some 20⟩,
    ⟨{0,1,3,8,10}, 0, some 7⟩,
    ⟨{0,1,3,9,10}, 4, some 4⟩,
    ⟨{0,1,3,9,11}, 0, some 22⟩,
    ⟨{0,1,3,9,12}, 7, some 22⟩,
    ⟨{0,1,3,10,12}, 1, some 7⟩,
    ⟨{0,1,7,8,9}, 0, some 43⟩,
    ⟨{0,1,7,9,10}, 0, some 43⟩,
    ⟨{0,1,7,9,11}, 0, some 45⟩,
    ⟨{0,1,7,9,12}, 2, some 45⟩,
    ⟨{0,1,9,10,11}, 0, some 45⟩,
    ⟨{0,3,4,5,6}, 0, some 11⟩,
    ⟨{0,3,4,5,7}, 0, some 49⟩,
    ⟨{0,3,4,5,8}, 0, some 49⟩,
    ⟨{0,3,4,5,9}, 0, some 57⟩,
    ⟨{0,3,4,5,10}, 0, some 57⟩,
    ⟨{0,3,4,7,8}, 0, some 49⟩,
    ⟨{0,3,4,7,9}, 1, some 22⟩,
    ⟨{0,3,4,7,10}, 0, some 61⟩,
    ⟨{0,3,4,7,11}, 0, some 62⟩,
    ⟨{0,3,4,7,12}, 0, some 20⟩,
    ⟨{0,3,4,9,10}, 0, some 57⟩,
    ⟨{0,3,5,7,8}, 0, some 49⟩,
    ⟨{0,3,5,7,9}, 0, some 71⟩,
    ⟨{0,3,5,7,10}, 2, some 20⟩,
    ⟨{0,3,5,7,11}, 3, some 26⟩,
    ⟨{0,3,5,7,12}, 0, some 71⟩,
    ⟨{0,3,5,9,10}, 0, some 57⟩,
    ⟨{0,3,5,9,11}, 2, some 22⟩,
    ⟨{0,3,5,9,12}, 0, some 71⟩,
    ⟨{0,3,5,11,12}, 6, some 49⟩,
    ⟨{0,3,7,8,9}, 0, some 80⟩,
    ⟨{0,3,7,8,10}, 0, some 81⟩,
    ⟨{0,3,7,8,11}, 0, some 81⟩,
    ⟨{0,3,7,8,12}, 0, some 80⟩,
    ⟨{0,3,7,9,10}, 0, some 61⟩,
    ⟨{0,3,7,9,11}, 0, some 62⟩,
    ⟨{0,3,7,9,12}, 0, some 71⟩,
    ⟨{0,3,7,10,11}, 0, some 81⟩,
    ⟨{0,3,7,10,12}, 1, some 81⟩,
    ⟨{0,3,8,9,10}, 7, some 61⟩,
    ⟨{0,3,8,9,12}, 6, some 62⟩,
    ⟨{0,3,8,10,12}, 16, some 71⟩,
    ⟨{0,7,8,9,10}, 0, some 43⟩,
    ⟨{0,7,8,9,11}, 3, some 45⟩,
    ⟨{0,7,8,11,12}, 2, some 43⟩,
    ⟨{0,7,9,10,11}, 0, some 45⟩,
    ⟨{3,4,5,6,7}, 0, some 90⟩,
    ⟨{3,4,5,7,8}, 0, some 49⟩,
    ⟨{3,4,5,7,9}, 0, some 90⟩,
    ⟨{3,4,5,7,10}, 9, some 90⟩,
    ⟨{3,4,5,8,9}, 7, some 90⟩,
    ⟨{3,4,7,8,9}, 0, some 98⟩,
    ⟨{3,4,7,8,10}, 10, none⟩,
    ⟨{3,4,7,8,11}, 10, none⟩,
    ⟨{3,4,7,9,10}, 0, some 61⟩,
    ⟨{3,4,7,9,11}, 0, some 62⟩,
    ⟨{3,4,7,9,12}, 1, some 98⟩,
    ⟨{3,4,7,10,11}, 10, none⟩,
    ⟨{3,4,7,10,12}, 10, none⟩,
    ⟨{3,7,8,9,10}, 7, none⟩,
    ⟨{3,7,8,9,11}, 0, some 98⟩,
    ⟨{3,7,8,9,12}, 7, none⟩,
    ⟨{3,7,8,10,12}, 7, none⟩,
    ⟨{7,8,9,10,11}, 0, none⟩]

private def target (w : Witness) : Finset (Fin 13) :=
  w.sectionRow.elim BudgetFiveCycles.axes (fun j => activeSet (axes j))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 36000000 in
theorem selected_count : selectedRows.card = 18 := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 36000000 in
private theorem witnesses_checked : ∀ i : Fin 81,
    let w := witnesses i
    w.face.card = 5 ∧ listedMask (mask w.face) = true ∧
      w.face.map (axis w.symmetry).toEmbedding ⊆ target w ∧
      w.sectionRow.all (fun j => decide (j ∈ selectedRows)) = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 36000000 in
private theorem distinct_count : (Finset.univ.image (fun i => (witnesses i).face)).card = 81 := by
  decide +kernel

private theorem complete : Finset.univ.image (fun i => (witnesses i).face) = representativesOfSize 5 := by
  apply Finset.eq_of_subset_of_card_le
  · intro S hS
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hS
    have h := witnesses_checked i
    exact Finset.mem_filter.mpr ⟨ContactOrbitCover.mem_representatives_of_listedMask h.2.1,h.1⟩
  · rw [ContactOrbitCover.representative_counts.2.1,distinct_count]

/-- The precise lower-support interface. Each selected section covers its own subsets,
including coefficient points on the boundary of the nonnegative orthant. -/
def ClosedRows : Prop :=
  ∀ j ∈ selectedRows, ∀ S : Finset (Fin 13), S ⊆ activeSet (axes j) → BudgetOn S

theorem closed_rows_of_certificates
    (square : ∀ j ∈ selectedRows, SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap (axes j)) =
      -(432 : MvPolynomial (Fin 6) ℤ) * (SectionPolynomial.polynomial (terms j))^2)
    (sign : ∀ j ∈ selectedRows, SectionFactorBudget.PositiveOnBudget (axes j) (terms j)) : ClosedRows := by
  intro j hj S hs
  exact SectionBudget.budgetOn_of_section_square (axes j) hs _ (square j hj) (sign j hj)

private theorem extend_to_five (S : Finset (Fin 13)) (hs : S.card ≤ 5) :
    ∃ T : Finset (Fin 13), S ⊆ T ∧ T.card = 5 := by
  obtain ⟨T,hst,_,hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hs
    (by decide : 5 ≤ (Finset.univ : Finset (Fin 13)).card)
  exact ⟨T,hst,hT⟩

/-- All lower supports follow from closed six-axis sections and the five-cycle exclusion. -/
theorem lower_budget_of_selected (closed : ClosedRows) (S : Finset (Fin 13)) (hs : S.card ≤ 5) :
    BudgetOn S := by
  obtain ⟨T,hst,hT⟩ := extend_to_five S hs
  obtain ⟨r,hr⟩ := representative_cover T
  have hrep : T.map (axis r).toEmbedding ∈ representativesOfSize 5 :=
    Finset.mem_filter.mpr ⟨hr,by rwa [Finset.card_map]⟩
  rw [← complete] at hrep
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hrep
  let w := witnesses i
  apply (budgetOn_map_iff r S).mp
  apply (budgetOn_map_iff w.symmetry (S.map (axis r).toEmbedding)).mp
  have h := witnesses_checked i
  have hst' : S.map (axis r).toEmbedding ⊆ w.face :=
    (show w.face = T.map (axis r).toEmbedding from hi) ▸ (Finset.map_subset_map.mpr hst)
  have hsubset : ((S.map (axis r).toEmbedding).map (axis w.symmetry).toEmbedding) ⊆ target w :=
    Finset.Subset.trans (Finset.map_subset_map.mpr hst') h.2.2.1
  have selected : w.sectionRow.all (fun j => decide (j ∈ selectedRows)) = true := h.2.2.2
  cases he : w.sectionRow with
  | none =>
    rw [target,he] at hsubset
    exact BudgetFiveCycles.budgetOn_of_subset hsubset
  | some j =>
    rw [target,he] at hsubset
    rw [he] at selected
    exact closed j (of_decide_eq_true selected) _ hsubset

/-- The remaining full-support input consists of the six-axis residual rows. -/
theorem canonical_of_six (closed : ClosedRows)
    (six : ∀ S ∈ FiniteBudgetTarget.residualOfSize 6, BudgetOn S) : CanonicalBudgetSupport :=
  BudgetSymmetry.canonical_budget_support_iff_supports.mpr
    (SectionSupportTable.budget_on_next (k := 5) (lower_budget_of_selected closed) six)

theorem remaining_H2_of_six (closed : ClosedRows)
    (six : ∀ S ∈ FiniteBudgetTarget.residualOfSize 6, BudgetOn S) :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 :=
  SevenContactTarget.remaining_H2_of_canonical_budget_support CurveContactGrowth.grow_below_seven
    (canonical_of_six closed six)

theorem four_of_six (closed : ClosedRows)
    (six : ∀ S ∈ FiniteBudgetTarget.residualOfSize 6, BudgetOn S) :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1 :=
  OMA.MDO4.four_of_remaining_H2 (remaining_H2_of_six closed six)

end OMA.MDO4.CompactSupportCover
