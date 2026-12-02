import MDO4.CompactSupportCover
import MDO4.CompactOrdinarySigns
import MDO4.SixKroneckerValue

/-! The ordinary six-axis certificates discharge the compact lower-support cover. -/

namespace OMA.MDO4.CompactSupportCoverCertified

open CompactSupportCover (selectedRows ClosedRows)
open BudgetSymmetry (BudgetOn)
open SectionSupportTable (activeSet)
open SevenContactTarget (CanonicalBudgetSupport)
open SixSectionData (axes)

set_option maxRecDepth 58000 in
set_option maxHeartbeats 32000000 in
private theorem selected_checked : selectedRows ⊆ CompactOrdinarySigns.cases ∩ SixKroneckerValue.checkedRows := by
  decide +kernel

/-- Each selected six-axis section certifies every subset of its own support. -/
theorem closed : ClosedRows :=
  CompactSupportCover.closed_rows_of_certificates
    (fun j hj => SixKroneckerValue.square_of_mem j (Finset.mem_inter.mp (selected_checked hj)).2)
    (fun j hj => CompactOrdinarySigns.evaluate_pos j (Finset.mem_inter.mp (selected_checked hj)).1)

theorem lower_budget (S : Finset (Fin 13)) (hs : S.card ≤ 5) : BudgetOn S :=
  CompactSupportCover.lower_budget_of_selected closed S hs

/-- Once the full six-axis rows are available, they imply the canonical support bound. -/
theorem canonical_of_rows
    (six : ∀ j : Fin 103, BudgetOn (activeSet (axes j))) : CanonicalBudgetSupport := by
  apply CompactSupportCover.canonical_of_six closed
  intro S hS
  rw [← SixBudgetTable.covers] at hS
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hS
  exact six j

theorem remaining_H2_of_rows
    (six : ∀ j : Fin 103, BudgetOn (activeSet (axes j))) :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 :=
  SevenContactTarget.remaining_H2_of_canonical_budget_support CurveContactGrowth.grow_below_seven
    (canonical_of_rows six)

theorem four_of_rows
    (six : ∀ j : Fin 103, BudgetOn (activeSet (axes j))) :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1 :=
  OMA.MDO4.four_of_remaining_H2 (remaining_H2_of_rows six)

end OMA.MDO4.CompactSupportCoverCertified
