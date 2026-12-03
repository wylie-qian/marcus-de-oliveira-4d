import MDO4.MixedCycleThird
import MDO4.PairedPrincipalCrossCycles
import MDO4.SixBudgetTable

/-! Integrate the third mixed five-cycle exclusion into the remaining original targets. -/
namespace OMA.MDO4.SixMixedBudget

open SectionSupportTable (activeSet)
open BudgetSymmetry (BudgetOn)

def cases : Finset (Fin 103) := {88}

theorem budgetOn (j : Fin 103) (hj : j ∈ cases) : BudgetOn (activeSet (SixSectionData.axes j)) := by
  obtain rfl : j = 88 := Finset.mem_singleton.mp hj
  have h : activeSet (SixSectionData.axes 88) = PairedPrincipalCrossCycles.support := by decide +kernel
  exact h ▸ PairedPrincipalCrossCycles.budgetOn_of_square MixedCycleThird.section_square

theorem pending_iff (five : Finset (Fin 73)) :
    FiveBudgetTable.PendingBudget five ↔ SixBudgetTable.PendingBudget five cases :=
  SixBudgetTable.pending_iff five cases budgetOn

end OMA.MDO4.SixMixedBudget
