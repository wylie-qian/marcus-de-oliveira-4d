import MDO4.PairedSectionBudget
import MDO4.PairedTriangle38
import MDO4.PairedCycles46

/-! Compare the alternative paired exclusions with the shared square equation. -/

namespace OMA.MDO4.PairedTwoPrincipalSquare

open BudgetSymmetry (BudgetOn)

theorem triangle : BudgetOn ({0,1,3,8,9,11} : Finset (Fin 13)) := by
  apply PairedSectionBudget.of_exclusion 38 (by decide +kernel)
  intro U A m x hA _ hx hc h hz
  exact PairedTriangle38.no_matching_of_zero U A m x hA (fun i => hx i (by
    rw [show ({0,1,3,8,9,11} : Finset (Fin 13)) = Finset.univ.map (SixSectionData.axes 38) by decide +kernel]
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)) hc h hz

theorem cycles : BudgetOn ({0,1,9,10,11,12} : Finset (Fin 13)) := by
  apply PairedSectionBudget.of_exclusion 46 (by decide +kernel)
  intro U A m x hA _ hx hc h hz
  exact PairedCycles46.no_matching_of_zero U A m x hA (fun i => hx i (by
    rw [show ({0,1,9,10,11,12} : Finset (Fin 13)) = Finset.univ.map (SixSectionData.axes 46) by decide +kernel]
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)) hc h hz

end OMA.MDO4.PairedTwoPrincipalSquare
