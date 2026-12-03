import MDO4.PairedSectionBudget
import MDO4.PairedPrincipalCrossFactor
import MDO4.PairedMixedSingleton

/-! The shared root equation gives paired budgets on the crossed and one-singleton faces. -/
namespace OMA.MDO4.PairedCrossSectionBudget

open BudgetSymmetry (BudgetOn)
open SixSectionData (axes)

theorem cross {S : Finset (Fin 13)} (hs : S ⊆ Finset.univ.map (axes 88))
    (ha : axes 88 0 ∈ S) (hd : axes 88 3 ∈ S) : BudgetOn S := by
  apply PairedSectionBudget.of_exclusion 88 hs
  intro _ B m x hB hx hp _ h hz
  exact PairedPrincipalCrossFactor.no_matching_of_zero B hB m x hx (hp 0 ha) (hp 3 hd) h hz

theorem cross_full : BudgetOn (Finset.univ.map (axes 88)) :=
  cross (Finset.Subset.refl _) (Finset.mem_map.mpr ⟨0,Finset.mem_univ _,rfl⟩)
    (Finset.mem_map.mpr ⟨3,Finset.mem_univ _,rfl⟩)

theorem singleton {S : Finset (Fin 13)} (hs : S ⊆ Finset.univ.map (axes 101)) : BudgetOn S := by
  apply PairedSectionBudget.of_exclusion 101 hs
  intro _ B m x hB hx _ _ h hz
  exact PairedMixedSingleton.no_matching_of_zero B hB m x hx h hz

end OMA.MDO4.PairedCrossSectionBudget
