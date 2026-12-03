import MDO4.GaleSixBudget
import MDO4.PairedPrincipalBudget
import MDO4.PairedSingletonBudget

/-! The signed root and the paired discriminants give unitary budgets on sections 10 and 63. -/
namespace OMA.MDO4.GalePairedSectionBudget

open BudgetSymmetry (BudgetOn)
open SixSectionData (axes)

/-- The three-principal exclusion is valid on all supported faces. -/
theorem principal {S : Finset (Fin 13)} (hs : S ⊆ Finset.univ.map (axes 10)) : BudgetOn S := by
  apply GaleNumeratorBudget.budgetOn_of_excluded (axes 10) hs
    (GaleNumeratorSection.Six.Peeling.verified_identity 10)
  intro U A m x hA hx _ hc h hz
  exact PairedPrincipalBudget.excluded_of_unitary_root U A m x hA hx hc h hz

/-- The two-singleton exclusion applies when all six selected coefficients are positive. -/
theorem singleton : BudgetOn (Finset.univ.map (axes 63)) := by
  apply GaleNumeratorBudget.budgetOn_of_excluded (axes 63) (Finset.Subset.refl _)
    (GaleNumeratorSection.Six.Peeling.verified_identity 63)
  intro U A m x hA _ hx hc h hz
  exact PairedSingletonBudget.excluded_of_unitary_root U A m x hA
    (fun a => hx a (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)) hc h hz

end OMA.MDO4.GalePairedSectionBudget
