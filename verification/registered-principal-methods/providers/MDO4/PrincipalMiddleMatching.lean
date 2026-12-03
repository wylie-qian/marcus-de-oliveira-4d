import MDO4.PrincipalDenseCoded
import MDO4.ContactRectangleBudget
import MDO4.PairedSingletonBudget
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck

/-! Genuine budget inequalities for the eight middle supports assigned to matching. -/
namespace OMA.MDO4.PrincipalMiddleMatching

open BudgetSymmetry (BudgetOn budgetOn_map_iff)
open ContactOrbitData (axis)
open ContactRectangleBudget (rectangleSupport)
open SixSectionData (axes terms)
open PrincipalDenseCoded (Raw code use_budget)
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

set_option maxRecDepth 65000
set_option maxHeartbeats 0

private theorem rectangle (j : Fin 103)
    (cover : ∃ r : Fin 24, (Finset.univ.map (axes j)).map (axis r).toEmbedding ⊆ rectangleSupport) :
    BudgetOn (Finset.univ.map (axes j)) := by
  obtain ⟨r, hr⟩ := cover
  apply (budgetOn_map_iff r _).mp
  exact ContactRectangleBudget.budgetOn hr

private theorem bounds63 : boundsCheck 63 = true := by decide +kernel

private theorem comparison63 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 63) (terms 63) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity63 : GaleNumeratorBudget.SectionIdentity (axes 63)
    (fun x => SectionPolynomial.value x (terms 63)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 63 bounds63 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison63

private theorem budget63 : BudgetOn (Finset.univ.map (axes 63)) := by
  apply GaleNumeratorBudget.budgetOn_of_excluded (axes 63) (Finset.Subset.refl _) identity63
  intro U A m x hA _ hx hc h hz
  exact PairedSingletonBudget.excluded_of_unitary_root U A m x hA
    (fun i => hx i (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)) hc h hz

private theorem budget47 : BudgetOn (Finset.univ.map (axes 47)) :=
  rectangle 47 (by decide +kernel)

private theorem code47 : code (Finset.univ.map (axes 47)) = 5088 := by decide +kernel

private theorem budget52 : BudgetOn (Finset.univ.map (axes 52)) :=
  rectangle 52 (by decide +kernel)

private theorem code52 : code (Finset.univ.map (axes 52)) = 5026 := by decide +kernel

private theorem budget53 : BudgetOn (Finset.univ.map (axes 53)) :=
  rectangle 53 (by decide +kernel)

private theorem code53 : code (Finset.univ.map (axes 53)) = 5025 := by decide +kernel

private theorem budget56 : BudgetOn (Finset.univ.map (axes 56)) :=
  rectangle 56 (by decide +kernel)

private theorem code56 : code (Finset.univ.map (axes 56)) = 5010 := by decide +kernel

private theorem code63 : code (Finset.univ.map (axes 63)) = 4905 := by decide +kernel

private theorem budget67 : BudgetOn (Finset.univ.map (axes 67)) :=
  rectangle 67 (by decide +kernel)

private theorem code67 : code (Finset.univ.map (axes 67)) = 4786 := by decide +kernel

private theorem budget68 : BudgetOn (Finset.univ.map (axes 68)) :=
  rectangle 68 (by decide +kernel)

private theorem code68 : code (Finset.univ.map (axes 68)) = 4785 := by decide +kernel

private theorem budget74 : BudgetOn (Finset.univ.map (axes 74)) :=
  rectangle 74 (by decide +kernel)

private theorem code74 : code (Finset.univ.map (axes 74)) = 4771 := by decide +kernel

theorem certified : Raw [5088,5026,5025,5010,4905,4786,4785,4771] := by
  intro V A M μ x hA hμ hx hg hn hcode
  rcases List.mem_cons.mp hcode with h | h
  · exact use_budget budget47 V A M μ x hA hμ hx hg hn (h.trans code47.symm)
  · rcases List.mem_cons.mp h with h | h
    · exact use_budget budget52 V A M μ x hA hμ hx hg hn (h.trans code52.symm)
    · rcases List.mem_cons.mp h with h | h
      · exact use_budget budget53 V A M μ x hA hμ hx hg hn (h.trans code53.symm)
      · rcases List.mem_cons.mp h with h | h
        · exact use_budget budget56 V A M μ x hA hμ hx hg hn (h.trans code56.symm)
        · rcases List.mem_cons.mp h with h | h
          · exact use_budget budget63 V A M μ x hA hμ hx hg hn (h.trans code63.symm)
          · rcases List.mem_cons.mp h with h | h
            · exact use_budget budget67 V A M μ x hA hμ hx hg hn (h.trans code67.symm)
            · rcases List.mem_cons.mp h with h | h
              · exact use_budget budget68 V A M μ x hA hμ hx hg hn (h.trans code68.symm)
              · exact use_budget budget74 V A M μ x hA hμ hx hg hn ((List.mem_singleton.mp h).trans code74.symm)

end OMA.MDO4.PrincipalMiddleMatching
