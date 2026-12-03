import MDO4.PrincipalDenseCoded
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck
import MDO4.PairedPrincipalCycle
import MDO4.PairedPrincipalCrossFactor

/-! Use the paired rank-two exclusions on the two dense matching sections. -/
namespace OMA.MDO4.PrincipalDenseMatching

open BudgetSymmetry (BudgetOn)
open SixSectionData (axes terms)
open PrincipalDenseCoded (Raw code use_budget)
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

set_option maxRecDepth 65000
set_option maxHeartbeats 0

private theorem bounds87 : boundsCheck 87 = true := by decide +kernel

private theorem comparison87 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 87) (terms 87) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity87 : GaleNumeratorBudget.SectionIdentity (axes 87)
    (fun x => SectionPolynomial.value x (terms 87)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 87 bounds87 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison87

private theorem bounds88 : boundsCheck 88 = true := by decide +kernel

private theorem comparison88 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 88) (terms 88) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity88 : GaleNumeratorBudget.SectionIdentity (axes 88)
    (fun x => SectionPolynomial.value x (terms 88)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 88 bounds88 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison88

private theorem budget87 : BudgetOn (Finset.univ.map (axes 87)) := by
  apply GaleNumeratorBudget.budgetOn_of_excluded (axes 87) (Finset.Subset.refl _) identity87
  intro _ A m x hA _ hx _ h hz
  exact PairedPrincipalCycle.no_matching_of_zero A hA m x
    (fun i => hx i (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)) h hz

private theorem budget88 : BudgetOn (Finset.univ.map (axes 88)) := by
  apply GaleNumeratorBudget.budgetOn_of_excluded (axes 88) (Finset.Subset.refl _) identity88
  intro _ A m x hA hx hp _ h hz
  exact PairedPrincipalCrossFactor.no_matching_of_zero A hA m x hx
    (hp 0 (Finset.mem_map.mpr ⟨0,Finset.mem_univ _,rfl⟩))
    (hp 3 (Finset.mem_map.mpr ⟨3,Finset.mem_univ _,rfl⟩)) h hz

private theorem code87 : code (Finset.univ.map (axes 87)) = 4158 := by decide +kernel
private theorem code88 : code (Finset.univ.map (axes 88)) = 4155 := by decide +kernel

theorem certified : Raw [4158,4155] := by
  intro V A M μ x hA hμ hx hg hn hcode
  rcases List.mem_cons.mp hcode with h | h
  · exact use_budget budget87 V A M μ x hA hμ hx hg hn (h.trans code87.symm)
  · exact use_budget budget88 V A M μ x hA hμ hx hg hn ((List.mem_singleton.mp h).trans code88.symm)

end OMA.MDO4.PrincipalDenseMatching
