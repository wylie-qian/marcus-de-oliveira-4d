import MDO4.EightMaximizers
import MDO4.SixSignCases
import MDO4.SixKroneckerValue
import MDO4.MixedSingleton

/-! Apply the current six-axis sign and determinant certificates to both original declarations. -/
namespace OMA.MDO4.SixVerifiedBudgets

open BudgetSymmetry (BudgetOn)
open SectionSupportTable (activeSet)
open SixSectionData (axes)

def regularRows : Finset (Fin 103) := SixSignCases.cases ∩ SixKroneckerValue.checkedRows

theorem budgetOn_regular (j : Fin 103) (hj : j ∈ regularRows) {S : Finset (Fin 13)}
    (hS : S ⊆ activeSet (axes j)) : BudgetOn S :=
  SectionBudget.budgetOn_of_section_square (axes j) hS _
    (SixKroneckerValue.square_of_mem j (Finset.mem_inter.mp hj).2)
    (SixSignCases.evaluate_pos j (Finset.mem_inter.mp hj).1)

def cases : Finset (Fin 103) := SixMixedBudget.cases ∪ regularRows ∪ {101}

theorem budgetOn (j : Fin 103) (hj : j ∈ cases) : BudgetOn (activeSet (axes j)) := by
  rcases Finset.mem_union.mp hj with hr | hs
  · rcases Finset.mem_union.mp hr with hm | h
    · exact SixMixedBudget.budgetOn j hm
    · exact budgetOn_regular j h (Finset.Subset.refl _)
  · obtain rfl : j = 101 := Finset.mem_singleton.mp hs
    have he : activeSet (axes 101) = MixedSingleton.support := by decide +kernel
    exact he ▸ MixedSingleton.budgetOn

def RemainingBudget : Prop := ∀ j : Fin 103, j ∉ cases → BudgetOn (activeSet (axes j))

theorem remaining_count : (Finset.univ \ cases).card = 103 - cases.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

/-- These rows include both their determinant and sign, or the separate spectral exclusion. -/
theorem verified_subset : ({0,3,7,9,11,12,13,14,15,16,17,18,19,20,23,25,53,88,101} : Finset (Fin 103)) ⊆ cases := by
  decide +kernel

theorem remaining_le : (Finset.univ \ cases).card ≤ 84 := by
  have h := Finset.card_le_card verified_subset
  have h19 : ({0,3,7,9,11,12,13,14,15,16,17,18,19,20,23,25,53,88,101} : Finset (Fin 103)).card = 19 := by
    decide +kernel
  rw [remaining_count]
  omega

private theorem remaining_iff : EightMaximizers.RemainingBudget ↔ RemainingBudget := by
  constructor
  · exact fun h j hj => h j (fun h₀ => hj (Finset.mem_union_left _ (Finset.mem_union_left _ h₀)))
  · intro h j _
    by_cases hj : j ∈ cases
    · exact budgetOn j hj
    · exact h j hj

theorem remaining_H2_iff_remaining : R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 ↔
    RemainingBudget := EightMaximizers.remaining_H2_iff_remaining.trans remaining_iff

theorem four_iff_remaining : R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1 ↔
    RemainingBudget := EightMaximizers.four_iff_remaining.trans remaining_iff

end OMA.MDO4.SixVerifiedBudgets
