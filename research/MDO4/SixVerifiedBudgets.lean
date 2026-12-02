import MDO4.EightMaximizers
import MDO4.CompactOrdinarySigns
import MDO4.SixKroneckerValue
import MDO4.MixedSingleton
import MDO4.MixedPrincipal
import MDO4.PureSixCycles
import MDO4.TwoPrincipalCycles
import MDO4.PrincipalTriangle
import MDO4.TwoPrincipalTriangle
import MDO4.SixChamberTriangle
import MDO4.CompactTail96
import MDO4.CompactSharedSection
import MDO4.SixPrincipalSingleton
import MDO4.SixHarmonicRow1
import MDO4.SixHarmonicRow6
import MDO4.DisjointConeRow24
import MDO4.DisjointConeRow28

/-! Apply the current six-axis sign and determinant certificates to both original declarations. -/
namespace OMA.MDO4.SixVerifiedBudgets

open BudgetSymmetry (BudgetOn)
open SectionSupportTable (activeSet)
open SixSectionData (axes)

def regularRows : Finset (Fin 103) := CompactOrdinarySigns.cases ∩ SixKroneckerValue.checkedRows

theorem budgetOn_regular (j : Fin 103) (hj : j ∈ regularRows) {S : Finset (Fin 13)}
    (hS : S ⊆ activeSet (axes j)) : BudgetOn S :=
  SectionBudget.budgetOn_of_section_square (axes j) hS _
    (SixKroneckerValue.square_of_mem j (Finset.mem_inter.mp hj).2)
    (CompactOrdinarySigns.evaluate_pos j (Finset.mem_inter.mp hj).1)

def interiorRows : Finset (Fin 103) := {1,2,5,6,24,28}

theorem budgetOn_interior (j : Fin 103) (hj : j ∈ interiorRows) : BudgetOn (activeSet (axes j)) := by
  simp only [interiorRows,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact SectionBudget.budgetOn_of_interior_square (axes 1) _
      (SixKroneckerValue.square_of_mem 1 (by decide +kernel)) SixHarmonicRow1.evaluate_pos
  · exact SixPrincipalSingleton.budgetOn
  · exact CompactSharedSection.budgetOn
  · exact SectionBudget.budgetOn_of_interior_square (axes 6) _
      (SixKroneckerValue.square_of_mem 6 (by decide +kernel)) SixHarmonicRow6.evaluate_pos
  · exact SectionBudget.budgetOn_of_interior_square (axes 24) _
      (SixKroneckerValue.square_of_mem 24 (by decide +kernel)) DisjointConeRow24.evaluate_pos
  · exact SectionBudget.budgetOn_of_interior_square (axes 28) _
      (SixKroneckerValue.square_of_mem 28 (by decide +kernel)) DisjointConeRow28.evaluate_pos

def spectralRows : Finset (Fin 103) := {10,38,46,63,87,96,101,102}

theorem budgetOn_spectral (j : Fin 103) (hj : j ∈ spectralRows) : BudgetOn (activeSet (axes j)) := by
  simp only [spectralRows,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he : activeSet (axes 10) = ({0,1,2,7,9,12} : Finset (Fin 13)) := by decide +kernel
    exact he ▸ PrincipalTriangle.budgetOn
  · have he : activeSet (axes 38) = ({0,1,3,8,9,11} : Finset (Fin 13)) := by decide +kernel
    exact he ▸ TwoPrincipalTriangle.budgetOn
  · have he : activeSet (axes 46) = ({0,1,9,10,11,12} : Finset (Fin 13)) := by decide +kernel
    exact he ▸ TwoPrincipalCycles.budgetOn
  · have he : activeSet (axes 63) = ({0,3,4,7,9,12} : Finset (Fin 13)) := by decide +kernel
    exact he ▸ SixChamberTriangle.budgetOn
  · have he : activeSet (axes 87) = ({0,7,8,9,10,11} : Finset (Fin 13)) := by decide +kernel
    exact he ▸ MixedPrincipal.budgetOn
  · have he : activeSet (axes 96) = ({3,4,5,8,9,11} : Finset (Fin 13)) := by decide +kernel
    exact he ▸ CompactTail96.budgetOn
  · have he : activeSet (axes 101) = MixedSingleton.support := by decide +kernel
    exact he ▸ MixedSingleton.budgetOn
  · have he : activeSet (axes 102) = PureSixCycles.support := by decide +kernel
    exact he ▸ PureSixCycles.budgetOn

def cases : Finset (Fin 103) := SixMixedBudget.cases ∪ regularRows ∪ interiorRows ∪ spectralRows

theorem budgetOn (j : Fin 103) (hj : j ∈ cases) : BudgetOn (activeSet (axes j)) := by
  simp only [cases,Finset.mem_union] at hj
  rcases hj with ((h | h) | h) | h
  · exact SixMixedBudget.budgetOn j h
  · exact budgetOn_regular j h (Finset.Subset.refl _)
  · exact budgetOn_interior j h
  · exact budgetOn_spectral j h

def RemainingBudget : Prop := ∀ j : Fin 103, j ∉ cases → BudgetOn (activeSet (axes j))

theorem remaining_count : (Finset.univ \ cases).card = 103 - cases.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

/-- These rows include both their determinant and sign, or the separate spectral exclusion. -/
theorem verified_subset : ({0,3,7,9,11,12,13,14,15,16,17,18,19,20,23,25,53,88,101} : Finset (Fin 103)) ⊆ cases := by
  decide +kernel

theorem remaining_rows : Finset.univ \ cases = (∅ : Finset (Fin 103)) := by
  decide +kernel

theorem cases_eq_univ : cases = Finset.univ := by decide +kernel

theorem budgetOn_all (j : Fin 103) : BudgetOn (activeSet (axes j)) := by
  apply budgetOn j
  rw [cases_eq_univ]
  exact Finset.mem_univ j

private theorem remaining_iff : EightMaximizers.RemainingBudget ↔ RemainingBudget := by
  constructor
  · exact fun h j hj => h j (fun h₀ => hj (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h₀))))
  · intro h j _
    by_cases hj : j ∈ cases
    · exact budgetOn j hj
    · exact h j hj

theorem remaining_H2_iff_remaining : R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 ↔
    RemainingBudget := EightMaximizers.remaining_H2_iff_remaining.trans remaining_iff

theorem four_iff_remaining : R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1 ↔
    RemainingBudget := EightMaximizers.four_iff_remaining.trans remaining_iff

end OMA.MDO4.SixVerifiedBudgets
