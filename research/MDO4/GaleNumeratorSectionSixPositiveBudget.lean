import MDO4.GaleNumeratorBudget
import MDO4.GaleNumeratorSectionSixPositive
import MDO4.SixSectionPositivity

/-! The ten coefficient-positive sections give their full supported unitary budgets. -/
namespace OMA.MDO4.GaleNumeratorSection.Six.Positive

open SixSectionData (axes terms)

private theorem cases_eq : cases = SixSectionPositivity.coefficientCases := by decide +kernel

theorem budgetOn (j : Fin 103) (hj : j ∈ cases) {S : Finset (Fin 13)}
    (hS : S ⊆ SectionSupportTable.activeSet (axes j)) : BudgetSymmetry.BudgetOn S :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes j) hS (terms j) (identity j hj)
    (SixSectionPositivity.evaluate_pos j (Finset.mem_union.mpr (Or.inl (cases_eq ▸ hj))))

end OMA.MDO4.GaleNumeratorSection.Six.Positive
