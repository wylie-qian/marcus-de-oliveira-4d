import MDO4.SixBudgetTable
import MDO4.PrincipalSectionPositivity
import MDO4.SectionFactorBudget

/-! Coefficient and principal-slack positivity on strict six-axis unitary budgets. -/
namespace OMA.MDO4.SixSectionPositivity

open SectionFactorBudget (PositiveOnBudget)
open SectionSupportTable (positiveCoefficients positive_of_coefficients)
open SixSectionData (axes terms)

def coefficientCases : Finset (Fin 103) := {53,59,60,64,65,68,81,82,83,95}

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 32000 in
private theorem coefficients (j : Fin 103) (hj : j ∈ coefficientCases) :
    positiveCoefficients (terms j) = true := by
  simp only [coefficientCases, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def principalCases : Finset (Fin 103) := {11,12,16,18,32,36}

private def pair (j : Fin 103) : Fin 6 × Fin 6 := if j = 11 then (1,5) else (0,1)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 32000 in
private theorem principal (j : Fin 103) (hj : j ∈ principalCases) :
    (axes j (pair j).1).val < 3 ∧ (axes j (pair j).2).val < 3 ∧ (pair j).1 ≠ (pair j).2 ∧
    PrincipalSectionPositivity.check (pair j).1 [(pair j).2] 2 (terms j) = true := by
  simp only [principalCases, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def cases : Finset (Fin 103) := coefficientCases ∪ principalCases

theorem cases_card : cases.card = 16 := by decide +kernel

/-- Sixteen additional signs are strict for every genuine unitary, including vanishing coordinates. -/
theorem evaluate_pos (j : Fin 103) (hj : j ∈ cases) : PositiveOnBudget (axes j) (terms j) := by
  rcases Finset.mem_union.mp hj with h | h
  · exact fun _ x hx _ => positive_of_coefficients _ (coefficients j h) x hx
  obtain ⟨ha,hb,hne,hc⟩ := principal j h
  exact fun U => PrincipalSectionPositivity.evaluate_pos_of_check U (axes j) (pair j).1
    [(pair j).2] 2 _ ha (fun i hi => (List.mem_singleton.mp hi).symm ▸ hb)
    (fun he => hne (List.mem_singleton.mp he)) (by simp) hc

end OMA.MDO4.SixSectionPositivity
