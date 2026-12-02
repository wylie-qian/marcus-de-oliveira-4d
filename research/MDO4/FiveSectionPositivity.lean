import MDO4.FiveSectionData
import MDO4.PrincipalSectionPositivity
import MDO4.SectionSupportTable

/-! Direct coefficient and principal-slack certificates for five-axis sections. -/

namespace OMA.MDO4.FiveSectionPositivity

open scoped BigOperators
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open FiveSectionData (axes terms)
open SectionSupportTable (positiveCoefficients positive_of_coefficients)

/-- The rows with a positive constant and otherwise nonnegative coefficients. -/
def coefficientCases : Finset (Fin 73) :=
  {27, 28, 32, 34, 35, 36, 38, 42, 48, 49, 50, 54, 55, 58, 60, 61, 66, 72}

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem mem_coefficientCases_iff : ∀ j : Fin 73,
    j ∈ coefficientCases ↔ positiveCoefficients (terms j) = true := by
  decide +kernel

/-- The rows with two principal axes and a degree-two slack certificate. -/
def principalCases : Finset (Fin 73) := {5, 6, 8, 11, 13, 15, 17, 21, 22, 24}

private def principalPair (j : Fin 73) : Fin 5 × Fin 5 :=
  if j ∈ ({8, 15, 17, 22} : Finset (Fin 73)) then (1, 0) else (0, 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem principal_checked (j : Fin 73) (hj : j ∈ principalCases) :
    (axes j (principalPair j).1).val < 3 ∧ (axes j (principalPair j).2).val < 3 ∧
      (principalPair j).1 ≠ (principalPair j).2 ∧
      PrincipalSectionPositivity.check (principalPair j).1 [(principalPair j).2] 2 (terms j) =
        true := by
  simp only [principalCases, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Direct certificates on the original denominator-free table. -/
def covered : Finset (Fin 73) := coefficientCases ∪ principalCases

theorem covered_card : covered.card = 28 := by decide +kernel

/-- The twenty-eight certified table values are strictly positive under the
actual unitary budget, including when one or more active coefficients vanish. -/
theorem evaluate_pos (U : Unitary4) (j : Fin 73) (hj : j ∈ covered)
    (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i * ordinaryCost (weight U) (axes j i)) <
      -expectation (weight U) exceptional) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (terms j)) := by
  rcases Finset.mem_union.mp hj with h | h
  · exact positive_of_coefficients _ ((mem_coefficientCases_iff j).1 h) x hx
  obtain ⟨hstar, hother, hne, hc⟩ := principal_checked j h
  exact PrincipalSectionPositivity.evaluate_pos_of_check U (axes j) (principalPair j).1
    [(principalPair j).2] 2 _ hstar (fun i hi => (List.mem_singleton.mp hi).symm ▸ hother)
    (fun he => hne (List.mem_singleton.mp he)) (by simp) hc x hx hcost

end OMA.MDO4.FiveSectionPositivity
