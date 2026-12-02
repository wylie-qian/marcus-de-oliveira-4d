import MDO4.FiveFactorData
import MDO4.FiveSectionDeletion
import MDO4.SectionFactorBudget

/-! Five-axis positivity from exact factorization and divisors on four-axis faces. -/
namespace OMA.MDO4.FiveFactorBudget

open SectionFactorBudget (PositiveOnBudget)
open FiveFactorData (rowIndex factor indices factors witness)
open FiveSectionData (axes terms)
open RelaxedOrders (permutation)
open SectionPolynomial (value)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem products : ∀ j, SectionFactorization.check 3 (terms (rowIndex j)) (factors j) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private theorem lower_certificates (n : Fin 5) :
    let w := witness n
    (∀ i, ContactOrbitData.axis w.stabilizer (FourSectionData.axes w.lower i) =
      axes (rowIndex w.row) (SectionDominance.keep w.removed (permutation w.order) i)) ∧
    SectionDominance.check w.removed (permutation w.order) 1 [] (factor w.factorId) w.divisor = true ∧
    SectionFactorization.check 3 (FourSectionData.terms w.lower) [w.divisor,w.quotient] = true ∧
    0 < value (fun _ : Fin 4 => (0:ℤ)) w.divisor := by
  fin_cases n <;> decide +kernel

private theorem classify : ∀ j i, i ∈ indices j → SectionSupportTable.positiveCoefficients (factor i) = true ∨
    ∃ n, (witness n).row = j ∧ (witness n).factorId = i := by decide +kernel

private theorem factor_positive (n : Fin 5) :
    PositiveOnBudget (axes (rowIndex (witness n).row)) (factor (witness n).factorId) := by
  let w := witness n
  obtain ⟨ha, hdom, hdiv, hconst⟩ := lower_certificates n
  have hlow : PositiveOnBudget (FourSectionData.axes w.lower) w.divisor :=
    SectionFactorBudget.positive_factor _ _ _ _ (fun U => NineMaximizers.evaluate_pos_table U w.lower) hdiv hconst
  exact fun U => SectionDominance.evaluate_pos_of_check U w.removed (permutation w.order) w.stabilizer
    (axes (rowIndex w.row)) (FourSectionData.axes w.lower) ha 1 (by decide) [] _ _ hdom hlow

/-- Five-axis rows whose remaining signed factors are positive by a proper-face divisor. -/
def cases : Finset (Fin 73) := Finset.univ.image rowIndex

theorem cases_card : cases.card = 4 := by decide +kernel

theorem disjoint_previous : Disjoint cases (FiveSectionDeletion.cases ∪ FiveSectionPositivity.covered) := by
  decide +kernel

/-- Positivity on all four additional strict unitary budgets. -/
theorem evaluate_pos (j : Fin 73) (hj : j ∈ cases) : PositiveOnBudget (axes j) (terms j) := by
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj
  apply SectionFactorBudget.positive_product _ _ _ (products r)
  intro f hf
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
  rcases classify r i hi with hp | ⟨n,hr,hw⟩
  · exact fun _ x hx _ => SectionSupportTable.positive_of_coefficients _ hp x hx
  · rw [← hr, ← hw]
    exact factor_positive n

end OMA.MDO4.FiveFactorBudget
