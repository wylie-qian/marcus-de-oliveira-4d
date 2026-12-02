import MDO4.FourBudgetTable
import MDO4.FourSectionCertificate
import MDO4.FourFactorTables
import MDO4.PrincipalSectionPositivity

/-! Nine maximizing permutations suffice for signed support in dimension four. -/
namespace OMA.MDO4.NineMaximizers

open scoped BigOperators
open SpectralOrbit (Perm Unitary4)
open BlockGapRelabel (Mat contactsAt)
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open BudgetSymmetry (BudgetOn)
open SectionSupportTable (positiveCoefficients activeSet)
open FourSectionData (axes terms)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem cases_cover : ∀ j : Fin 40,
    j ∈ PrincipalSectionPositivity.principalCases ∨ (∃ t, FourFactorTables.factorIndex t = j) ∨
      positiveCoefficients (terms j) = true := by decide +kernel

/-- The normalized polynomial factor is strictly positive on every residual four-axis budget. -/
theorem evaluate_pos_table (U : Unitary4) (j : Fin 40) (u : Fin 4 → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hc : (∑ i, u i * ordinaryCost (weight U) (axes j i)) < -expectation (weight U) exceptional) :
    0 < SectionBudget.evaluate u (SectionPolynomial.polynomial (terms j)) := by
  rcases cases_cover j with hp | ⟨t, rfl⟩ | hpos
  · exact PrincipalSectionPositivity.evaluate_pos U j hp u hu hc
  · exact FourFactorTables.evaluate_pos U t u hu hc
  · exact SectionSupportTable.positive_of_coefficients _ hpos u hu

/-- The actual unitary budget holds on each listed four-axis section and all of its subsets. -/
theorem budgetOn_table (j : Fin 40) {S : Finset (Fin 13)} (hS : S ⊆ activeSet (axes j)) : BudgetOn S :=
  SectionBudget.budgetOn_of_section_square (axes j) hS _ (FourSectionCertificate.residual_squares j)
    (fun U => evaluate_pos_table U j)

/-- Every canonical budget with at most four ordinary blocks holds. -/
theorem budgetOn_of_card_le_four (S : Finset (Fin 13)) (hS : S.card ≤ 4) : BudgetOn S :=
  FourBudgetTable.budgetOn_of_card_le_four (fun j => budgetOn_table j (Finset.Subset.refl _)) S hS

/-- A complex rank-two score has signed unitary mean at most its maximum if nine matchings attain it. -/
theorem support_of_nine_maximizers (U : Unitary4) (A : Mat) (hr : A.rank ≤ 2) (M : ℝ)
    (htop : ∀ s : Perm, (∏ i, A i (s i)).re ≤ M) (hc : 9 ≤ (contactsAt A M).card) :
    ∑ s : Perm, weight U s * (∏ i, A i (s i)).re ≤ M :=
  ContactCountBudget.support_of_budget_cases 4 budgetOn_of_card_le_four U A hr M htop (by omega)

/-- The original H2 is equivalent to the 176 remaining five- and six-axis budgets. -/
theorem remaining_H2_iff_remaining : R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 ↔
    FourBudgetTable.RemainingBudget :=
  TenMaximizers.remaining_H2_iff_remaining.trans
    (FourBudgetTable.remaining_iff (fun j => budgetOn_table j (Finset.Subset.refl _)))

/-- The four-dimensional parent is equivalent to the same 176 budgets. -/
theorem four_iff_remaining : R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1 ↔
    FourBudgetTable.RemainingBudget :=
  TenMaximizers.four_iff_remaining.trans
    (FourBudgetTable.remaining_iff (fun j => budgetOn_table j (Finset.Subset.refl _)))

end OMA.MDO4.NineMaximizers
