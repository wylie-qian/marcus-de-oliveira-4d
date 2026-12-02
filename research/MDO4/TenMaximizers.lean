import MDO4.TripleSectionCertificate
import MDO4.ThreeAxisBudget

/-! Ten maximizing permutations suffice for signed support in dimension four. -/
namespace OMA.MDO4.TenMaximizers

open scoped BigOperators
open SpectralOrbit (Perm Unitary4)
open BlockGapRelabel (Mat contactsAt)

/-- Every support with at most three ordinary blocks satisfies the actual unitary budget. -/
theorem budgetOn_of_card_le_three (S : Finset (Fin 13)) (hS : S.card ≤ 3) : BudgetSymmetry.BudgetOn S :=
  ThreeAxisBudget.budgetOn_of_card_le_three TripleSectionCertificate.residual_squares S hS

/-- At ten or more maximizing permutations the signed unitary mean satisfies the support bound. -/
theorem support_of_ten_maximizers (U : Unitary4) (A : Mat) (hr : A.rank ≤ 2) (M : ℝ)
    (htop : ∀ s : Perm, (∏ i, A i (s i)).re ≤ M) (hc : 10 ≤ (contactsAt A M).card) :
    ∑ s : Perm, weight U s * (∏ i, A i (s i)).re ≤ M :=
  ThreeAxisBudget.support_of_ten_maximizers TripleSectionCertificate.residual_squares U A hr M htop hc

/-- The original H2 is equivalent to the 216 remaining canonical budget tests. -/
theorem remaining_H2_iff_remaining : R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 ↔
    ThreeAxisBudget.RemainingBudget :=
  ThreeAxisBudget.remaining_H2_iff_remaining TripleSectionCertificate.residual_squares

/-- The four-dimensional parent has the same finite target. -/
theorem four_iff_remaining : R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1 ↔
    ThreeAxisBudget.RemainingBudget :=
  ThreeAxisBudget.four_iff_remaining TripleSectionCertificate.residual_squares

end OMA.MDO4.TenMaximizers
