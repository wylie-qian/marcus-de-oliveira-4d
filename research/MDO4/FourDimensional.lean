import MDO4.CompactSupportCoverCertified
import MDO4.SixVerifiedBudgets

/-! Fixed-unitary support on the original four-dimensional branch. -/
namespace OMA.MDO4.FourDimensional

/-- Choose the rows first and apply support to the original lifted vertices. -/
theorem remaining_H2 : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 :=
  CompactSupportCoverCertified.remaining_H2_of_rows SixVerifiedBudgets.budgetOn_all

/-- Compose the lifted support with the accepted sibling through the merged reduction. -/
theorem four_dimensional : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1 :=
  four_of_remaining_H2 remaining_H2

end OMA.MDO4.FourDimensional
