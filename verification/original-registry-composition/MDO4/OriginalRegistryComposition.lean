import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import MDO4.PrincipalFreeBranch
import MDO4.SevenContactGrowthStep
import MDO4.CompactSupportCoverCertified
import MDO4.SixVerifiedBudgets
import MDO4.Closure

/-! Apply the prospective reductions at the original statements. Positive principal cases
use the modular section budgets, whose standalone registry submissions are still in progress. -/
namespace OMA.MDO4.OriginalRegistryComposition

private theorem section_budgets : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 :=
  CanonicalContactNormalization.from_budget
    (CompactSupportCoverCertified.canonical_of_rows SixVerifiedBudgets.budgetOn_all)

private theorem one : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro V A M μ x hA hμ hx hg hcard hneg _
  exact section_budgets V A M μ x hA hμ hx hg hcard hneg

private theorem two : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro V A M μ x hA hμ hx hg hcard hneg _
  exact section_budgets V A M μ x hA hμ hx hg hcard hneg

private theorem three : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro V A M μ x hA hμ hx hg hcard hneg _
  exact section_budgets V A M μ x hA hμ hx hg hcard hneg

private theorem budget : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.main PrincipalFreeComposition.certified one two three

private theorem finite : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1.H2 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.main CanonicalContactNormalization.normalize budget

private theorem growth : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro U p w h c f hm hp
  exact SevenContactGrowthStep.reach U p c f hm hp

theorem remaining : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1.main growth finite

theorem four_dimensional : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.main acceptedProjectionH1 remaining

end OMA.MDO4.OriginalRegistryComposition
