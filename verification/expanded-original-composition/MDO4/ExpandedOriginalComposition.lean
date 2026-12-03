import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import MDO4.PrincipalFreeBranch
import MDO4.SevenContactGrowthStep
import MDO4.ExpandedCrossedBudgets
import MDO4.AllThreePrincipalBranch
import MDO4.PrincipalFewNoCrossed
import MDO4.Closure

/-! Compose the principal, crossed-support and section reductions at both original statements. -/
namespace OMA.MDO4.ExpandedOriginalComposition

private theorem one_zero : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V A M μ x hA hμ hx hg _ hn hp hz
  exact PrincipalFewNoCrossed.certified V A M μ x hA hμ hx hg hn (hp.le.trans (by decide)) hz

private theorem one : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.main one_zero PrincipalCrossedChildren1.proof

private theorem two_zero : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro V A M μ x hA hμ hx hg _ hn hp hz
  exact PrincipalFewNoCrossed.certified V A M μ x hA hμ hx hg hn (hp.le.trans (by decide)) hz

private theorem two : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.main two_zero PrincipalCrossedChildren2.proof

private theorem budget : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.main PrincipalFreeComposition.certified one two ThreePrincipalComposition.certified

private theorem finite : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1.H2 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.main CanonicalContactNormalization.normalize budget

private theorem growth : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro U p w h c f hm hp
  exact SevenContactGrowthStep.reach U p c f hm hp

theorem remaining : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1.main growth finite

theorem four_dimensional : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.main acceptedProjectionH1 remaining

end OMA.MDO4.ExpandedOriginalComposition
