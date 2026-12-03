import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import MDO4.PrincipalCrossed2
import MDO4.PrincipalFewNoCrossed
import MDO4.TwoPrincipalClosedRegistry
import MDO4.TwoPrincipalSparseRegistry
import MDO4.RegistryTwoDense

/-! The complete branch with two positive principal coefficients. -/
namespace OMA.MDO4.RegisteredTwoPrincipal

theorem positive : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 :=
  OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.main
    PrincipalCrossed2.normalize
    TwoPrincipalClosedRegistry.parent
    TwoPrincipalSparseRegistry.parent
    RegistryTwoDense.parent

private theorem two_zero : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro V A M μ x hA hμ hx hg _ hn hp hz
  exact PrincipalFewNoCrossed.certified V A M μ x hA hμ hx hg hn (hp.le.trans (by decide)) hz

theorem parent : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 :=
  OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.main two_zero positive

end OMA.MDO4.RegisteredTwoPrincipal

#check OMA.MDO4.RegisteredTwoPrincipal.parent
#print axioms OMA.MDO4.RegisteredTwoPrincipal.parent
