import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import MDO4.PrincipalCrossed1
import MDO4.PrincipalFewNoCrossed
import MDO4.RegistryOneClosed
import MDO4.RegistryOneMiddle
import MDO4.RegistryOneDense

/-! The complete branch with one positive principal coefficients. -/
namespace OMA.MDO4.RegisteredOnePrincipal

theorem positive : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.main
    PrincipalCrossed1.normalize
    RegistryOneClosed.parent
    RegistryOneMiddle.parent
    RegistryOneDense.parent

private theorem one_zero : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V A M μ x hA hμ hx hg _ hn hp hz
  exact PrincipalFewNoCrossed.certified V A M μ x hA hμ hx hg hn (hp.le.trans (by decide)) hz

theorem parent : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.main one_zero positive

end OMA.MDO4.RegisteredOnePrincipal

#check OMA.MDO4.RegisteredOnePrincipal.parent
#print axioms OMA.MDO4.RegisteredOnePrincipal.parent
