import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
import MDO4.ThreePrincipalOrbit
import MDO4.ThreePrincipalRow8Compact
import MDO4.ThreePrincipalRow9
import MDO4.ThreePrincipalRow10

/-! The complete three-principal, three-crossed section budget. -/
namespace OMA.MDO4.SaturatedPrincipal

private theorem row8 : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro V A M μ x hA hμ hx hg hn hS
  exact ThreePrincipalRow8Compact.closed V A M μ x hA hμ hx hg hn hS.le

private theorem row9 : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro V A M μ x hA hμ hx hg hn hS
  exact ThreePrincipalRow9.closed V A M μ x hA hμ hx hg hn hS.le

private theorem row10 : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H4 := by
  intro V A M μ x hA hμ hx hg hn hS
  exact ThreePrincipalRow10.closed V A M μ x hA hμ hx hg hn hS.le

theorem certified : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.main ThreePrincipalOrbit.normalize row8 row9 row10

end OMA.MDO4.SaturatedPrincipal

theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := OMA.MDO4.SaturatedPrincipal.certified

#check OMA.solution
#print axioms OMA.solution
