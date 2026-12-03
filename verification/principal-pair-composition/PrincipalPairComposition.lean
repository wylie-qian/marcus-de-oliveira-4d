import MDO4.PrincipalPairRegistry
import MDO4.PrincipalRow98Cover
import MDO4.PrincipalRow99Cover
import MDO4.PrincipalRow100Cover

/-! Compose the three closed supports and normalization at the exact two-singleton registry goal. -/

theorem OMA.solution :
    _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.main
    OMA.MDO4.PrincipalPairRegistry.normalize
    (OMA.MDO4.PrincipalPairClosed.rawClosed_of_budget OMA.MDO4.PrincipalRow98Cover.budget)
    (OMA.MDO4.PrincipalPairClosed.rawClosed_of_budget OMA.MDO4.PrincipalRow99Cover.budget)
    (OMA.MDO4.PrincipalPairClosed.rawClosed_of_budget OMA.MDO4.PrincipalRow100Cover.budget)

#check _root_.OMA.solution
#print axioms _root_.OMA.solution
