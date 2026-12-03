import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
import MDO4.PrincipalMiddleMatching
import MDO4.PrincipalMiddleCoefficients
import MDO4.PrincipalMiddleProducts
import MDO4.PrincipalMiddleCones
import MDO4.PrincipalMiddleCrossed
import MDO4.PrincipalMiddleProjected
import MDO4.PrincipalMiddleSlope
import MDO4.PrincipalMiddleElementary75

/-! The original middle-support case, by its two accepted subpartitions. -/
theorem OMA.MDO4.PrincipalMiddleComplete.certified : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 :=
  OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.main
    OMA.MDO4.PrincipalMiddleMatching.certified
    (OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.main
      OMA.MDO4.PrincipalMiddleCoefficients.certified
      OMA.MDO4.PrincipalMiddleProducts.certified
      OMA.MDO4.PrincipalMiddleCones.certified
      OMA.MDO4.PrincipalMiddleElementary75.budget)
    (OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.main
      OMA.MDO4.PrincipalMiddleCrossed.certified
      OMA.MDO4.PrincipalMiddleProjected.certified
      OMA.MDO4.PrincipalMiddleSlope.certified)

#print axioms OMA.MDO4.PrincipalMiddleComplete.certified
