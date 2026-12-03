import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import MDO4.PrincipalPairNormalize

/-! Check the exact registry types in the ordinary research build. -/
namespace OMA.MDO4.PrincipalPairRegistry

open BudgetSymmetry (BudgetOn)
open PrincipalPairClosed (rawClosed_of_budget)

theorem normalize : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 :=
  PrincipalPairNormalize.normalize

theorem row98 (budget : ∀ S : Finset (Fin 13), S ⊆ {3,4,7,8,9,11} → BudgetOn S) :
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 :=
  rawClosed_of_budget budget

theorem row99 (budget : ∀ S : Finset (Fin 13), S ⊆ {3,4,7,9,10,11} → BudgetOn S) :
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 :=
  rawClosed_of_budget budget

theorem row100 (budget : ∀ S : Finset (Fin 13), S ⊆ {3,4,7,9,10,12} → BudgetOn S) :
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 :=
  rawClosed_of_budget budget

end OMA.MDO4.PrincipalPairRegistry
