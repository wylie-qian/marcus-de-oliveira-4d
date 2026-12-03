import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import MDO4.PrincipalCrossedGroups
import MDO4.PrincipalCrossed1
import MDO4.SixVerifiedBudgets

/-! Compose the exact parent signature using its grouped six-axis budget certificates. -/
namespace OMA.MDO4.PrincipalCrossedComposite1

open PrincipalCrossedCover (code inClosed)
open PrincipalCrossedGroups (rowCodes raw_of_budget)
open PrincipalCrossed1 (closed sparse dense)

private def lowerRows : List (Fin 103) := [48,49,57,60,61,66,70,71,78,80,83,84]
private def sparseRows : List (Fin 103) := [47,50,51,52,53,54,55,56,58,59,62,63,64,65,67,68,69,72,73,74,75,76,77]
private def denseRows : List (Fin 103) := [79,81,82,85,86,87,88]

private theorem closedCodes : rowCodes lowerRows = closed := by decide +kernel
private theorem sparseCodes : rowCodes sparseRows = sparse := by decide +kernel
private theorem denseCodes : rowCodes denseRows = dense := by decide +kernel
private theorem regular : ∀ j ∈ lowerRows, j ∈ SixVerifiedBudgets.regularRows := by decide +kernel

theorem closedBudget : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  raw_of_budget (fun S => inClosed (code S) closed) fun _ hs =>
    PrincipalCrossedGroups.closed_of_rows lowerRows
      (fun j hj _ h => SixVerifiedBudgets.budgetOn_regular j (regular j hj) h) (closedCodes.symm ▸ hs)

theorem sparseBudget : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 :=
  raw_of_budget (fun S => code S ∈ sparse) fun _ hs =>
    PrincipalCrossedGroups.full_of_rows sparseRows
      (fun j _ => SixVerifiedBudgets.budgetOn_all j) (sparseCodes.symm ▸ hs)

theorem denseBudget : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 :=
  raw_of_budget (fun S => code S ∈ dense) fun _ hs =>
    PrincipalCrossedGroups.full_of_rows denseRows
      (fun j _ => SixVerifiedBudgets.budgetOn_all j) (denseCodes.symm ▸ hs)

end OMA.MDO4.PrincipalCrossedComposite1

theorem OMA.solution : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.main
    OMA.MDO4.PrincipalCrossed1.normalize
    OMA.MDO4.PrincipalCrossedComposite1.closedBudget
    OMA.MDO4.PrincipalCrossedComposite1.sparseBudget
    OMA.MDO4.PrincipalCrossedComposite1.denseBudget

#check _root_.OMA.solution
#print axioms _root_.OMA.solution
