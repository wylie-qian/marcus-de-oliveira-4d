import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import MDO4.PrincipalCrossedGroups
import MDO4.PrincipalCrossed2
import MDO4.SixVerifiedBudgets

/-! Compose the exact parent signature using its grouped six-axis budget certificates. -/
namespace OMA.MDO4.PrincipalCrossedComposite2

open PrincipalCrossedCover (code inClosed)
open PrincipalCrossedGroups (rowCodes raw_of_budget)
open PrincipalCrossed2 (closed sparse dense)

private def lowerRows : List (Fin 103) := [14,18,23,25,31,41,45]
private def sparseRows : List (Fin 103) := [12,13,15,16,17,19,20,21,22,24,26,27,28,29,30]
private def denseRows : List (Fin 103) := [32,33,34,35,36,37,38,39,40,42,43,44,46]

private theorem closedCodes : rowCodes lowerRows = closed := by decide +kernel
private theorem sparseCodes : rowCodes sparseRows = sparse := by decide +kernel
private theorem denseCodes : rowCodes denseRows = dense := by decide +kernel
private theorem regular : ∀ j ∈ lowerRows, j ∈ SixVerifiedBudgets.regularRows := by decide +kernel

theorem closedBudget : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 :=
  raw_of_budget (fun S => inClosed (code S) closed) fun _ hs =>
    PrincipalCrossedGroups.closed_of_rows lowerRows
      (fun j hj _ h => SixVerifiedBudgets.budgetOn_regular j (regular j hj) h) (closedCodes.symm ▸ hs)

theorem sparseBudget : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 :=
  raw_of_budget (fun S => code S ∈ sparse) fun _ hs =>
    PrincipalCrossedGroups.full_of_rows sparseRows
      (fun j _ => SixVerifiedBudgets.budgetOn_all j) (sparseCodes.symm ▸ hs)

theorem denseBudget : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 :=
  raw_of_budget (fun S => code S ∈ dense) fun _ hs =>
    PrincipalCrossedGroups.full_of_rows denseRows
      (fun j _ => SixVerifiedBudgets.budgetOn_all j) (denseCodes.symm ▸ hs)

end OMA.MDO4.PrincipalCrossedComposite2

theorem OMA.solution : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.main
    OMA.MDO4.PrincipalCrossed2.normalize
    OMA.MDO4.PrincipalCrossedComposite2.closedBudget
    OMA.MDO4.PrincipalCrossedComposite2.sparseBudget
    OMA.MDO4.PrincipalCrossedComposite2.denseBudget

#check _root_.OMA.solution
#print axioms _root_.OMA.solution
