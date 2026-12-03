import MDO4.CompactChamberTable
import MDO4.FiveChamberGenerators
import MDO4.PrincipalCrossedGroups
import MDO4.PrincipalCrossedSectionChecks

/-! Closed faces of sections 71 and 80. Their signed factors use the same two nonnegative generators. -/
namespace OMA.MDO4.OnePrincipalClosedTwoGuards

open scoped Matrix
open SectionExpression (Expr)
open CompactChamberTable FiveChamberGenerators
open SectionFactorBudget (PositiveOnBudget)
open SixSectionData (axes terms)
open BudgetSymmetry (BudgetOn)
open GaleNumeratorSection.Six (boundsCheck)
open GaleNumeratorSection.Six.Peeling (comparisonCheck)
open PrincipalCrossedCover (code inClosed)
open PrincipalCrossedGroups (RawBudget rowCodes closed_of_rows raw_of_budget)
open SectionSupportTable (activeSet)

set_option Elab.async false
set_option maxRecDepth 140000
set_option maxHeartbeats 0

private def costMap71_9 : Fin 3 ↪ Fin 6 := ⟨![0, 1, 4], by decide +kernel⟩

private def generators71 : Fin 2 → Expr 6 := ![differenceSquare 0 1 (1) (1),
    dcf costMap71_9]
private def strict71 : Fin 2 → Bool := ![false, false]
private def certificate71 : Certificate 6 2 :=
  ⟨terms 71,
   constTable 2,
   ![[⟨1, ![0, 0, 0, 1, 1, 0]⟩,
    ⟨2, ![0, 0, 0, 1, 1, 1]⟩],
   [⟨2, ![0, 1, 0, 0, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 0, 0, 1]⟩]],
   [[⟨1, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0, 1]⟩], [⟨1, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0, 0]⟩], [⟨1, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0, 0]⟩]],
   2, ![2, 3, 3, 2, 2, 2], 13⟩

private theorem checked71 : check generators71 strict71 certificate71 = true := by
  decide +kernel

theorem row71_pos : PositiveOnBudget (axes 71) (terms 71) := by
  intro U x hx hc
  have h7 : 0 ≤ (generators71 0).value x :=
    differenceSquare_nonneg x 0 1 (1) (1)
  have h9 : 0 ≤ (generators71 1).value x :=
    dcf_nonneg U (axes 71) 0 costMap71_9 (by decide +kernel) x hx hc
  have hg (i : Fin 2) : 0 ≤ (generators71 i).value x := by
    fin_cases i
    · exact h7
    · exact h9
  have hs (i : Fin 2) (hi : strict71 i = true) : 0 < (generators71 i).value x := by
    fin_cases i
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact section_pos _ _ _ checked71 x hx hg hs

private def costMap80_9 : Fin 3 ↪ Fin 6 := ⟨![0, 1, 4], by decide +kernel⟩

private def generators80 : Fin 2 → Expr 6 := ![differenceSquare 0 1 (1) (1),
    dcf costMap80_9]
private def strict80 : Fin 2 → Bool := ![false, false]
private def certificate80 : Certificate 6 2 :=
  ⟨terms 80,
   constTable 2,
   ![[⟨1, ![0, 0, 1, 0, 1, 0]⟩,
    ⟨2, ![0, 0, 1, 0, 1, 1]⟩],
   [⟨2, ![0, 1, 0, 0, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 0, 0, 1]⟩]],
   [[⟨1, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 1, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0, 1]⟩], [⟨1, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 0, 0]⟩], [⟨1, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 0, 0]⟩]],
   2, ![2, 3, 2, 2, 2, 2], 12⟩

private theorem checked80 : check generators80 strict80 certificate80 = true := by
  decide +kernel

theorem row80_pos : PositiveOnBudget (axes 80) (terms 80) := by
  intro U x hx hc
  have h7 : 0 ≤ (generators80 0).value x :=
    differenceSquare_nonneg x 0 1 (1) (1)
  have h9 : 0 ≤ (generators80 1).value x :=
    dcf_nonneg U (axes 80) 0 costMap80_9 (by decide +kernel) x hx hc
  have hg (i : Fin 2) : 0 ≤ (generators80 i).value x := by
    fin_cases i
    · exact h7
    · exact h9
  have hs (i : Fin 2) (hi : strict80 i = true) : 0 < (generators80 i).value x := by
    fin_cases i
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact section_pos _ _ _ checked80 x hx hg hs


private def rows : List (Fin 103) := [71,80]
private def indices : Fin 2 → Fin 103 := ![71,80]
private theorem row_codes : rowCodes rows = [4777,4665] := by decide +kernel

private theorem bounds (i : Fin 2) : boundsCheck (indices i) = true := by
  fin_cases i <;> decide +kernel

private theorem comparison (i a : Fin 2) : comparisonCheck (indices i) a = true := by
  fin_cases i <;> fin_cases a <;> decide +kernel

private theorem closed (j : Fin 103) (hj : j ∈ rows) (S : Finset (Fin 13))
    (hS : S ⊆ activeSet (axes j)) : BudgetOn S := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · exact PrincipalCrossedSectionChecks.closed 71 (bounds 0) (comparison 0) row71_pos hS
  · exact PrincipalCrossedSectionChecks.closed 80 (bounds 1) (comparison 1) row80_pos hS

theorem budget : RawBudget (fun S => inClosed (code S) [4777,4665]) :=
  raw_of_budget _ fun _ h => closed_of_rows rows closed (row_codes.symm ▸ h)

end OMA.MDO4.OnePrincipalClosedTwoGuards
