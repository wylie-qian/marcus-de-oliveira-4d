import MDO4.PrincipalMiddleOrder44
import MDO4.CompactChamberTable
import MDO4.FiveChamberGenerators
import MDO4.PrincipalCrossedGroups
import MDO4.PrincipalCrossedSectionChecks

/-! Direct unitary cost inequalities and their strictly positive factors certify the selected closed faces. -/
namespace OMA.MDO4.OnePrincipalClosedMixed70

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

private def projection70_2 : Fin 3 ↪ Fin 6 := ⟨![0,1,4], by decide +kernel⟩

private def projection70_3 : Fin 3 ↪ Fin 6 := ⟨![5,1,2], by decide +kernel⟩

private def projection70_4 : Fin 5 → Fin 6 := ![0,1,2,4,5]

private def generators70 : Fin 5 → Expr 6 := ![
    differenceSquare 0 1 1 1,
    differenceSquare 0 5 1 1,
    dcf projection70_2,
    crossed projection70_3,
    .table (SectionEmbedding.liftTable projection70_4 (FiveSectionData.terms 44))]
private def strict70 : Fin 5 → Bool := ![false,false,false,true,true]
private def certificate70 : Certificate 6 5 :=
  ⟨terms 70, constTable 2, ![
    [⟨1, ![0,0,0,1,2,0]⟩, ⟨1, ![0,0,0,1,2,1]⟩, ⟨1, ![0,0,0,2,2,0]⟩, ⟨2, ![0,0,1,1,2,1]⟩, ⟨1, ![0,0,1,2,2,0]⟩, ⟨1, ![0,1,0,1,1,0]⟩],
    [⟨2, ![0,1,0,1,2,0]⟩],
    [⟨2, ![0,0,0,1,1,2]⟩, ⟨2, ![0,0,0,2,1,1]⟩, ⟨2, ![0,1,0,1,1,0]⟩, ⟨4, ![0,1,1,1,1,0]⟩, ⟨2, ![0,1,2,1,1,0]⟩],
    [⟨2, ![0,0,0,1,0,1]⟩, ⟨6, ![0,0,1,1,0,0]⟩, ⟨4, ![0,0,1,1,0,1]⟩, ⟨6, ![0,0,1,1,1,0]⟩, ⟨8, ![0,0,1,1,1,1]⟩, ⟨4, ![0,0,1,1,2,1]⟩, ⟨2, ![0,0,1,2,0,0]⟩, ⟨2, ![0,0,1,2,0,1]⟩, ⟨4, ![0,0,1,2,1,1]⟩, ⟨2, ![0,0,1,2,2,1]⟩, ⟨4, ![0,0,2,1,0,0]⟩, ⟨8, ![0,0,2,1,1,0]⟩, ⟨4, ![0,0,2,1,2,0]⟩, ⟨2, ![0,0,2,2,0,0]⟩, ⟨4, ![0,0,2,2,1,0]⟩, ⟨2, ![0,0,2,2,2,0]⟩, ⟨4, ![0,1,1,1,0,0]⟩, ⟨2, ![0,1,1,1,0,1]⟩, ⟨2, ![0,1,1,1,1,1]⟩, ⟨4, ![0,1,2,1,0,0]⟩, ⟨4, ![0,1,2,1,1,0]⟩, ⟨2, ![1,0,0,1,2,1]⟩],
    [⟨2, ![0,0,0,0,0,0]⟩]], [], 0, ![2,3,3,2,2,2], 14⟩

private theorem checked70 : check generators70 strict70 certificate70 = true := by
  decide +kernel

/-- A positive generator and a residual with 255 positive coefficients give the strict sign. -/
theorem row70_pos : PositiveOnBudget (axes 70) (terms 70) := by
  intro U x hx hc
  have h0 : 0 ≤ (generators70 0).value x :=
    differenceSquare_nonneg x 0 1 1 1
  have h1 : 0 ≤ (generators70 1).value x :=
    differenceSquare_nonneg x 0 5 1 1
  have h2 : 0 ≤ (generators70 2).value x :=
    dcf_nonneg U (axes 70) 0 projection70_2 (by decide +kernel) x hx hc
  have h3 : 0 < (generators70 3).value x :=
    ccf_pos U (axes 70) 2 projection70_3 (by decide +kernel) x hx hc
  have h4 : 0 < (generators70 4).value x :=
    lift_pos U 0 (FiveSectionData.axes 44) (axes 70) projection70_4
      (by decide +kernel) (by decide +kernel) (FiveSectionData.terms 44) PrincipalMiddleFactorSigns.Order44.row44_pos x hx hc
  have hg (i : Fin 5) : 0 ≤ (generators70 i).value x := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3.le
    · exact h4.le
  have hs (i : Fin 5) (hi : strict70 i = true) : 0 < (generators70 i).value x := by
    fin_cases i
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · exact h3
    · exact h4
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact section_pos _ _ _ checked70 x hx hg hs

private def rows : List (Fin 103) := [70]
private def indices : Fin 1 → Fin 103 := ![70]
private theorem row_codes : rowCodes rows = [4778] := by decide +kernel
private theorem bounds (r : Fin 1) : boundsCheck (indices r) = true := by
  fin_cases r
  decide +kernel
private theorem comparison (r : Fin 1) (a : Fin 2) : comparisonCheck (indices r) a = true := by
  fin_cases r
  fin_cases a <;> decide +kernel

private theorem checked_faces (j : Fin 103) (hj : j ∈ rows) (S : Finset (Fin 13))
    (hS : S ⊆ activeSet (axes j)) : BudgetOn S := by
  have eqn : j = 70 := List.mem_singleton.mp hj
  subst j
  exact PrincipalCrossedSectionChecks.closed 70 (bounds 0) (comparison 0) row70_pos hS

theorem budget : RawBudget (fun S => inClosed (code S) [4778]) :=
  raw_of_budget _ fun _ h => closed_of_rows rows checked_faces (row_codes.symm ▸ h)

end OMA.MDO4.OnePrincipalClosedMixed70
