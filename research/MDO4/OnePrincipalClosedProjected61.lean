import MDO4.OnePrincipalFractionalFactor37
import MDO4.SixChamberMergedCosts
import MDO4.CompactChamberTable
import MDO4.FiveChamberGenerators
import MDO4.PrincipalCrossedGroups
import MDO4.PrincipalCrossedSectionChecks

/-! Projected unitary inequalities certify every closed face of section 61. -/
namespace OMA.MDO4.OnePrincipalClosedProjected61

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

private def projection61_1 : Fin 3 ↪ Fin 6 := ⟨![0,1,4], by decide +kernel⟩

private def projection61_2 : Fin 3 ↪ Fin 6 := ⟨![0,4,5], by decide +kernel⟩

private def projection61_3 : Fin 3 ↪ Fin 6 := ⟨![4,1,2], by decide +kernel⟩

private def projection61_4 : Fin 4 ↪ Fin 6 := ⟨![0,1,2,4], by decide +kernel⟩

private def projection61_5 : Fin 4 ↪ Fin 6 := ⟨![0,1,2,4], by decide +kernel⟩

private def projection61_6 : Fin 4 ↪ Fin 6 := ⟨![0,1,2,4], by decide +kernel⟩

private def projection61_7 : Fin 5 → Fin 6 := ![0,1,2,4,5]

private def generators61 : Fin 8 → Expr 6 := ![
    differenceSquare 0 1 1 1,
    dcf projection61_1,
    crossed projection61_2,
    crossed projection61_3,
    SixChamberMergedCosts.merged projection61_4,
    SixChamberMergedCosts.shifted false projection61_5,
    SixChamberMergedCosts.shifted true projection61_6,
    .table (SectionEmbedding.liftTable projection61_7 OnePrincipalFractionalFactor37.factor)]
private def strict61 : Fin 8 → Bool := ![false,false,true,true,false,true,true,true]
private def certificate61 : Certificate 6 8 :=
  ⟨terms 61, constTable 6, ![
    [⟨3, ![0,0,0,2,2,0]⟩],
    [⟨6, ![0,1,0,1,1,2]⟩],
    [⟨6, ![0,2,0,1,1,1]⟩],
    [⟨6, ![0,0,1,2,0,2]⟩],
    [⟨18, ![0,1,0,1,1,1]⟩, ⟨5, ![0,1,1,1,1,1]⟩, ⟨4, ![0,1,1,1,1,2]⟩, ⟨10, ![1,0,0,1,1,2]⟩, ⟨4, ![1,0,1,1,1,2]⟩],
    [⟨6, ![0,0,0,2,1,1]⟩, ⟨6, ![0,1,0,1,1,0]⟩, ⟨7, ![0,1,1,1,1,1]⟩, ⟨4, ![0,1,1,1,1,2]⟩, ⟨6, ![1,0,0,1,1,1]⟩, ⟨2, ![1,0,1,1,1,1]⟩, ⟨4, ![1,0,1,1,1,2]⟩],
    [⟨6, ![0,0,1,2,0,0]⟩, ⟨12, ![0,0,1,2,0,1]⟩, ⟨6, ![0,0,1,2,1,0]⟩, ⟨12, ![0,0,1,2,1,1]⟩, ⟨6, ![0,0,1,2,1,2]⟩, ⟨6, ![0,0,2,2,0,0]⟩, ⟨12, ![0,0,2,2,0,1]⟩, ⟨6, ![0,0,2,2,0,2]⟩, ⟨6, ![0,1,1,1,1,0]⟩, ⟨5, ![0,1,1,1,1,1]⟩, ⟨2, ![0,1,1,1,1,2]⟩, ⟨6, ![1,0,1,1,1,1]⟩, ⟨2, ![1,0,1,1,1,2]⟩, ⟨4, ![1,1,0,1,1,2]⟩],
    [⟨6, ![0,0,0,0,0,0]⟩, ⟨6, ![0,0,0,0,0,1]⟩, ⟨12, ![0,0,0,1,0,0]⟩, ⟨10, ![0,0,0,1,0,1]⟩, ⟨6, ![0,0,1,0,0,0]⟩, ⟨6, ![0,0,1,0,0,1]⟩, ⟨12, ![0,0,1,1,0,0]⟩, ⟨12, ![0,0,1,1,0,1]⟩, ⟨6, ![0,1,0,0,0,0]⟩, ⟨6, ![0,1,0,0,0,1]⟩, ⟨6, ![0,1,1,0,0,0]⟩, ⟨6, ![0,1,1,0,0,1]⟩]], [], 0, ![2,3,3,2,2,2], 16⟩

private theorem checked61 : check generators61 strict61 certificate61 = true := by
  decide +kernel

/-- A positive generator and a residual with 229 positive coefficients give the strict sign. -/
theorem row61_pos : PositiveOnBudget (axes 61) (terms 61) := by
  intro U x hx hc
  have h0 : 0 ≤ (generators61 0).value x :=
    differenceSquare_nonneg x 0 1 1 1
  have h1 : 0 ≤ (generators61 1).value x :=
    dcf_nonneg U (axes 61) 0 projection61_1 (by decide +kernel) x hx hc
  have h2 : 0 < (generators61 2).value x :=
    dff_pos U (axes 61) 0 projection61_2 (by decide +kernel) x hx hc
  have h3 : 0 < (generators61 3).value x :=
    ccf_pos U (axes 61) 0 projection61_3 (by decide +kernel) x hx hc
  have h4 : 0 ≤ (generators61 4).value x :=
    SixChamberMergedCosts.merged_nonneg U (axes 61) 0 projection61_4 (by decide +kernel) x hx hc
  have h5 : 0 < (generators61 5).value x :=
    SixChamberMergedCosts.shifted_pos U false (axes 61) 0 projection61_5 (by decide +kernel) x hx hc
  have h6 : 0 < (generators61 6).value x :=
    SixChamberMergedCosts.shifted_pos U true (axes 61) 0 projection61_6 (by decide +kernel) x hx hc
  have h7 : 0 < (generators61 7).value x :=
    lift_pos U 0 (FiveSectionData.axes 37) (axes 61) projection61_7
      (by decide +kernel) (by decide +kernel) OnePrincipalFractionalFactor37.factor OnePrincipalFractionalFactor37.factor_pos x hx hc
  have hg (i : Fin 8) : 0 ≤ (generators61 i).value x := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2.le
    · exact h3.le
    · exact h4
    · exact h5.le
    · exact h6.le
    · exact h7.le
  have hs (i : Fin 8) (hi : strict61 i = true) : 0 < (generators61 i).value x := by
    fin_cases i
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · exact h2
    · exact h3
    · change false = true at hi
      cases hi
    · exact h5
    · exact h6
    · exact h7
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact section_pos _ _ _ checked61 x hx hg hs

private def rows : List (Fin 103) := [61]
private def indices : Fin 1 → Fin 103 := ![61]
private theorem row_codes : rowCodes rows = [4908] := by decide +kernel
private theorem bounds (r : Fin 1) : boundsCheck (indices r) = true := by
  fin_cases r
  decide +kernel
private theorem comparison (r : Fin 1) (a : Fin 2) : comparisonCheck (indices r) a = true := by
  fin_cases r
  fin_cases a <;> decide +kernel

private theorem checked_faces (j : Fin 103) (hj : j ∈ rows) (S : Finset (Fin 13))
    (hS : S ⊆ activeSet (axes j)) : BudgetOn S := by
  have eqn : j = 61 := List.mem_singleton.mp hj
  subst j
  exact PrincipalCrossedSectionChecks.closed 61 (bounds 0) (comparison 0) row61_pos hS

theorem budget : RawBudget (fun S => inClosed (code S) [4908]) :=
  raw_of_budget _ fun _ h => closed_of_rows rows checked_faces (row_codes.symm ▸ h)

end OMA.MDO4.OnePrincipalClosedProjected61
