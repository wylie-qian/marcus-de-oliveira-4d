import MDO4.OnePrincipalClosedLowerFactors
import MDO4.SixChamberMergedCosts
import MDO4.CompactChamberTable
import MDO4.FiveChamberGenerators
import MDO4.PrincipalCrossedGroups
import MDO4.PrincipalCrossedSectionChecks

/-! Projected unitary inequalities certify every closed face of section 48. -/
namespace OMA.MDO4.OnePrincipalClosedFaces48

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

private def projection48_3 : Fin 3 ↪ Fin 6 := ⟨![5,1,2], by decide +kernel⟩

private def projection48_4 : Fin 4 ↪ Fin 6 := ⟨![0,1,2,5], by decide +kernel⟩

private def projection48_5 : Fin 4 ↪ Fin 6 := ⟨![0,1,2,5], by decide +kernel⟩

private def projection48_6 : Fin 4 ↪ Fin 6 := ⟨![0,1,2,5], by decide +kernel⟩

private def projection48_7 : Fin 4 → Fin 6 := ![0,1,2,5]

private def projection48_8 : Fin 4 → Fin 6 := ![3,1,2,5]

private def projection48_9 : Fin 4 → Fin 6 := ![4,1,2,5]

private def projection48_10 : Fin 5 → Fin 6 := ![0,1,2,3,5]

private def projection48_11 : Fin 5 → Fin 6 := ![0,1,2,4,5]

private def projection48_12 : Fin 5 → Fin 6 := ![1,3,4,2,5]

private def generators48 : Fin 13 → Expr 6 := ![
    differenceSquare 0 1 1 1,
    differenceSquare 0 2 1 1,
    differenceSquare 3 4 1 1,
    crossed projection48_3,
    SixChamberMergedCosts.merged projection48_4,
    SixChamberMergedCosts.shifted false projection48_5,
    SixChamberMergedCosts.shifted true projection48_6,
    .table (SectionEmbedding.liftTable projection48_7 OnePrincipalClosedLowerFactors.F4.factor),
    .table (SectionEmbedding.liftTable projection48_8 OnePrincipalClosedLowerFactors.F5.factor),
    .table (SectionEmbedding.liftTable projection48_9 OnePrincipalClosedLowerFactors.F5.factor),
    .table (SectionEmbedding.liftTable projection48_10 OnePrincipalClosedLowerFactors.F6.factor),
    .table (SectionEmbedding.liftTable projection48_11 OnePrincipalClosedLowerFactors.F6.factor),
    .table (SectionEmbedding.liftTable projection48_12 OnePrincipalClosedLowerFactors.F7.factor)]
private def strict48 : Fin 13 → Bool := ![false,false,false,true,false,true,true,true,true,true,true,true,true]
private def certificate48 : Certificate 6 13 :=
  ⟨terms 48, constTable 96, ![
    [⟨32, ![0,1,2,1,0,2]⟩],
    [⟨32, ![0,2,1,0,1,2]⟩],
    [⟨24, ![0,1,1,0,0,2]⟩],
    [⟨6, ![0,0,0,0,0,0]⟩, ⟨32, ![0,0,2,0,1,0]⟩, ⟨6, ![1,1,1,0,0,0]⟩, ⟨6, ![2,0,0,0,0,1]⟩, ⟨3, ![2,0,1,0,0,1]⟩, ⟨3, ![2,1,0,0,0,1]⟩],
    [⟨96, ![0,1,1,0,1,1]⟩, ⟨96, ![0,1,1,1,0,1]⟩, ⟨144, ![0,1,1,1,1,1]⟩, ⟨48, ![0,1,1,1,2,1]⟩, ⟨48, ![0,1,1,2,1,1]⟩],
    [⟨3, ![0,0,0,0,0,1]⟩, ⟨6, ![0,1,0,0,0,0]⟩, ⟨3, ![0,1,0,0,0,1]⟩, ⟨192, ![0,1,0,1,2,1]⟩, ⟨192, ![0,1,0,2,1,1]⟩, ⟨96, ![0,1,0,2,2,1]⟩, ⟨6, ![0,1,1,0,0,0]⟩, ⟨48, ![0,1,1,1,1,1]⟩, ⟨48, ![0,1,1,1,2,1]⟩, ⟨48, ![0,1,1,2,1,1]⟩, ⟨32, ![0,1,2,0,1,0]⟩, ⟨32, ![0,1,2,0,1,1]⟩, ⟨3, ![0,2,0,0,0,0]⟩, ⟨192, ![0,2,0,1,2,0]⟩, ⟨192, ![0,2,0,2,1,0]⟩, ⟨96, ![0,2,0,2,2,0]⟩, ⟨3, ![0,2,1,0,0,0]⟩, ⟨192, ![0,2,1,1,2,0]⟩, ⟨192, ![0,2,1,2,1,0]⟩],
    [⟨3, ![0,0,0,0,0,1]⟩, ⟨6, ![0,0,1,0,0,0]⟩, ⟨3, ![0,0,1,0,0,1]⟩, ⟨192, ![0,0,1,1,2,1]⟩, ⟨192, ![0,0,1,2,1,1]⟩, ⟨96, ![0,0,1,2,2,1]⟩, ⟨3, ![0,0,2,0,0,0]⟩, ⟨192, ![0,0,2,1,2,0]⟩, ⟨192, ![0,0,2,2,1,0]⟩, ⟨96, ![0,0,2,2,2,0]⟩, ⟨6, ![0,1,1,0,0,0]⟩, ⟨48, ![0,1,1,1,1,1]⟩, ⟨48, ![0,1,1,1,2,1]⟩, ⟨48, ![0,1,1,2,1,1]⟩, ⟨3, ![0,1,2,0,0,0]⟩, ⟨192, ![0,1,2,1,2,0]⟩, ⟨192, ![0,1,2,2,1,0]⟩, ⟨32, ![0,2,1,1,0,0]⟩, ⟨32, ![0,2,1,1,0,1]⟩],
    [⟨90, ![0,0,0,0,0,0]⟩, ⟨93, ![0,0,1,0,0,0]⟩, ⟨192, ![0,0,1,1,1,0]⟩, ⟨93, ![0,1,0,0,0,0]⟩, ⟨192, ![0,1,0,1,1,0]⟩, ⟨96, ![0,1,1,0,0,0]⟩],
    [⟨3, ![0,1,0,0,0,0]⟩, ⟨3, ![1,1,0,0,0,0]⟩],
    [⟨32, ![0,0,1,0,1,1]⟩, ⟨32, ![0,1,0,1,0,1]⟩, ⟨32, ![0,2,0,1,0,0]⟩],
    [⟨96, ![0,0,0,0,1,0]⟩, ⟨96, ![0,0,0,1,0,0]⟩],
    [⟨96, ![0,0,0,0,1,0]⟩, ⟨96, ![0,0,0,1,0,0]⟩],
    [⟨3, ![0,0,1,0,0,0]⟩, ⟨3, ![1,0,1,0,0,0]⟩]], [], 0, ![2,3,3,3,3,2], 22⟩

private theorem checked48 : check generators48 strict48 certificate48 = true := by
  decide +kernel

/-- A positive generator and a residual with 706 positive coefficients give the strict sign. -/
theorem row48_pos : PositiveOnBudget (axes 48) (terms 48) := by
  intro U x hx hc
  have h0 : 0 ≤ (generators48 0).value x :=
    differenceSquare_nonneg x 0 1 1 1
  have h1 : 0 ≤ (generators48 1).value x :=
    differenceSquare_nonneg x 0 2 1 1
  have h2 : 0 ≤ (generators48 2).value x :=
    differenceSquare_nonneg x 3 4 1 1
  have h3 : 0 < (generators48 3).value x :=
    ccf_pos U (axes 48) 0 projection48_3 (by decide +kernel) x hx hc
  have h4 : 0 ≤ (generators48 4).value x :=
    SixChamberMergedCosts.merged_nonneg U (axes 48) 0 projection48_4 (by decide +kernel) x hx hc
  have h5 : 0 < (generators48 5).value x :=
    SixChamberMergedCosts.shifted_pos U false (axes 48) 0 projection48_5 (by decide +kernel) x hx hc
  have h6 : 0 < (generators48 6).value x :=
    SixChamberMergedCosts.shifted_pos U true (axes 48) 0 projection48_6 (by decide +kernel) x hx hc
  have h7 : 0 < (generators48 7).value x :=
    lift_pos U 0 (FourSectionData.axes 14) (axes 48) projection48_7
      (by decide +kernel) (by decide +kernel) OnePrincipalClosedLowerFactors.F4.factor OnePrincipalClosedLowerFactors.F4.factor_pos x hx hc
  have h8 : 0 < (generators48 8).value x :=
    lift_pos U 12 (FourSectionData.axes 36) (axes 48) projection48_8
      (by decide +kernel) (by decide +kernel) OnePrincipalClosedLowerFactors.F5.factor OnePrincipalClosedLowerFactors.F5.factor_pos x hx hc
  have h9 : 0 < (generators48 9).value x :=
    lift_pos U 18 (FourSectionData.axes 36) (axes 48) projection48_9
      (by decide +kernel) (by decide +kernel) OnePrincipalClosedLowerFactors.F5.factor OnePrincipalClosedLowerFactors.F5.factor_pos x hx hc
  have h10 : 0 < (generators48 10).value x :=
    lift_pos U 0 (FiveSectionData.axes 30) (axes 48) projection48_10
      (by decide +kernel) (by decide +kernel) OnePrincipalClosedLowerFactors.F6.factor OnePrincipalClosedLowerFactors.F6.factor_pos x hx hc
  have h11 : 0 < (generators48 11).value x :=
    lift_pos U 1 (FiveSectionData.axes 30) (axes 48) projection48_11
      (by decide +kernel) (by decide +kernel) OnePrincipalClosedLowerFactors.F6.factor OnePrincipalClosedLowerFactors.F6.factor_pos x hx hc
  have h12 : 0 < (generators48 12).value x :=
    lift_pos U 3 (FiveSectionData.axes 63) (axes 48) projection48_12
      (by decide +kernel) (by decide +kernel) OnePrincipalClosedLowerFactors.F7.factor OnePrincipalClosedLowerFactors.F7.factor_pos x hx hc
  have hg (i : Fin 13) : 0 ≤ (generators48 i).value x := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3.le
    · exact h4
    · exact h5.le
    · exact h6.le
    · exact h7.le
    · exact h8.le
    · exact h9.le
    · exact h10.le
    · exact h11.le
    · exact h12.le
  have hs (i : Fin 13) (hi : strict48 i = true) : 0 < (generators48 i).value x := by
    fin_cases i
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · exact h3
    · change false = true at hi
      cases hi
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11
    · exact h12
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact section_pos _ _ _ checked48 x hx hg hs

private def rows : List (Fin 103) := [48]
private def indices : Fin 1 → Fin 103 := ![48]
private theorem row_codes : rowCodes rows = [5064] := by decide +kernel
private theorem bounds (r : Fin 1) : boundsCheck (indices r) = true := by
  fin_cases r
  decide +kernel
private theorem comparison (r : Fin 1) (a : Fin 2) : comparisonCheck (indices r) a = true := by
  fin_cases r
  fin_cases a <;> decide +kernel

private theorem checked_faces (j : Fin 103) (hj : j ∈ rows) (S : Finset (Fin 13))
    (hS : S ⊆ activeSet (axes j)) : BudgetOn S := by
  have eqn : j = 48 := List.mem_singleton.mp hj
  subst j
  exact PrincipalCrossedSectionChecks.closed 48 (bounds 0) (comparison 0) row48_pos hS

theorem budget : RawBudget (fun S => inClosed (code S) [5064]) :=
  raw_of_budget _ fun _ h => closed_of_rows rows checked_faces (row_codes.symm ▸ h)

end OMA.MDO4.OnePrincipalClosedFaces48
