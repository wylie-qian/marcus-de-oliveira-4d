import MDO4.PrincipalDense85Donors
import MDO4.CompactChamberTable
import MDO4.FiveChamberGenerators
import MDO4.PrincipalCrossedGroups
import MDO4.PrincipalCrossedSectionChecks

/-! Direct unitary cost inequalities and their strictly positive factors certify the selected closed faces. -/
namespace OMA.MDO4.OnePrincipalClosedCrossed78And84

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

private def projection78_4 : Fin 3 ↪ Fin 6 := ⟨![0,1,4], by decide +kernel⟩

private def projection78_5 : Fin 3 ↪ Fin 6 := ⟨![0,4,5], by decide +kernel⟩

private def projection78_6 : Fin 3 → Fin 6 := ![0,4,5]

private def projection78_7 : Fin 4 → Fin 6 := ![0,1,4,5]

private def generators78 : Fin 8 → Expr 6 := ![
    differenceSquare 0 1 1 1,
    differenceSquare 0 2 1 1,
    differenceSquare 0 3 1 1,
    differenceSquare 1 5 1 1,
    dcf projection78_4,
    crossed projection78_5,
    .table (SectionEmbedding.liftTable projection78_6 PrincipalDense85Donors.divisor86),
    .table (SectionEmbedding.liftTable projection78_7 PrincipalDense85Donors.divisor87)]
private def strict78 : Fin 8 → Bool := ![false,false,false,false,false,true,true,true]
private def certificate78 : Certificate 6 8 :=
  ⟨terms 78, constTable 16, ![
    [⟨1, ![0,0,1,0,2,0]⟩, ⟨8, ![0,0,1,2,2,0]⟩, ⟨8, ![0,0,2,0,2,0]⟩, ⟨8, ![0,0,2,0,2,1]⟩, ⟨16, ![0,0,2,1,2,0]⟩, ⟨8, ![0,0,2,1,2,1]⟩, ⟨8, ![0,0,2,2,2,0]⟩, ⟨4, ![0,1,1,1,1,0]⟩, ⟨8, ![0,1,1,2,1,0]⟩, ⟨8, ![0,1,1,2,1,2]⟩],
    [⟨4, ![0,2,0,1,2,2]⟩, ⟨16, ![0,2,0,2,1,1]⟩, ⟨8, ![0,2,0,2,2,1]⟩],
    [⟨8, ![0,1,1,0,2,0]⟩, ⟨4, ![0,2,1,0,2,1]⟩, ⟨12, ![0,2,1,0,2,2]⟩],
    [⟨4, ![1,1,1,0,2,0]⟩, ⟨28, ![1,1,1,1,2,0]⟩],
    [⟨16, ![0,1,0,2,1,1]⟩, ⟨16, ![0,1,0,2,1,2]⟩, ⟨16, ![0,1,1,0,1,0]⟩, ⟨40, ![0,1,1,0,1,1]⟩, ⟨28, ![0,1,1,0,1,2]⟩, ⟨32, ![0,1,1,1,1,0]⟩, ⟨16, ![0,1,1,2,1,0]⟩, ⟨16, ![0,2,0,2,0,1]⟩, ⟨16, ![0,2,0,2,0,2]⟩, ⟨4, ![0,2,1,0,1,0]⟩, ⟨28, ![0,2,1,1,1,0]⟩, ⟨12, ![1,0,1,0,1,2]⟩, ⟨16, ![1,1,0,1,1,1]⟩, ⟨20, ![1,1,0,1,1,2]⟩, ⟨24, ![1,1,0,2,1,1]⟩, ⟨4, ![1,1,1,0,1,1]⟩, ⟨12, ![1,1,1,0,1,2]⟩],
    [⟨4, ![0,2,1,0,1,1]⟩, ⟨8, ![1,1,1,1,1,1]⟩],
    [⟨4, ![0,0,0,1,1,1]⟩, ⟨4, ![0,0,1,0,1,0]⟩, ⟨4, ![0,0,1,0,1,1]⟩, ⟨8, ![0,0,1,1,1,1]⟩, ⟨4, ![0,0,2,0,1,0]⟩, ⟨4, ![0,0,2,1,1,0]⟩, ⟨2, ![0,1,1,0,1,0]⟩, ⟨4, ![0,1,1,0,1,1]⟩, ⟨8, ![0,1,1,1,1,0]⟩, ⟨8, ![0,1,1,1,1,1]⟩, ⟨4, ![0,1,1,2,0,1]⟩],
    [⟨16, ![0,0,0,0,0,0]⟩, ⟨16, ![0,0,0,0,0,1]⟩, ⟨32, ![0,0,0,1,0,0]⟩, ⟨20, ![0,0,0,1,0,1]⟩, ⟨16, ![0,0,0,2,0,0]⟩, ⟨16, ![0,0,1,0,0,0]⟩, ⟨20, ![0,0,1,0,0,1]⟩, ⟨24, ![0,0,1,1,0,0]⟩, ⟨24, ![0,0,1,1,0,1]⟩, ⟨16, ![0,1,0,0,0,0]⟩, ⟨16, ![0,1,0,0,0,1]⟩, ⟨32, ![0,1,0,1,0,0]⟩, ⟨32, ![0,1,0,1,0,1]⟩, ⟨16, ![0,1,0,2,0,0]⟩]], [], 0, ![2,3,2,2,2,2], 17⟩

private theorem checked78 : check generators78 strict78 certificate78 = true := by
  decide +kernel

/-- A positive generator and a residual with 366 positive coefficients give the strict sign. -/
theorem row78_pos : PositiveOnBudget (axes 78) (terms 78) := by
  intro U x hx hc
  have h0 : 0 ≤ (generators78 0).value x :=
    differenceSquare_nonneg x 0 1 1 1
  have h1 : 0 ≤ (generators78 1).value x :=
    differenceSquare_nonneg x 0 2 1 1
  have h2 : 0 ≤ (generators78 2).value x :=
    differenceSquare_nonneg x 0 3 1 1
  have h3 : 0 ≤ (generators78 3).value x :=
    differenceSquare_nonneg x 1 5 1 1
  have h4 : 0 ≤ (generators78 4).value x :=
    dcf_nonneg U (axes 78) 0 projection78_4 (by decide +kernel) x hx hc
  have h5 : 0 < (generators78 5).value x :=
    dff_pos U (axes 78) 0 projection78_5 (by decide +kernel) x hx hc
  have h6 : 0 < (generators78 6).value x :=
    lift_pos U 0 (TripleSectionData.axes 13) (axes 78) projection78_6
      (by decide +kernel) (by decide +kernel) PrincipalDense85Donors.divisor86 PrincipalDense85Donors.divisor86_pos x hx hc
  have h7 : 0 < (generators78 7).value x :=
    lift_pos U 0 (FourSectionData.axes 28) (axes 78) projection78_7
      (by decide +kernel) (by decide +kernel) PrincipalDense85Donors.divisor87 PrincipalDense85Donors.divisor87_pos x hx hc
  have hg (i : Fin 8) : 0 ≤ (generators78 i).value x := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5.le
    · exact h6.le
    · exact h7.le
  have hs (i : Fin 8) (hi : strict78 i = true) : 0 < (generators78 i).value x := by
    fin_cases i
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · exact h5
    · exact h6
    · exact h7
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact section_pos _ _ _ checked78 x hx hg hs

private def projection84_5 : Fin 3 ↪ Fin 6 := ⟨![0,1,3], by decide +kernel⟩

private def projection84_6 : Fin 3 ↪ Fin 6 := ⟨![0,3,4], by decide +kernel⟩

private def projection84_7 : Fin 3 → Fin 6 := ![0,3,4]

private def projection84_8 : Fin 4 → Fin 6 := ![0,1,3,4]

private def generators84 : Fin 9 → Expr 6 := ![
    differenceSquare 0 1 1 1,
    differenceSquare 0 2 1 1,
    differenceSquare 0 4 1 1,
    differenceSquare 1 4 1 1,
    differenceSquare 1 5 1 1,
    dcf projection84_5,
    crossed projection84_6,
    .table (SectionEmbedding.liftTable projection84_7 PrincipalDense85Donors.divisor86),
    .table (SectionEmbedding.liftTable projection84_8 PrincipalDense85Donors.divisor87)]
private def strict84 : Fin 9 → Bool := ![false,false,false,false,false,false,true,true,true]
private def certificate84 : Certificate 6 9 :=
  ⟨terms 84, constTable 16, ![
    [⟨1, ![0,0,0,2,0,1]⟩, ⟨8, ![0,0,0,2,0,2]⟩, ⟨8, ![0,0,0,2,1,2]⟩, ⟨1, ![0,0,1,2,0,0]⟩, ⟨16, ![0,0,1,2,1,1]⟩, ⟨8, ![0,0,2,2,0,0]⟩, ⟨8, ![0,0,2,2,1,0]⟩],
    [⟨32, ![0,1,0,2,2,1]⟩],
    [⟨16, ![0,1,1,2,0,1]⟩],
    [⟨16, ![1,0,1,2,0,2]⟩, ⟨16, ![1,0,2,2,0,1]⟩, ⟨12, ![1,1,0,2,0,1]⟩],
    [⟨8, ![1,0,2,2,0,0]⟩],
    [⟨16, ![0,0,1,1,0,2]⟩, ⟨16, ![0,1,0,1,0,1]⟩, ⟨24, ![0,1,0,1,1,1]⟩, ⟨28, ![0,1,0,1,2,1]⟩, ⟨16, ![0,1,1,1,0,0]⟩, ⟨16, ![0,1,1,1,0,2]⟩, ⟨48, ![0,1,1,1,1,0]⟩, ⟨28, ![0,1,1,1,2,0]⟩, ⟨8, ![0,1,2,1,0,0]⟩, ⟨16, ![0,1,2,1,0,1]⟩, ⟨12, ![0,2,0,1,0,1]⟩, ⟨40, ![1,0,0,1,2,1]⟩, ⟨2, ![1,0,1,1,2,0]⟩],
    [⟨4, ![0,2,0,1,1,1]⟩, ⟨4, ![0,2,1,1,1,0]⟩, ⟨4, ![1,1,0,1,1,1]⟩, ⟨10, ![1,1,1,1,1,0]⟩],
    [⟨4, ![0,0,0,1,0,1]⟩, ⟨4, ![0,0,0,1,0,2]⟩, ⟨4, ![0,0,0,1,1,1]⟩, ⟨16, ![0,0,1,0,1,1]⟩, ⟨4, ![0,0,1,1,0,0]⟩, ⟨4, ![0,0,1,1,1,0]⟩, ⟨32, ![0,0,1,1,1,1]⟩, ⟨4, ![0,0,2,1,0,0]⟩, ⟨2, ![0,1,0,1,0,1]⟩, ⟨4, ![0,1,0,1,1,1]⟩, ⟨2, ![0,1,1,1,0,0]⟩, ⟨4, ![0,1,1,1,1,0]⟩],
    [⟨16, ![0,0,0,0,0,0]⟩, ⟨16, ![0,0,0,0,0,1]⟩, ⟨16, ![0,0,0,0,1,0]⟩, ⟨20, ![0,0,0,0,1,1]⟩, ⟨16, ![0,0,1,0,0,0]⟩, ⟨32, ![0,0,1,0,0,1]⟩, ⟨20, ![0,0,1,0,1,0]⟩, ⟨16, ![0,1,0,0,0,0]⟩, ⟨16, ![0,1,0,0,1,0]⟩]], [], 0, ![2,3,2,2,2,2], 16⟩

private theorem checked84 : check generators84 strict84 certificate84 = true := by
  decide +kernel

/-- A positive generator and a residual with 353 positive coefficients give the strict sign. -/
theorem row84_pos : PositiveOnBudget (axes 84) (terms 84) := by
  intro U x hx hc
  have h0 : 0 ≤ (generators84 0).value x :=
    differenceSquare_nonneg x 0 1 1 1
  have h1 : 0 ≤ (generators84 1).value x :=
    differenceSquare_nonneg x 0 2 1 1
  have h2 : 0 ≤ (generators84 2).value x :=
    differenceSquare_nonneg x 0 4 1 1
  have h3 : 0 ≤ (generators84 3).value x :=
    differenceSquare_nonneg x 1 4 1 1
  have h4 : 0 ≤ (generators84 4).value x :=
    differenceSquare_nonneg x 1 5 1 1
  have h5 : 0 ≤ (generators84 5).value x :=
    dcf_nonneg U (axes 84) 0 projection84_5 (by decide +kernel) x hx hc
  have h6 : 0 < (generators84 6).value x :=
    dff_pos U (axes 84) 0 projection84_6 (by decide +kernel) x hx hc
  have h7 : 0 < (generators84 7).value x :=
    lift_pos U 0 (TripleSectionData.axes 13) (axes 84) projection84_7
      (by decide +kernel) (by decide +kernel) PrincipalDense85Donors.divisor86 PrincipalDense85Donors.divisor86_pos x hx hc
  have h8 : 0 < (generators84 8).value x :=
    lift_pos U 0 (FourSectionData.axes 28) (axes 84) projection84_8
      (by decide +kernel) (by decide +kernel) PrincipalDense85Donors.divisor87 PrincipalDense85Donors.divisor87_pos x hx hc
  have hg (i : Fin 9) : 0 ≤ (generators84 i).value x := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6.le
    · exact h7.le
    · exact h8.le
  have hs (i : Fin 9) (hi : strict84 i = true) : 0 < (generators84 i).value x := by
    fin_cases i
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · exact h6
    · exact h7
    · exact h8
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact section_pos _ _ _ checked84 x hx hg hs

private def rows : List (Fin 103) := [78,84]
private def indices : Fin 2 → Fin 103 := ![78,84]
private theorem row_codes : rowCodes rows = [4668,4654] := by decide +kernel
private theorem bounds (r : Fin 2) : boundsCheck (indices r) = true := by
  fin_cases r <;> decide +kernel
private theorem comparison (r : Fin 2) (a : Fin 2) : comparisonCheck (indices r) a = true := by
  fin_cases r <;> fin_cases a <;> decide +kernel

private theorem checked_faces (j : Fin 103) (hj : j ∈ rows) (S : Finset (Fin 13))
    (hS : S ⊆ activeSet (axes j)) : BudgetOn S := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · exact PrincipalCrossedSectionChecks.closed 78 (bounds 0) (comparison 0) row78_pos hS
  · exact PrincipalCrossedSectionChecks.closed 84 (bounds 1) (comparison 1) row84_pos hS

theorem budget : RawBudget (fun S => inClosed (code S) [4668,4654]) :=
  raw_of_budget _ fun _ h => closed_of_rows rows checked_faces (row_codes.symm ▸ h)

end OMA.MDO4.OnePrincipalClosedCrossed78And84
