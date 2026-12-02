import MDO4.FiveChamberUnitInterval
import MDO4.FiveFractionalBudget
import MDO4.FiveSectionData
import MDO4.NineMaximizers

/-! Fractional five-axis certificates rendered by `FiveChamberFractional.py`. -/

namespace OMA.MDO4.FiveChamberFractional

open scoped BigOperators Matrix
open SectionPolynomial (Term value polynomial)
open SectionExpression (Expr)
open FiveChamberCertificate (Certificate constant constant_value)
open FiveChamberGenerators
open FiveChamberCoordinates
open FiveChamberUnitInterval
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open FiveSectionData (axes terms)
open SectionEmbedding (liftTable)
open SectionFactorBudget (PositiveOnBudget)

private def divisor6 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨2, ![0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 2]⟩,
    ⟨2, ![0, 0, 1, 0]⟩,
    ⟨2, ![0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0]⟩,
    ⟨2, ![0, 1, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 1]⟩,
    ⟨4, ![0, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 1, 1]⟩,
    ⟨-1, ![0, 1, 1, 2]⟩,
    ⟨2, ![0, 1, 2, 0]⟩,
    ⟨-1, ![0, 1, 2, 1]⟩,
    ⟨1, ![0, 2, 0, 0]⟩,
    ⟨2, ![0, 2, 1, 0]⟩,
    ⟨-1, ![0, 2, 1, 1]⟩,
    ⟨1, ![0, 2, 2, 0]⟩,
    ⟨-1, ![0, 2, 2, 1]⟩,
    ⟨1, ![1, 0, 0, 0]⟩,
    ⟨2, ![1, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 2]⟩,
    ⟨2, ![1, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 1, 1]⟩,
    ⟨-1, ![1, 0, 1, 2]⟩,
    ⟨1, ![1, 0, 2, 0]⟩,
    ⟨-1, ![1, 0, 2, 1]⟩,
    ⟨2, ![1, 1, 0, 0]⟩,
    ⟨1, ![1, 1, 0, 1]⟩,
    ⟨-1, ![1, 1, 0, 2]⟩,
    ⟨3, ![1, 1, 1, 0]⟩,
    ⟨1, ![1, 1, 1, 2]⟩,
    ⟨1, ![1, 1, 2, 0]⟩,
    ⟨-1, ![1, 1, 2, 1]⟩,
    ⟨1, ![1, 2, 0, 0]⟩,
    ⟨-1, ![1, 2, 0, 1]⟩,
    ⟨1, ![1, 2, 1, 0]⟩,
    ⟨-1, ![1, 2, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 0, 2]⟩,
    ⟨1, ![2, 0, 1, 1]⟩,
    ⟨1, ![2, 1, 0, 1]⟩,
    ⟨1, ![2, 1, 1, 1]⟩,
    ⟨-1, ![2, 1, 1, 2]⟩]

private def quotient6 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0]⟩]

private theorem divisor6_pos : PositiveOnBudget (FourSectionData.axes 14) divisor6 :=
  SectionFactorBudget.positive_factor _ (FourSectionData.terms 14) _ quotient6
    (fun U => NineMaximizers.evaluate_pos_table U 14) (by decide +kernel) (by decide +kernel)

private def divisor86 : List (Term 3) := [⟨1, ![0, 0, 0]⟩,
    ⟨1, ![0, 0, 1]⟩,
    ⟨1, ![0, 1, 0]⟩,
    ⟨1, ![0, 1, 1]⟩,
    ⟨1, ![1, 0, 0]⟩,
    ⟨1, ![1, 0, 1]⟩,
    ⟨1, ![1, 1, 0]⟩,
    ⟨1, ![1, 1, 1]⟩,
    ⟨1, ![2, 0, 1]⟩,
    ⟨1, ![2, 1, 0]⟩,
    ⟨-2, ![2, 1, 1]⟩]

private def quotient86 : List (Term 3) := [⟨1, ![0, 0, 0]⟩,
    ⟨1, ![0, 0, 1]⟩,
    ⟨1, ![0, 1, 0]⟩,
    ⟨1, ![0, 1, 1]⟩]

private theorem divisor86_pos : PositiveOnBudget (TripleSectionData.axes 13) divisor86 :=
  SectionFactorBudget.positive_factor _ (TripleSectionData.terms 13) _ quotient86
    (fun U => ThreeAxisBudget.evaluate_pos U 13) (by decide +kernel) (by decide +kernel)

private def divisor87 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨2, ![0, 0, 1, 0]⟩,
    ⟨2, ![0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0]⟩,
    ⟨1, ![0, 0, 2, 1]⟩,
    ⟨2, ![0, 1, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 1]⟩,
    ⟨2, ![0, 1, 1, 0]⟩,
    ⟨2, ![0, 1, 1, 1]⟩,
    ⟨1, ![0, 2, 0, 0]⟩,
    ⟨1, ![0, 2, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 1]⟩,
    ⟨2, ![1, 0, 1, 0]⟩,
    ⟨2, ![1, 0, 1, 1]⟩,
    ⟨1, ![1, 0, 2, 0]⟩,
    ⟨1, ![1, 0, 2, 1]⟩,
    ⟨2, ![1, 1, 0, 0]⟩,
    ⟨2, ![1, 1, 0, 1]⟩,
    ⟨1, ![1, 1, 1, 0]⟩,
    ⟨1, ![1, 1, 1, 1]⟩,
    ⟨-1, ![1, 1, 2, 0]⟩,
    ⟨-1, ![1, 1, 2, 1]⟩,
    ⟨1, ![1, 2, 0, 0]⟩,
    ⟨1, ![1, 2, 0, 1]⟩,
    ⟨-1, ![1, 2, 1, 0]⟩,
    ⟨-1, ![1, 2, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 1, 0]⟩,
    ⟨-1, ![2, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 2, 0]⟩,
    ⟨-2, ![2, 0, 2, 1]⟩,
    ⟨1, ![2, 1, 0, 1]⟩,
    ⟨1, ![2, 1, 1, 0]⟩,
    ⟨-1, ![2, 1, 1, 1]⟩,
    ⟨1, ![2, 1, 2, 1]⟩]

private def quotient87 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨1, ![0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 1]⟩]

private theorem divisor87_pos : PositiveOnBudget (FourSectionData.axes 28) divisor87 :=
  SectionFactorBudget.positive_factor _ (FourSectionData.terms 28) _ quotient87
    (fun U => NineMaximizers.evaluate_pos_table U 28) (by decide +kernel) (by decide +kernel)

private def divisor88 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨2, ![0, 0, 1, 0]⟩,
    ⟨2, ![0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0]⟩,
    ⟨1, ![0, 0, 2, 1]⟩,
    ⟨2, ![0, 1, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 1]⟩,
    ⟨2, ![0, 1, 1, 0]⟩,
    ⟨2, ![0, 1, 1, 1]⟩,
    ⟨1, ![0, 2, 0, 0]⟩,
    ⟨1, ![0, 2, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 1]⟩,
    ⟨2, ![1, 0, 1, 0]⟩,
    ⟨2, ![1, 0, 1, 1]⟩,
    ⟨1, ![1, 0, 2, 0]⟩,
    ⟨1, ![1, 0, 2, 1]⟩,
    ⟨2, ![1, 1, 0, 0]⟩,
    ⟨2, ![1, 1, 0, 1]⟩,
    ⟨1, ![1, 1, 1, 0]⟩,
    ⟨1, ![1, 1, 1, 1]⟩,
    ⟨-1, ![1, 1, 2, 0]⟩,
    ⟨-1, ![1, 1, 2, 1]⟩,
    ⟨1, ![1, 2, 0, 0]⟩,
    ⟨1, ![1, 2, 0, 1]⟩,
    ⟨-1, ![1, 2, 1, 0]⟩,
    ⟨-1, ![1, 2, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 1, 0]⟩,
    ⟨-1, ![2, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 2, 0]⟩,
    ⟨-2, ![2, 0, 2, 1]⟩,
    ⟨1, ![2, 1, 0, 1]⟩,
    ⟨1, ![2, 1, 1, 0]⟩,
    ⟨-1, ![2, 1, 1, 1]⟩,
    ⟨1, ![2, 1, 2, 1]⟩]

private def quotient88 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨1, ![0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 1]⟩]

private theorem divisor88_pos : PositiveOnBudget (FourSectionData.axes 28) divisor88 :=
  SectionFactorBudget.positive_factor _ (FourSectionData.terms 28) _ quotient88
    (fun U => NineMaximizers.evaluate_pos_table U 28) (by decide +kernel) (by decide +kernel)

private theorem powers_at_literal (a b c d e : ℕ) :
    let p : Fin 5 → ℕ :=
      Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons e (Fin.elim0 : Fin 0 → ℕ)))))
    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d ∧ p 4 = e := ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem axes_row : ∀ i : Fin 5, axes 37 i = (![0,3,4,9,10] : Fin 5 → Fin 13) i := by
  decide +kernel

private theorem scalar_budget (U : Unitary4) (x : Fin 5 → ℝ)
    (h : (∑ i, x i*ordinaryCost (weight U) (axes 37 i)) < -expectation (weight U) exceptional) :
    x 0*ordinaryCost (weight U) 0+x 1*ordinaryCost (weight U) 3+
      x 2*ordinaryCost (weight U) 4+x 3*ordinaryCost (weight U) 9+
      x 4*ordinaryCost (weight U) 10 < -expectation (weight U) exceptional := by
  simp only [Fin.sum_univ_five, axes_row] at h
  exact h

private def table2 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 0]⟩,
    ⟨-1, ![0, 1, 1, 1, 0]⟩]

private def costMap37_2 : Fin 3 ↪ Fin 5 := ⟨![3, 1, 2], by decide +kernel⟩

private def generator2 : Expr 5 := crossed costMap37_2

private theorem generator2_value (x : Fin 5 → ℝ) :
    value x table2 = generator2.value x :=
  SectionExpression.value_eq_of_check 1 (.table table2) generator2 (by decide +kernel) x

private def table6 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨2, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨2, ![0, 0, 1, 0, 0]⟩,
    ⟨2, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 0, 2, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 1, 0]⟩,
    ⟨4, ![0, 1, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 1, 0]⟩,
    ⟨-1, ![0, 1, 1, 2, 0]⟩,
    ⟨2, ![0, 1, 2, 0, 0]⟩,
    ⟨-1, ![0, 1, 2, 1, 0]⟩,
    ⟨1, ![0, 2, 0, 0, 0]⟩,
    ⟨2, ![0, 2, 1, 0, 0]⟩,
    ⟨-1, ![0, 2, 1, 1, 0]⟩,
    ⟨1, ![0, 2, 2, 0, 0]⟩,
    ⟨-1, ![0, 2, 2, 1, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨2, ![1, 0, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 0, 2, 0]⟩,
    ⟨2, ![1, 0, 1, 0, 0]⟩,
    ⟨1, ![1, 0, 1, 1, 0]⟩,
    ⟨-1, ![1, 0, 1, 2, 0]⟩,
    ⟨1, ![1, 0, 2, 0, 0]⟩,
    ⟨-1, ![1, 0, 2, 1, 0]⟩,
    ⟨2, ![1, 1, 0, 0, 0]⟩,
    ⟨1, ![1, 1, 0, 1, 0]⟩,
    ⟨-1, ![1, 1, 0, 2, 0]⟩,
    ⟨3, ![1, 1, 1, 0, 0]⟩,
    ⟨1, ![1, 1, 1, 2, 0]⟩,
    ⟨1, ![1, 1, 2, 0, 0]⟩,
    ⟨-1, ![1, 1, 2, 1, 0]⟩,
    ⟨1, ![1, 2, 0, 0, 0]⟩,
    ⟨-1, ![1, 2, 0, 1, 0]⟩,
    ⟨1, ![1, 2, 1, 0, 0]⟩,
    ⟨-1, ![1, 2, 1, 1, 0]⟩,
    ⟨1, ![2, 0, 0, 1, 0]⟩,
    ⟨1, ![2, 0, 0, 2, 0]⟩,
    ⟨1, ![2, 0, 1, 1, 0]⟩,
    ⟨1, ![2, 1, 0, 1, 0]⟩,
    ⟨1, ![2, 1, 1, 1, 0]⟩,
    ⟨-1, ![2, 1, 1, 2, 0]⟩]

private def faceMap37_6 : Fin 4 → Fin 5 := ![0, 1, 2, 3]

private def generator6 : Expr 5 := .table (liftTable faceMap37_6 divisor6)

private theorem generator6_value (x : Fin 5 → ℝ) :
    value x table6 = generator6.value x :=
  SectionExpression.value_eq_of_check 2 (.table table6) generator6 (by decide +kernel) x

private def table7 : List (Term 5) := [⟨1, ![0, 2, 0, 0, 0]⟩,
    ⟨-2, ![1, 1, 0, 0, 0]⟩,
    ⟨1, ![2, 0, 0, 0, 0]⟩]

private def generator7 : Expr 5 := differenceSquare 0 1 (1) (1)

private theorem generator7_value (x : Fin 5 → ℝ) :
    value x table7 = generator7.value x :=
  SectionExpression.value_eq_of_check 2 (.table table7) generator7 (by decide +kernel) x

private def table8 : List (Term 5) := [⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨-2, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 0, 2, 0, 0]⟩]

private def generator8 : Expr 5 := differenceSquare 2 3 (1) (1)

private theorem generator8_value (x : Fin 5 → ℝ) :
    value x table8 = generator8.value x :=
  SectionExpression.value_eq_of_check 2 (.table table8) generator8 (by decide +kernel) x

private def table9 : List (Term 5) := [⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨-1, ![1, 1, 0, 1, 0]⟩]

private def costMap37_9 : Fin 3 ↪ Fin 5 := ⟨![0, 1, 3], by decide +kernel⟩

private def generator9 : Expr 5 := dcf costMap37_9

private theorem generator9_value (x : Fin 5 → ℝ) :
    value x table9 = generator9.value x :=
  SectionExpression.value_eq_of_check 1 (.table table9) generator9 (by decide +kernel) x

private def table10 : List (Term 5) := [⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨-1, ![1, 0, 1, 1, 0]⟩]

private def costMap37_10 : Fin 3 ↪ Fin 5 := ⟨![0, 2, 3], by decide +kernel⟩

private def generator10 : Expr 5 := dcf costMap37_10

private theorem generator10_value (x : Fin 5 → ℝ) :
    value x table10 = generator10.value x :=
  SectionExpression.value_eq_of_check 1 (.table table10) generator10 (by decide +kernel) x

private def table15 : List (Term 5) := [⟨1, ![0, 0, 2, 0, 0]⟩,
    ⟨-2, ![1, 0, 1, 0, 0]⟩,
    ⟨1, ![2, 0, 0, 0, 0]⟩]

private def generator15 : Expr 5 := differenceSquare 0 2 (1) (1)

private theorem generator15_value (x : Fin 5 → ℝ) :
    value x table15 = generator15.value x :=
  SectionExpression.value_eq_of_check 2 (.table table15) generator15 (by decide +kernel) x

private def table17 : List (Term 5) := [⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨-2, ![0, 1, 0, 1, 0]⟩,
    ⟨1, ![0, 2, 0, 0, 0]⟩]

private def generator17 : Expr 5 := differenceSquare 1 3 (1) (1)

private theorem generator17_value (x : Fin 5 → ℝ) :
    value x table17 = generator17.value x :=
  SectionExpression.value_eq_of_check 2 (.table table17) generator17 (by decide +kernel) x

private def table82 : List (Term 5) := [⟨1, ![0, 0, 2, 0, 0]⟩,
    ⟨-2, ![0, 1, 1, 0, 0]⟩,
    ⟨1, ![0, 2, 0, 0, 0]⟩]

private def generator82 : Expr 5 := differenceSquare 1 2 (1) (1)

private theorem generator82_value (x : Fin 5 → ℝ) :
    value x table82 = generator82.value x :=
  SectionExpression.value_eq_of_check 2 (.table table82) generator82 (by decide +kernel) x

private def table83 : List (Term 5) := [⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨-1, ![1, 0, 1, 1, 0]⟩,
    ⟨-1, ![1, 1, 0, 1, 0]⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem scalar83_value (x : Fin 5 → ℝ) :
    value x table83 = FiveChamberCosts.joint (x 0) (FiveFractionalBudget.singletonTotal 2 (x 1) (x 2)) (x 3) := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal, FiveChamberCosts.crossed,
    FiveChamberCosts.joint, FiveFractionalBudget.fractional,
    FiveFractionalBudget.cleared, Matrix.cons_val_zero', Matrix.cons_val_succ']
  ring

private def generator83 : Expr 5 := .table table83

private def table84 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 0]⟩,
    ⟨-1, ![0, 1, 1, 1, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 1, 0, 0, 0]⟩,
    ⟨-1, ![1, 1, 0, 1, 0]⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem scalar84_value (x : Fin 5 → ℝ) :
    value x table84 = FiveChamberCosts.crossed (x 3) (x 1) (x 2+x 0) := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal, FiveChamberCosts.crossed,
    FiveChamberCosts.joint, FiveFractionalBudget.fractional,
    FiveFractionalBudget.cleared, Matrix.cons_val_zero', Matrix.cons_val_succ']
  ring

private def generator84 : Expr 5 := .table table84

private def table85 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 0]⟩,
    ⟨-1, ![0, 1, 1, 1, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 1, 0, 0]⟩,
    ⟨-1, ![1, 0, 1, 1, 0]⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem scalar85_value (x : Fin 5 → ℝ) :
    value x table85 = FiveChamberCosts.crossed (x 3) (x 2) (x 1+x 0) := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal, FiveChamberCosts.crossed,
    FiveChamberCosts.joint, FiveFractionalBudget.fractional,
    FiveFractionalBudget.cleared, Matrix.cons_val_zero', Matrix.cons_val_succ']
  ring

private def generator85 : Expr 5 := .table table85

private def table86 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 0, 1, 0]⟩,
    ⟨-2, ![2, 0, 0, 1, 1]⟩]

private def faceMap37_86 : Fin 3 → Fin 5 := ![0, 3, 4]

private def generator86 : Expr 5 := .table (liftTable faceMap37_86 divisor86)

private theorem generator86_value (x : Fin 5 → ℝ) :
    value x table86 = generator86.value x :=
  SectionExpression.value_eq_of_check 2 (.table table86) generator86 (by decide +kernel) x

private def table87 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨2, ![0, 0, 0, 1, 0]⟩,
    ⟨2, ![0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨1, ![0, 0, 0, 2, 1]⟩,
    ⟨2, ![0, 1, 0, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 0, 1]⟩,
    ⟨2, ![0, 1, 0, 1, 0]⟩,
    ⟨2, ![0, 1, 0, 1, 1]⟩,
    ⟨1, ![0, 2, 0, 0, 0]⟩,
    ⟨1, ![0, 2, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 1]⟩,
    ⟨2, ![1, 0, 0, 1, 0]⟩,
    ⟨2, ![1, 0, 0, 1, 1]⟩,
    ⟨1, ![1, 0, 0, 2, 0]⟩,
    ⟨1, ![1, 0, 0, 2, 1]⟩,
    ⟨2, ![1, 1, 0, 0, 0]⟩,
    ⟨2, ![1, 1, 0, 0, 1]⟩,
    ⟨1, ![1, 1, 0, 1, 0]⟩,
    ⟨1, ![1, 1, 0, 1, 1]⟩,
    ⟨-1, ![1, 1, 0, 2, 0]⟩,
    ⟨-1, ![1, 1, 0, 2, 1]⟩,
    ⟨1, ![1, 2, 0, 0, 0]⟩,
    ⟨1, ![1, 2, 0, 0, 1]⟩,
    ⟨-1, ![1, 2, 0, 1, 0]⟩,
    ⟨-1, ![1, 2, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 0, 1, 0]⟩,
    ⟨-1, ![2, 0, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 2, 0]⟩,
    ⟨-2, ![2, 0, 0, 2, 1]⟩,
    ⟨1, ![2, 1, 0, 0, 1]⟩,
    ⟨1, ![2, 1, 0, 1, 0]⟩,
    ⟨-1, ![2, 1, 0, 1, 1]⟩,
    ⟨1, ![2, 1, 0, 2, 1]⟩]

private def faceMap37_87 : Fin 4 → Fin 5 := ![0, 1, 3, 4]

private def generator87 : Expr 5 := .table (liftTable faceMap37_87 divisor87)

private theorem generator87_value (x : Fin 5 → ℝ) :
    value x table87 = generator87.value x :=
  SectionExpression.value_eq_of_check 2 (.table table87) generator87 (by decide +kernel) x

private def table88 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨2, ![0, 0, 0, 1, 0]⟩,
    ⟨2, ![0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨1, ![0, 0, 0, 2, 1]⟩,
    ⟨2, ![0, 0, 1, 0, 0]⟩,
    ⟨2, ![0, 0, 1, 0, 1]⟩,
    ⟨2, ![0, 0, 1, 1, 0]⟩,
    ⟨2, ![0, 0, 1, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0, 0]⟩,
    ⟨1, ![0, 0, 2, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 1]⟩,
    ⟨2, ![1, 0, 0, 1, 0]⟩,
    ⟨2, ![1, 0, 0, 1, 1]⟩,
    ⟨1, ![1, 0, 0, 2, 0]⟩,
    ⟨1, ![1, 0, 0, 2, 1]⟩,
    ⟨2, ![1, 0, 1, 0, 0]⟩,
    ⟨2, ![1, 0, 1, 0, 1]⟩,
    ⟨1, ![1, 0, 1, 1, 0]⟩,
    ⟨1, ![1, 0, 1, 1, 1]⟩,
    ⟨-1, ![1, 0, 1, 2, 0]⟩,
    ⟨-1, ![1, 0, 1, 2, 1]⟩,
    ⟨1, ![1, 0, 2, 0, 0]⟩,
    ⟨1, ![1, 0, 2, 0, 1]⟩,
    ⟨-1, ![1, 0, 2, 1, 0]⟩,
    ⟨-1, ![1, 0, 2, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 0, 1, 0]⟩,
    ⟨-1, ![2, 0, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 2, 0]⟩,
    ⟨-2, ![2, 0, 0, 2, 1]⟩,
    ⟨1, ![2, 0, 1, 0, 1]⟩,
    ⟨1, ![2, 0, 1, 1, 0]⟩,
    ⟨-1, ![2, 0, 1, 1, 1]⟩,
    ⟨1, ![2, 0, 1, 2, 1]⟩]

private def faceMap37_88 : Fin 4 → Fin 5 := ![0, 2, 3, 4]

private def generator88 : Expr 5 := .table (liftTable faceMap37_88 divisor88)

private theorem generator88_value (x : Fin 5 → ℝ) :
    value x table88 = generator88.value x :=
  SectionExpression.value_eq_of_check 2 (.table table88) generator88 (by decide +kernel) x

private def table89 : List (Term 5) := [⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨-2, ![1, 0, 0, 1, 0]⟩,
    ⟨1, ![2, 0, 0, 0, 0]⟩]

private def generator89 : Expr 5 := differenceSquare 0 3 (1) (1)

private theorem generator89_value (x : Fin 5 → ℝ) :
    value x table89 = generator89.value x :=
  SectionExpression.value_eq_of_check 2 (.table table89) generator89 (by decide +kernel) x

private def table90 : List (Term 5) := [⟨3, ![0, 0, 0, 2, 0]⟩,
    ⟨3, ![0, 0, 0, 2, 1]⟩,
    ⟨2, ![0, 0, 0, 3, 0]⟩,
    ⟨2, ![0, 0, 0, 3, 1]⟩,
    ⟨18, ![0, 1, 0, 1, 0]⟩,
    ⟨18, ![0, 1, 0, 1, 1]⟩,
    ⟨12, ![0, 1, 0, 2, 0]⟩,
    ⟨12, ![0, 1, 0, 2, 1]⟩,
    ⟨27, ![0, 2, 0, 0, 0]⟩,
    ⟨27, ![0, 2, 0, 0, 1]⟩,
    ⟨18, ![0, 2, 0, 1, 0]⟩,
    ⟨18, ![0, 2, 0, 1, 1]⟩,
    ⟨3, ![1, 0, 0, 2, 0]⟩,
    ⟨-2, ![1, 0, 0, 3, 1]⟩,
    ⟨18, ![1, 1, 0, 1, 0]⟩,
    ⟨-6, ![1, 1, 0, 2, 0]⟩,
    ⟨-15, ![1, 1, 0, 2, 1]⟩,
    ⟨-2, ![1, 1, 0, 3, 0]⟩,
    ⟨27, ![1, 2, 0, 0, 0]⟩,
    ⟨-18, ![1, 2, 0, 1, 0]⟩,
    ⟨-27, ![1, 2, 0, 1, 1]⟩,
    ⟨-6, ![1, 2, 0, 2, 0]⟩,
    ⟨-6, ![2, 1, 0, 2, 0]⟩,
    ⟨-18, ![2, 2, 0, 1, 0]⟩,
    ⟨3, ![2, 2, 0, 2, 0]⟩,
    ⟨3, ![3, 2, 0, 2, 0]⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem scalar90_value (x : Fin 5 → ℝ) :
    value x table90 = FiveFractionalBudget.fractional false (x 0)
      (FiveFractionalBudget.singletonTotal 0 (x 1) (x 2)) (x 3) (x 4) 1 3 := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal, FiveChamberCosts.crossed,
    FiveChamberCosts.joint, FiveFractionalBudget.fractional,
    FiveFractionalBudget.cleared, Matrix.cons_val_zero', Matrix.cons_val_succ']
  ring

private def generator90 : Expr 5 := .table table90

private def table91 : List (Term 5) := [⟨12, ![0, 0, 0, 2, 0]⟩,
    ⟨12, ![0, 0, 0, 2, 1]⟩,
    ⟨4, ![0, 0, 0, 3, 0]⟩,
    ⟨4, ![0, 0, 0, 3, 1]⟩,
    ⟨36, ![0, 1, 0, 1, 0]⟩,
    ⟨36, ![0, 1, 0, 1, 1]⟩,
    ⟨12, ![0, 1, 0, 2, 0]⟩,
    ⟨12, ![0, 1, 0, 2, 1]⟩,
    ⟨27, ![0, 2, 0, 0, 0]⟩,
    ⟨27, ![0, 2, 0, 0, 1]⟩,
    ⟨9, ![0, 2, 0, 1, 0]⟩,
    ⟨9, ![0, 2, 0, 1, 1]⟩,
    ⟨12, ![1, 0, 0, 2, 0]⟩,
    ⟨12, ![1, 0, 0, 2, 1]⟩,
    ⟨4, ![1, 0, 0, 3, 0]⟩,
    ⟨4, ![1, 0, 0, 3, 1]⟩,
    ⟨36, ![1, 1, 0, 1, 0]⟩,
    ⟨36, ![1, 1, 0, 1, 1]⟩,
    ⟨-12, ![1, 1, 0, 2, 0]⟩,
    ⟨-4, ![1, 1, 0, 3, 0]⟩,
    ⟨27, ![1, 2, 0, 0, 0]⟩,
    ⟨27, ![1, 2, 0, 0, 1]⟩,
    ⟨-27, ![1, 2, 0, 1, 0]⟩,
    ⟨-9, ![1, 2, 0, 1, 1]⟩,
    ⟨-6, ![1, 2, 0, 2, 0]⟩,
    ⟨12, ![2, 0, 0, 2, 1]⟩,
    ⟨4, ![2, 0, 0, 3, 0]⟩,
    ⟨-8, ![2, 0, 0, 3, 1]⟩,
    ⟨36, ![2, 1, 0, 1, 1]⟩,
    ⟨-12, ![2, 1, 0, 2, 0]⟩,
    ⟨-36, ![2, 1, 0, 2, 1]⟩,
    ⟨-4, ![2, 1, 0, 3, 0]⟩,
    ⟨27, ![2, 2, 0, 0, 1]⟩,
    ⟨-27, ![2, 2, 0, 1, 0]⟩,
    ⟨-36, ![2, 2, 0, 1, 1]⟩,
    ⟨6, ![2, 2, 0, 2, 0]⟩,
    ⟨-12, ![3, 1, 0, 2, 1]⟩,
    ⟨-4, ![3, 1, 0, 3, 0]⟩,
    ⟨-18, ![3, 2, 0, 1, 1]⟩,
    ⟨6, ![3, 2, 0, 2, 0]⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem scalar91_value (x : Fin 5 → ℝ) :
    value x table91 = FiveFractionalBudget.fractional true (x 0)
      (FiveFractionalBudget.singletonTotal 0 (x 1) (x 2)) (x 3) (x 4) 2 3 := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal, FiveChamberCosts.crossed,
    FiveChamberCosts.joint, FiveFractionalBudget.fractional,
    FiveFractionalBudget.cleared, Matrix.cons_val_zero', Matrix.cons_val_succ']
  ring

private def generator91 : Expr 5 := .table table91

private def table92 : List (Term 5) := [⟨3, ![0, 0, 0, 2, 0]⟩,
    ⟨3, ![0, 0, 0, 2, 1]⟩,
    ⟨2, ![0, 0, 0, 3, 0]⟩,
    ⟨2, ![0, 0, 0, 3, 1]⟩,
    ⟨18, ![0, 0, 1, 1, 0]⟩,
    ⟨18, ![0, 0, 1, 1, 1]⟩,
    ⟨12, ![0, 0, 1, 2, 0]⟩,
    ⟨12, ![0, 0, 1, 2, 1]⟩,
    ⟨27, ![0, 0, 2, 0, 0]⟩,
    ⟨27, ![0, 0, 2, 0, 1]⟩,
    ⟨18, ![0, 0, 2, 1, 0]⟩,
    ⟨18, ![0, 0, 2, 1, 1]⟩,
    ⟨3, ![1, 0, 0, 2, 0]⟩,
    ⟨-2, ![1, 0, 0, 3, 1]⟩,
    ⟨18, ![1, 0, 1, 1, 0]⟩,
    ⟨-6, ![1, 0, 1, 2, 0]⟩,
    ⟨-15, ![1, 0, 1, 2, 1]⟩,
    ⟨-2, ![1, 0, 1, 3, 0]⟩,
    ⟨27, ![1, 0, 2, 0, 0]⟩,
    ⟨-18, ![1, 0, 2, 1, 0]⟩,
    ⟨-27, ![1, 0, 2, 1, 1]⟩,
    ⟨-6, ![1, 0, 2, 2, 0]⟩,
    ⟨-6, ![2, 0, 1, 2, 0]⟩,
    ⟨-18, ![2, 0, 2, 1, 0]⟩,
    ⟨3, ![2, 0, 2, 2, 0]⟩,
    ⟨3, ![3, 0, 2, 2, 0]⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem scalar92_value (x : Fin 5 → ℝ) :
    value x table92 = FiveFractionalBudget.fractional false (x 0)
      (FiveFractionalBudget.singletonTotal 1 (x 1) (x 2)) (x 3) (x 4) 1 3 := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal, FiveChamberCosts.crossed,
    FiveChamberCosts.joint, FiveFractionalBudget.fractional,
    FiveFractionalBudget.cleared, Matrix.cons_val_zero', Matrix.cons_val_succ']
  ring

private def generator92 : Expr 5 := .table table92

private def table93 : List (Term 5) := [⟨12, ![0, 0, 0, 2, 0]⟩,
    ⟨12, ![0, 0, 0, 2, 1]⟩,
    ⟨4, ![0, 0, 0, 3, 0]⟩,
    ⟨4, ![0, 0, 0, 3, 1]⟩,
    ⟨36, ![0, 0, 1, 1, 0]⟩,
    ⟨36, ![0, 0, 1, 1, 1]⟩,
    ⟨12, ![0, 0, 1, 2, 0]⟩,
    ⟨12, ![0, 0, 1, 2, 1]⟩,
    ⟨27, ![0, 0, 2, 0, 0]⟩,
    ⟨27, ![0, 0, 2, 0, 1]⟩,
    ⟨9, ![0, 0, 2, 1, 0]⟩,
    ⟨9, ![0, 0, 2, 1, 1]⟩,
    ⟨12, ![1, 0, 0, 2, 0]⟩,
    ⟨12, ![1, 0, 0, 2, 1]⟩,
    ⟨4, ![1, 0, 0, 3, 0]⟩,
    ⟨4, ![1, 0, 0, 3, 1]⟩,
    ⟨36, ![1, 0, 1, 1, 0]⟩,
    ⟨36, ![1, 0, 1, 1, 1]⟩,
    ⟨-12, ![1, 0, 1, 2, 0]⟩,
    ⟨-4, ![1, 0, 1, 3, 0]⟩,
    ⟨27, ![1, 0, 2, 0, 0]⟩,
    ⟨27, ![1, 0, 2, 0, 1]⟩,
    ⟨-27, ![1, 0, 2, 1, 0]⟩,
    ⟨-9, ![1, 0, 2, 1, 1]⟩,
    ⟨-6, ![1, 0, 2, 2, 0]⟩,
    ⟨12, ![2, 0, 0, 2, 1]⟩,
    ⟨4, ![2, 0, 0, 3, 0]⟩,
    ⟨-8, ![2, 0, 0, 3, 1]⟩,
    ⟨36, ![2, 0, 1, 1, 1]⟩,
    ⟨-12, ![2, 0, 1, 2, 0]⟩,
    ⟨-36, ![2, 0, 1, 2, 1]⟩,
    ⟨-4, ![2, 0, 1, 3, 0]⟩,
    ⟨27, ![2, 0, 2, 0, 1]⟩,
    ⟨-27, ![2, 0, 2, 1, 0]⟩,
    ⟨-36, ![2, 0, 2, 1, 1]⟩,
    ⟨6, ![2, 0, 2, 2, 0]⟩,
    ⟨-12, ![3, 0, 1, 2, 1]⟩,
    ⟨-4, ![3, 0, 1, 3, 0]⟩,
    ⟨-18, ![3, 0, 2, 1, 1]⟩,
    ⟨6, ![3, 0, 2, 2, 0]⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem scalar93_value (x : Fin 5 → ℝ) :
    value x table93 = FiveFractionalBudget.fractional true (x 0)
      (FiveFractionalBudget.singletonTotal 1 (x 1) (x 2)) (x 3) (x 4) 2 3 := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal, FiveChamberCosts.crossed,
    FiveChamberCosts.joint, FiveFractionalBudget.fractional,
    FiveFractionalBudget.cleared, Matrix.cons_val_zero', Matrix.cons_val_succ']
  ring

private def generator93 : Expr 5 := .table table93

private def table94 : List (Term 5) := [⟨2, ![0, 0, 0, 2, 0]⟩,
    ⟨2, ![0, 0, 0, 2, 1]⟩,
    ⟨1, ![0, 0, 0, 3, 0]⟩,
    ⟨1, ![0, 0, 0, 3, 1]⟩,
    ⟨8, ![0, 0, 1, 1, 0]⟩,
    ⟨8, ![0, 0, 1, 1, 1]⟩,
    ⟨4, ![0, 0, 1, 2, 0]⟩,
    ⟨4, ![0, 0, 1, 2, 1]⟩,
    ⟨8, ![0, 0, 2, 0, 0]⟩,
    ⟨8, ![0, 0, 2, 0, 1]⟩,
    ⟨4, ![0, 0, 2, 1, 0]⟩,
    ⟨4, ![0, 0, 2, 1, 1]⟩,
    ⟨8, ![0, 1, 0, 1, 0]⟩,
    ⟨8, ![0, 1, 0, 1, 1]⟩,
    ⟨4, ![0, 1, 0, 2, 0]⟩,
    ⟨4, ![0, 1, 0, 2, 1]⟩,
    ⟨16, ![0, 1, 1, 0, 0]⟩,
    ⟨16, ![0, 1, 1, 0, 1]⟩,
    ⟨8, ![0, 1, 1, 1, 0]⟩,
    ⟨8, ![0, 1, 1, 1, 1]⟩,
    ⟨8, ![0, 2, 0, 0, 0]⟩,
    ⟨8, ![0, 2, 0, 0, 1]⟩,
    ⟨4, ![0, 2, 0, 1, 0]⟩,
    ⟨4, ![0, 2, 0, 1, 1]⟩,
    ⟨2, ![1, 0, 0, 2, 0]⟩,
    ⟨-1, ![1, 0, 0, 3, 1]⟩,
    ⟨8, ![1, 0, 1, 1, 0]⟩,
    ⟨-4, ![1, 0, 1, 2, 0]⟩,
    ⟨-6, ![1, 0, 1, 2, 1]⟩,
    ⟨-1, ![1, 0, 1, 3, 0]⟩,
    ⟨8, ![1, 0, 2, 0, 0]⟩,
    ⟨-8, ![1, 0, 2, 1, 0]⟩,
    ⟨-8, ![1, 0, 2, 1, 1]⟩,
    ⟨-2, ![1, 0, 2, 2, 0]⟩,
    ⟨8, ![1, 1, 0, 1, 0]⟩,
    ⟨-4, ![1, 1, 0, 2, 0]⟩,
    ⟨-6, ![1, 1, 0, 2, 1]⟩,
    ⟨-1, ![1, 1, 0, 3, 0]⟩,
    ⟨16, ![1, 1, 1, 0, 0]⟩,
    ⟨-16, ![1, 1, 1, 1, 0]⟩,
    ⟨-16, ![1, 1, 1, 1, 1]⟩,
    ⟨-4, ![1, 1, 1, 2, 0]⟩,
    ⟨8, ![1, 2, 0, 0, 0]⟩,
    ⟨-8, ![1, 2, 0, 1, 0]⟩,
    ⟨-8, ![1, 2, 0, 1, 1]⟩,
    ⟨-2, ![1, 2, 0, 2, 0]⟩,
    ⟨-4, ![2, 0, 1, 2, 0]⟩,
    ⟨-8, ![2, 0, 2, 1, 0]⟩,
    ⟨2, ![2, 0, 2, 2, 0]⟩,
    ⟨-4, ![2, 1, 0, 2, 0]⟩,
    ⟨-16, ![2, 1, 1, 1, 0]⟩,
    ⟨4, ![2, 1, 1, 2, 0]⟩,
    ⟨-8, ![2, 2, 0, 1, 0]⟩,
    ⟨2, ![2, 2, 0, 2, 0]⟩,
    ⟨2, ![3, 0, 2, 2, 0]⟩,
    ⟨4, ![3, 1, 1, 2, 0]⟩,
    ⟨2, ![3, 2, 0, 2, 0]⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem scalar94_value (x : Fin 5 → ℝ) :
    value x table94 = FiveFractionalBudget.fractional false (x 0)
      (FiveFractionalBudget.singletonTotal 2 (x 1) (x 2)) (x 3) (x 4) 1 2 := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal, FiveChamberCosts.crossed,
    FiveChamberCosts.joint, FiveFractionalBudget.fractional,
    FiveFractionalBudget.cleared, Matrix.cons_val_zero', Matrix.cons_val_succ']
  ring

private def generator94 : Expr 5 := .table table94

private def table95 : List (Term 5) := [⟨12, ![0, 0, 0, 2, 0]⟩,
    ⟨12, ![0, 0, 0, 2, 1]⟩,
    ⟨4, ![0, 0, 0, 3, 0]⟩,
    ⟨4, ![0, 0, 0, 3, 1]⟩,
    ⟨36, ![0, 0, 1, 1, 0]⟩,
    ⟨36, ![0, 0, 1, 1, 1]⟩,
    ⟨12, ![0, 0, 1, 2, 0]⟩,
    ⟨12, ![0, 0, 1, 2, 1]⟩,
    ⟨27, ![0, 0, 2, 0, 0]⟩,
    ⟨27, ![0, 0, 2, 0, 1]⟩,
    ⟨9, ![0, 0, 2, 1, 0]⟩,
    ⟨9, ![0, 0, 2, 1, 1]⟩,
    ⟨36, ![0, 1, 0, 1, 0]⟩,
    ⟨36, ![0, 1, 0, 1, 1]⟩,
    ⟨12, ![0, 1, 0, 2, 0]⟩,
    ⟨12, ![0, 1, 0, 2, 1]⟩,
    ⟨54, ![0, 1, 1, 0, 0]⟩,
    ⟨54, ![0, 1, 1, 0, 1]⟩,
    ⟨18, ![0, 1, 1, 1, 0]⟩,
    ⟨18, ![0, 1, 1, 1, 1]⟩,
    ⟨27, ![0, 2, 0, 0, 0]⟩,
    ⟨27, ![0, 2, 0, 0, 1]⟩,
    ⟨9, ![0, 2, 0, 1, 0]⟩,
    ⟨9, ![0, 2, 0, 1, 1]⟩,
    ⟨12, ![1, 0, 0, 2, 0]⟩,
    ⟨12, ![1, 0, 0, 2, 1]⟩,
    ⟨4, ![1, 0, 0, 3, 0]⟩,
    ⟨4, ![1, 0, 0, 3, 1]⟩,
    ⟨36, ![1, 0, 1, 1, 0]⟩,
    ⟨36, ![1, 0, 1, 1, 1]⟩,
    ⟨-12, ![1, 0, 1, 2, 0]⟩,
    ⟨-4, ![1, 0, 1, 3, 0]⟩,
    ⟨27, ![1, 0, 2, 0, 0]⟩,
    ⟨27, ![1, 0, 2, 0, 1]⟩,
    ⟨-27, ![1, 0, 2, 1, 0]⟩,
    ⟨-9, ![1, 0, 2, 1, 1]⟩,
    ⟨-6, ![1, 0, 2, 2, 0]⟩,
    ⟨36, ![1, 1, 0, 1, 0]⟩,
    ⟨36, ![1, 1, 0, 1, 1]⟩,
    ⟨-12, ![1, 1, 0, 2, 0]⟩,
    ⟨-4, ![1, 1, 0, 3, 0]⟩,
    ⟨54, ![1, 1, 1, 0, 0]⟩,
    ⟨54, ![1, 1, 1, 0, 1]⟩,
    ⟨-54, ![1, 1, 1, 1, 0]⟩,
    ⟨-18, ![1, 1, 1, 1, 1]⟩,
    ⟨-12, ![1, 1, 1, 2, 0]⟩,
    ⟨27, ![1, 2, 0, 0, 0]⟩,
    ⟨27, ![1, 2, 0, 0, 1]⟩,
    ⟨-27, ![1, 2, 0, 1, 0]⟩,
    ⟨-9, ![1, 2, 0, 1, 1]⟩,
    ⟨-6, ![1, 2, 0, 2, 0]⟩,
    ⟨12, ![2, 0, 0, 2, 1]⟩,
    ⟨4, ![2, 0, 0, 3, 0]⟩,
    ⟨-8, ![2, 0, 0, 3, 1]⟩,
    ⟨36, ![2, 0, 1, 1, 1]⟩,
    ⟨-12, ![2, 0, 1, 2, 0]⟩,
    ⟨-36, ![2, 0, 1, 2, 1]⟩,
    ⟨-4, ![2, 0, 1, 3, 0]⟩,
    ⟨27, ![2, 0, 2, 0, 1]⟩,
    ⟨-27, ![2, 0, 2, 1, 0]⟩,
    ⟨-36, ![2, 0, 2, 1, 1]⟩,
    ⟨6, ![2, 0, 2, 2, 0]⟩,
    ⟨36, ![2, 1, 0, 1, 1]⟩,
    ⟨-12, ![2, 1, 0, 2, 0]⟩,
    ⟨-36, ![2, 1, 0, 2, 1]⟩,
    ⟨-4, ![2, 1, 0, 3, 0]⟩,
    ⟨54, ![2, 1, 1, 0, 1]⟩,
    ⟨-54, ![2, 1, 1, 1, 0]⟩,
    ⟨-72, ![2, 1, 1, 1, 1]⟩,
    ⟨12, ![2, 1, 1, 2, 0]⟩,
    ⟨27, ![2, 2, 0, 0, 1]⟩,
    ⟨-27, ![2, 2, 0, 1, 0]⟩,
    ⟨-36, ![2, 2, 0, 1, 1]⟩,
    ⟨6, ![2, 2, 0, 2, 0]⟩,
    ⟨-12, ![3, 0, 1, 2, 1]⟩,
    ⟨-4, ![3, 0, 1, 3, 0]⟩,
    ⟨-18, ![3, 0, 2, 1, 1]⟩,
    ⟨6, ![3, 0, 2, 2, 0]⟩,
    ⟨-12, ![3, 1, 0, 2, 1]⟩,
    ⟨-4, ![3, 1, 0, 3, 0]⟩,
    ⟨-36, ![3, 1, 1, 1, 1]⟩,
    ⟨12, ![3, 1, 1, 2, 0]⟩,
    ⟨-18, ![3, 2, 0, 1, 1]⟩,
    ⟨6, ![3, 2, 0, 2, 0]⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem scalar95_value (x : Fin 5 → ℝ) :
    value x table95 = FiveFractionalBudget.fractional true (x 0)
      (FiveFractionalBudget.singletonTotal 2 (x 1) (x 2)) (x 3) (x 4) 2 3 := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal, FiveChamberCosts.crossed,
    FiveChamberCosts.joint, FiveFractionalBudget.fractional,
    FiveFractionalBudget.cleared, Matrix.cons_val_zero', Matrix.cons_val_succ']
  ring

private def generator95 : Expr 5 := .table table95

private def table96 : List (Term 5) := [⟨2, ![0, 0, 0, 0, 0]⟩,
    ⟨5, ![0, 0, 0, 1, 0]⟩,
    ⟨3, ![0, 0, 0, 2, 0]⟩,
    ⟨4, ![0, 0, 1, 0, 0]⟩,
    ⟨4, ![0, 0, 1, 1, 0]⟩,
    ⟨-1, ![0, 0, 1, 2, 0]⟩,
    ⟨2, ![0, 0, 2, 0, 0]⟩,
    ⟨-1, ![0, 0, 2, 1, 0]⟩,
    ⟨4, ![0, 1, 0, 0, 0]⟩,
    ⟨4, ![0, 1, 0, 1, 0]⟩,
    ⟨-1, ![0, 1, 0, 2, 0]⟩,
    ⟨7, ![0, 1, 1, 0, 0]⟩,
    ⟨2, ![0, 1, 1, 1, 0]⟩,
    ⟨-1, ![0, 1, 1, 2, 0]⟩,
    ⟨3, ![0, 1, 2, 0, 0]⟩,
    ⟨-2, ![0, 1, 2, 1, 0]⟩,
    ⟨2, ![0, 2, 0, 0, 0]⟩,
    ⟨-1, ![0, 2, 0, 1, 0]⟩,
    ⟨3, ![0, 2, 1, 0, 0]⟩,
    ⟨-2, ![0, 2, 1, 1, 0]⟩,
    ⟨1, ![0, 2, 2, 0, 0]⟩,
    ⟨-1, ![0, 2, 2, 1, 0]⟩]

private def generator96 : Expr 5 := replace 0 (constant 1) generator6

private theorem generator96_value (x : Fin 5 → ℝ) :
    value x table96 = generator96.value x :=
  SectionExpression.value_eq_of_check 3 (.table table96) generator96 (by decide +kernel) x

private def table97 : List (Term 5) := [⟨2, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 0, 0]⟩,
    ⟨-1, ![0, 1, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 0]⟩,
    ⟨-1, ![0, 1, 1, 1, 0]⟩]

private def generator97 : Expr 5 := replace 0 (constant 1) generator84

private theorem generator97_value (x : Fin 5 → ℝ) :
    value x table97 = generator97.value x :=
  SectionExpression.value_eq_of_check 2 (.table table97) generator97 (by decide +kernel) x

private def table98 : List (Term 5) := [⟨2, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨2, ![0, 0, 1, 0, 0]⟩,
    ⟨-1, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 0]⟩,
    ⟨-1, ![0, 1, 1, 1, 0]⟩]

private def generator98 : Expr 5 := replace 0 (constant 1) generator85

private theorem generator98_value (x : Fin 5 → ℝ) :
    value x table98 = generator98.value x :=
  SectionExpression.value_eq_of_check 2 (.table table98) generator98 (by decide +kernel) x

private def tables0 : Fin 10 → List (Term 5) := ![table2, table6, table8, table9, table10, table17, table82, table83, table84, table85]
private def strict0 : Fin 10 → Bool := ![true, true, false, false, false, false, false, false, true, true]
private def certificate0 : List (Certificate 5 10) := [
  ⟨[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩],
   []⟩,
  ⟨[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩],
   []⟩,
  ⟨[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩],
   []⟩,
  ⟨[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨2, ![0, 0, 0, 1, 0]⟩,
    ⟨2, ![0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨1, ![0, 0, 0, 2, 1]⟩,
    ⟨2, ![0, 0, 1, 0, 0]⟩,
    ⟨2, ![0, 0, 1, 0, 1]⟩,
    ⟨2, ![0, 0, 1, 1, 0]⟩,
    ⟨2, ![0, 0, 1, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0, 0]⟩,
    ⟨1, ![0, 0, 2, 0, 1]⟩,
    ⟨2, ![0, 1, 0, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 0, 1]⟩,
    ⟨2, ![0, 1, 0, 1, 0]⟩,
    ⟨2, ![0, 1, 0, 1, 1]⟩,
    ⟨4, ![0, 1, 1, 0, 0]⟩,
    ⟨4, ![0, 1, 1, 0, 1]⟩,
    ⟨1, ![0, 1, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 1, 1, 1]⟩,
    ⟨-1, ![0, 1, 1, 2, 0]⟩,
    ⟨-1, ![0, 1, 1, 2, 1]⟩,
    ⟨2, ![0, 1, 2, 0, 0]⟩,
    ⟨2, ![0, 1, 2, 0, 1]⟩,
    ⟨-1, ![0, 1, 2, 1, 0]⟩,
    ⟨-1, ![0, 1, 2, 1, 1]⟩,
    ⟨1, ![0, 2, 0, 0, 0]⟩,
    ⟨1, ![0, 2, 0, 0, 1]⟩,
    ⟨2, ![0, 2, 1, 0, 0]⟩,
    ⟨2, ![0, 2, 1, 0, 1]⟩,
    ⟨-1, ![0, 2, 1, 1, 0]⟩,
    ⟨-1, ![0, 2, 1, 1, 1]⟩,
    ⟨1, ![0, 2, 2, 0, 0]⟩,
    ⟨1, ![0, 2, 2, 0, 1]⟩,
    ⟨-1, ![0, 2, 2, 1, 0]⟩,
    ⟨-1, ![0, 2, 2, 1, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 1]⟩,
    ⟨2, ![1, 0, 0, 1, 0]⟩,
    ⟨2, ![1, 0, 0, 1, 1]⟩,
    ⟨1, ![1, 0, 0, 2, 0]⟩,
    ⟨1, ![1, 0, 0, 2, 1]⟩,
    ⟨2, ![1, 0, 1, 0, 0]⟩,
    ⟨2, ![1, 0, 1, 0, 1]⟩,
    ⟨1, ![1, 0, 1, 1, 0]⟩,
    ⟨1, ![1, 0, 1, 1, 1]⟩,
    ⟨-1, ![1, 0, 1, 2, 0]⟩,
    ⟨-1, ![1, 0, 1, 2, 1]⟩,
    ⟨1, ![1, 0, 2, 0, 0]⟩,
    ⟨1, ![1, 0, 2, 0, 1]⟩,
    ⟨-1, ![1, 0, 2, 1, 0]⟩,
    ⟨-1, ![1, 0, 2, 1, 1]⟩,
    ⟨2, ![1, 1, 0, 0, 0]⟩,
    ⟨2, ![1, 1, 0, 0, 1]⟩,
    ⟨1, ![1, 1, 0, 1, 0]⟩,
    ⟨1, ![1, 1, 0, 1, 1]⟩,
    ⟨-1, ![1, 1, 0, 2, 0]⟩,
    ⟨-1, ![1, 1, 0, 2, 1]⟩,
    ⟨3, ![1, 1, 1, 0, 0]⟩,
    ⟨3, ![1, 1, 1, 0, 1]⟩,
    ⟨1, ![1, 1, 1, 2, 0]⟩,
    ⟨1, ![1, 1, 1, 2, 1]⟩,
    ⟨1, ![1, 1, 2, 0, 0]⟩,
    ⟨1, ![1, 1, 2, 0, 1]⟩,
    ⟨-1, ![1, 1, 2, 1, 0]⟩,
    ⟨-1, ![1, 1, 2, 1, 1]⟩,
    ⟨1, ![1, 2, 0, 0, 0]⟩,
    ⟨1, ![1, 2, 0, 0, 1]⟩,
    ⟨-1, ![1, 2, 0, 1, 0]⟩,
    ⟨-1, ![1, 2, 0, 1, 1]⟩,
    ⟨1, ![1, 2, 1, 0, 0]⟩,
    ⟨1, ![1, 2, 1, 0, 1]⟩,
    ⟨-1, ![1, 2, 1, 1, 0]⟩,
    ⟨-1, ![1, 2, 1, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 0, 1, 0]⟩,
    ⟨-1, ![2, 0, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 2, 0]⟩,
    ⟨-2, ![2, 0, 0, 2, 1]⟩,
    ⟨1, ![2, 0, 1, 0, 1]⟩,
    ⟨1, ![2, 0, 1, 1, 0]⟩,
    ⟨-1, ![2, 0, 1, 1, 1]⟩,
    ⟨1, ![2, 0, 1, 2, 1]⟩,
    ⟨1, ![2, 1, 0, 0, 1]⟩,
    ⟨1, ![2, 1, 0, 1, 0]⟩,
    ⟨-1, ![2, 1, 0, 1, 1]⟩,
    ⟨1, ![2, 1, 0, 2, 1]⟩,
    ⟨1, ![2, 1, 1, 0, 1]⟩,
    ⟨1, ![2, 1, 1, 1, 0]⟩,
    ⟨-1, ![2, 1, 1, 1, 1]⟩,
    ⟨-1, ![2, 1, 1, 2, 0]⟩],
   [⟨831390, ![0, 0, 0, 0, 0]⟩,
    ⟨237540, ![0, 0, 0, 1, 0]⟩,
    ⟨56945, ![0, 0, 1, 1, 0]⟩,
    ⟨7623, ![0, 0, 2, 0, 0]⟩,
    ⟨61825, ![0, 1, 0, 1, 0]⟩,
    ⟨8132, ![0, 1, 1, 0, 0]⟩,
    ⟨6073, ![0, 2, 0, 0, 0]⟩,
    ⟨356310, ![1, 0, 0, 1, 0]⟩,
    ⟨11667, ![1, 0, 1, 0, 0]⟩,
    ⟨7593, ![1, 1, 0, 0, 0]⟩],
   [⟨422115, ![1, 0, 0, 1, 1]⟩,
    ⟨778425, ![1, 0, 0, 2, 1]⟩,
    ⟨11667, ![1, 0, 1, 0, 1]⟩,
    ⟨306348, ![1, 0, 1, 1, 1]⟩,
    ⟨96942, ![1, 0, 1, 2, 1]⟩,
    ⟨17733, ![1, 0, 2, 0, 1]⟩,
    ⟨7593, ![1, 1, 0, 0, 1]⟩,
    ⟨654084, ![1, 1, 0, 1, 1]⟩,
    ⟨37236, ![1, 1, 1, 0, 1]⟩,
    ⟨518629, ![1, 1, 1, 1, 1]⟩,
    ⟨19503, ![1, 2, 0, 0, 1]⟩,
    ⟨124334, ![1, 2, 0, 1, 1]⟩,
    ⟨831390, ![2, 0, 0, 0, 1]⟩,
    ⟨118770, ![2, 0, 0, 1, 1]⟩,
    ⟨356310, ![2, 0, 0, 3, 1]⟩,
    ⟨866391, ![2, 0, 1, 0, 1]⟩,
    ⟨1248662, ![2, 0, 1, 2, 1]⟩,
    ⟨847749, ![2, 1, 0, 0, 1]⟩,
    ⟨1377546, ![2, 1, 0, 2, 1]⟩,
    ⟨875046, ![2, 1, 1, 0, 1]⟩,
    ⟨287616, ![2, 1, 1, 2, 1]⟩,
    ⟨1002483, ![3, 0, 0, 1, 1]⟩,
    ⟨1002483, ![3, 0, 0, 2, 1]⟩,
    ⟨35001, ![3, 0, 1, 0, 1]⟩,
    ⟨792477, ![3, 0, 1, 1, 1]⟩,
    ⟨66197, ![3, 0, 1, 2, 1]⟩,
    ⟨22779, ![3, 1, 0, 0, 1]⟩,
    ⟨865809, ![3, 1, 0, 1, 1]⟩,
    ⟨287973, ![3, 1, 0, 2, 1]⟩,
    ⟨19260, ![3, 1, 1, 0, 1]⟩,
    ⟨813735, ![3, 1, 1, 1, 1]⟩,
    ⟨15741, ![3, 1, 2, 0, 1]⟩,
    ⟨3519, ![3, 2, 1, 0, 1]⟩],
   [⟨⟨2022, ![0, 0, 2, 0, 1]⟩, 0⟩,
    ⟨⟨8132, ![0, 1, 1, 0, 1]⟩, 0⟩,
    ⟨⟨3970, ![0, 2, 0, 0, 1]⟩, 0⟩,
    ⟨⟨171735, ![1, 0, 0, 1, 1]⟩, 0⟩,
    ⟨⟨475080, ![1, 0, 0, 2, 1]⟩, 0⟩,
    ⟨⟨93780, ![1, 0, 1, 1, 1]⟩, 0⟩,
    ⟨⟨31410, ![1, 1, 0, 1, 1]⟩, 0⟩,
    ⟨⟨356310, ![2, 0, 0, 2, 1]⟩, 0⟩,
    ⟨⟨6420, ![2, 1, 0, 0, 1]⟩, 0⟩,
    ⟨⟨145734, ![2, 1, 0, 1, 1]⟩, 0⟩,
    ⟨⟨66447, ![3, 0, 0, 1, 1]⟩, 0⟩,
    ⟨⟨831390, ![0, 0, 0, 0, 0]⟩, 1⟩,
    ⟨⟨831390, ![0, 0, 0, 0, 1]⟩, 1⟩,
    ⟨⟨237540, ![0, 0, 0, 1, 0]⟩, 1⟩,
    ⟨⟨56945, ![0, 0, 1, 1, 0]⟩, 1⟩,
    ⟨⟨7623, ![0, 0, 2, 0, 0]⟩, 1⟩,
    ⟨⟨61825, ![0, 1, 0, 1, 0]⟩, 1⟩,
    ⟨⟨8132, ![0, 1, 1, 0, 0]⟩, 1⟩,
    ⟨⟨6073, ![0, 2, 0, 0, 0]⟩, 1⟩,
    ⟨⟨356310, ![1, 0, 0, 1, 0]⟩, 1⟩,
    ⟨⟨11667, ![1, 0, 1, 0, 0]⟩, 1⟩,
    ⟨⟨7593, ![1, 1, 0, 0, 0]⟩, 1⟩,
    ⟨⟨24891, ![2, 0, 1, 1, 1]⟩, 6⟩,
    ⟨⟨22189, ![2, 1, 0, 1, 1]⟩, 6⟩,
    ⟨⟨5035, ![1, 1, 1, 0, 1]⟩, 5⟩,
    ⟨⟨7593, ![3, 1, 0, 0, 1]⟩, 5⟩,
    ⟨⟨11657, ![1, 1, 1, 0, 1]⟩, 2⟩,
    ⟨⟨2568, ![2, 2, 0, 0, 1]⟩, 2⟩,
    ⟨⟨11667, ![3, 0, 1, 0, 1]⟩, 2⟩,
    ⟨⟨133322, ![2, 0, 1, 1, 1]⟩, 3⟩,
    ⟨⟨37965, ![2, 1, 0, 0, 1]⟩, 3⟩,
    ⟨⟨7593, ![2, 2, 1, 0, 1]⟩, 3⟩,
    ⟨⟨58335, ![2, 0, 1, 0, 1]⟩, 4⟩,
    ⟨⟨11667, ![2, 1, 2, 0, 1]⟩, 4⟩,
    ⟨⟨356310, ![1, 0, 0, 2, 1]⟩, 7⟩,
    ⟨⟨11667, ![1, 0, 2, 0, 1]⟩, 7⟩,
    ⟨⟨7623, ![1, 0, 2, 1, 1]⟩, 7⟩,
    ⟨⟨12840, ![1, 1, 1, 0, 1]⟩, 7⟩,
    ⟨⟨66233, ![1, 1, 1, 1, 1]⟩, 7⟩,
    ⟨⟨10, ![1, 1, 2, 0, 1]⟩, 7⟩,
    ⟨⟨14013, ![1, 2, 0, 0, 1]⟩, 7⟩,
    ⟨⟨6073, ![1, 2, 0, 1, 1]⟩, 7⟩,
    ⟨⟨2558, ![1, 2, 1, 0, 1]⟩, 7⟩,
    ⟨⟨51788, ![2, 0, 1, 1, 1]⟩, 7⟩,
    ⟨⟨11667, ![2, 0, 2, 0, 1]⟩, 7⟩,
    ⟨⟨101115, ![2, 1, 1, 1, 1]⟩, 7⟩,
    ⟨⟨7593, ![2, 2, 0, 0, 1]⟩, 7⟩,
    ⟨⟨1702, ![0, 0, 0, 1, 1]⟩, 8⟩,
    ⟨⟨113890, ![0, 0, 0, 2, 1]⟩, 8⟩,
    ⟨⟨121513, ![0, 0, 1, 1, 1]⟩, 8⟩,
    ⟨⟨5601, ![0, 0, 2, 0, 1]⟩, 8⟩,
    ⟨⟨169642, ![0, 1, 0, 1, 1]⟩, 8⟩,
    ⟨⟨61825, ![0, 1, 0, 2, 1]⟩, 8⟩,
    ⟨⟨235403, ![0, 1, 1, 1, 1]⟩, 8⟩,
    ⟨⟨11202, ![0, 1, 2, 0, 1]⟩, 8⟩,
    ⟨⟨67898, ![0, 2, 0, 1, 1]⟩, 8⟩,
    ⟨⟨9999, ![0, 2, 1, 0, 1]⟩, 8⟩,
    ⟨⟨61825, ![0, 2, 1, 1, 1]⟩, 8⟩,
    ⟨⟨3579, ![0, 2, 2, 0, 1]⟩, 8⟩,
    ⟨⟨6073, ![0, 3, 0, 0, 1]⟩, 8⟩,
    ⟨⟨6073, ![0, 3, 1, 0, 1]⟩, 8⟩,
    ⟨⟨141623, ![1, 0, 1, 1, 1]⟩, 8⟩,
    ⟨⟨7623, ![1, 0, 2, 1, 1]⟩, 8⟩,
    ⟨⟨548259, ![1, 1, 0, 1, 1]⟩, 8⟩,
    ⟨⟨2346, ![1, 1, 1, 0, 1]⟩, 8⟩,
    ⟨⟨385886, ![1, 1, 1, 1, 1]⟩, 8⟩,
    ⟨⟨5146, ![1, 1, 2, 0, 1]⟩, 8⟩,
    ⟨⟨9696, ![1, 2, 0, 0, 1]⟩, 8⟩,
    ⟨⟨55752, ![1, 2, 0, 1, 1]⟩, 8⟩,
    ⟨⟨24730, ![1, 2, 1, 0, 1]⟩, 8⟩,
    ⟨⟨61825, ![1, 2, 1, 1, 1]⟩, 8⟩,
    ⟨⟨3579, ![1, 2, 2, 0, 1]⟩, 8⟩,
    ⟨⟨6073, ![1, 3, 0, 0, 1]⟩, 8⟩,
    ⟨⟨6073, ![1, 3, 1, 0, 1]⟩, 8⟩,
    ⟨⟨145124, ![2, 0, 1, 1, 1]⟩, 8⟩,
    ⟨⟨356310, ![2, 1, 0, 1, 1]⟩, 8⟩,
    ⟨⟨19260, ![2, 1, 1, 0, 1]⟩, 8⟩,
    ⟨⟨194451, ![2, 1, 1, 1, 1]⟩, 8⟩,
    ⟨⟨7593, ![2, 2, 1, 0, 1]⟩, 8⟩,
    ⟨⟨235838, ![0, 0, 0, 1, 1]⟩, 9⟩,
    ⟨⟨123650, ![0, 0, 0, 2, 1]⟩, 9⟩,
    ⟨⟨172972, ![0, 0, 1, 1, 1]⟩, 9⟩,
    ⟨⟨56945, ![0, 0, 1, 2, 1]⟩, 9⟩,
    ⟨⟨64568, ![0, 0, 2, 1, 1]⟩, 9⟩,
    ⟨⟨7623, ![0, 0, 3, 0, 1]⟩, 9⟩,
    ⟨⟨129723, ![0, 1, 0, 1, 1]⟩, 9⟩,
    ⟨⟨129039, ![0, 1, 1, 1, 1]⟩, 9⟩,
    ⟨⟨4553, ![0, 1, 2, 0, 1]⟩, 9⟩,
    ⟨⟨56945, ![0, 1, 2, 1, 1]⟩, 9⟩,
    ⟨⟨7623, ![0, 1, 3, 0, 1]⟩, 9⟩,
    ⟨⟨2103, ![0, 2, 0, 0, 1]⟩, 9⟩,
    ⟨⟨4206, ![0, 2, 1, 0, 1]⟩, 9⟩,
    ⟨⟨4553, ![0, 2, 2, 0, 1]⟩, 9⟩,
    ⟨⟨556195, ![1, 0, 1, 1, 1]⟩, 9⟩,
    ⟨⟨17268, ![1, 0, 2, 0, 1]⟩, 9⟩,
    ⟨⟨49322, ![1, 0, 2, 1, 1]⟩, 9⟩,
    ⟨⟨7623, ![1, 0, 3, 0, 1]⟩, 9⟩,
    ⟨⟨95061, ![1, 1, 0, 1, 1]⟩, 9⟩,
    ⟨⟨23334, ![1, 1, 1, 0, 1]⟩, 9⟩,
    ⟨⟨445504, ![1, 1, 1, 1, 1]⟩, 9⟩,
    ⟨⟨33478, ![1, 1, 2, 0, 1]⟩, 9⟩,
    ⟨⟨56945, ![1, 1, 2, 1, 1]⟩, 9⟩,
    ⟨⟨7623, ![1, 1, 3, 0, 1]⟩, 9⟩,
    ⟨⟨6073, ![1, 2, 0, 1, 1]⟩, 9⟩,
    ⟨⟨7694, ![1, 2, 1, 0, 1]⟩, 9⟩,
    ⟨⟨4553, ![1, 2, 2, 0, 1]⟩, 9⟩,
    ⟨⟨304522, ![2, 0, 1, 1, 1]⟩, 9⟩,
    ⟨⟨60744, ![2, 1, 0, 1, 1]⟩, 9⟩,
    ⟨⟨19260, ![2, 1, 1, 0, 1]⟩, 9⟩,
    ⟨⟨161859, ![2, 1, 1, 1, 1]⟩, 9⟩,
    ⟨⟨11667, ![2, 1, 2, 0, 1]⟩, 9⟩]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem row_0 (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (axes 37 i)) < -expectation (weight U) exceptional)
    (hbound : x 0 < 1) : 0 < SectionBudget.evaluate x (polynomial (terms 37)) := by
  have h2 : 0 < generator2.value x :=
    ccf_pos U (axes 37) 0 costMap37_2 (by decide +kernel) x hx hc
  have h6 : 0 < generator6.value x :=
    lift_pos U 0 (FourSectionData.axes 14) (axes 37) faceMap37_6
      (by decide +kernel) (by decide +kernel) divisor6 divisor6_pos x hx hc
  have h8 : 0 ≤ generator8.value x :=
    differenceSquare_nonneg x 2 3 (1) (1)
  have h9 : 0 ≤ generator9.value x :=
    dcf_nonneg U (axes 37) 0 costMap37_9 (by decide +kernel) x hx hc
  have h10 : 0 ≤ generator10.value x :=
    dcf_nonneg U (axes 37) 6 costMap37_10 (by decide +kernel) x hx hc
  have h17 : 0 ≤ generator17.value x :=
    differenceSquare_nonneg x 1 3 (1) (1)
  have h82 : 0 ≤ generator82.value x :=
    differenceSquare_nonneg x 1 2 (1) (1)
  have h83 : 0 ≤ value x table83 := by rw [scalar83_value]; exact FiveFractionalBudget.merged_nonneg U 2 (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)
  have h84 : 0 < value x table84 := by rw [scalar84_value]; exact (FiveFractionalBudget.shifted_pos U (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)).1
  have h85 : 0 < value x table85 := by rw [scalar85_value]; exact (FiveFractionalBudget.shifted_pos U (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)).2
  have hg (i : Fin 10) : 0 ≤ value x (tables0 i) := by
    fin_cases i
    · change 0 ≤ value x table2
      rw [generator2_value]
      exact h2.le
    · change 0 ≤ value x table6
      rw [generator6_value]
      exact h6.le
    · change 0 ≤ value x table8
      rw [generator8_value]
      exact h8
    · change 0 ≤ value x table9
      rw [generator9_value]
      exact h9
    · change 0 ≤ value x table10
      rw [generator10_value]
      exact h10
    · change 0 ≤ value x table17
      rw [generator17_value]
      exact h17
    · change 0 ≤ value x table82
      rw [generator82_value]
      exact h82
    · exact h83
    · exact h84.le
    · exact h85.le
  have hs (i : Fin 10) (hi : strict0 i = true) : 0 < value x (tables0 i) := by
    fin_cases i
    · change 0 < value x table2
      rw [generator2_value]
      exact h2
    · change 0 < value x table6
      rw [generator6_value]
      exact h6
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
    · exact h84
    · exact h85
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact bounded_product_pos 0 4 tables0 strict0 _ certificate0
    (by decide +kernel) (by decide +kernel) x hx hbound hg hs

private def tables1 : Fin 23 → List (Term 5) := ![table7, table8, table9, table10, table15, table17, table82, table83, table84, table85, table86, table87, table88, table89, table90, table91, table92, table93, table94, table95, table96, table97, table98]
private def strict1 : Fin 23 → Bool := ![false, false, false, false, false, false, false, false, true, true, true, true, true, false, false, false, false, false, false, false, true, true, true]
private def certificate1 : List (Certificate 5 23) := [
  ⟨[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩],
   []⟩,
  ⟨[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩],
   []⟩,
  ⟨[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩],
   []⟩,
  ⟨[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨2, ![0, 0, 0, 1, 0]⟩,
    ⟨2, ![0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨1, ![0, 0, 0, 2, 1]⟩,
    ⟨2, ![0, 0, 1, 0, 0]⟩,
    ⟨2, ![0, 0, 1, 0, 1]⟩,
    ⟨2, ![0, 0, 1, 1, 0]⟩,
    ⟨2, ![0, 0, 1, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0, 0]⟩,
    ⟨1, ![0, 0, 2, 0, 1]⟩,
    ⟨2, ![0, 1, 0, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 0, 1]⟩,
    ⟨2, ![0, 1, 0, 1, 0]⟩,
    ⟨2, ![0, 1, 0, 1, 1]⟩,
    ⟨4, ![0, 1, 1, 0, 0]⟩,
    ⟨4, ![0, 1, 1, 0, 1]⟩,
    ⟨1, ![0, 1, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 1, 1, 1]⟩,
    ⟨-1, ![0, 1, 1, 2, 0]⟩,
    ⟨-1, ![0, 1, 1, 2, 1]⟩,
    ⟨2, ![0, 1, 2, 0, 0]⟩,
    ⟨2, ![0, 1, 2, 0, 1]⟩,
    ⟨-1, ![0, 1, 2, 1, 0]⟩,
    ⟨-1, ![0, 1, 2, 1, 1]⟩,
    ⟨1, ![0, 2, 0, 0, 0]⟩,
    ⟨1, ![0, 2, 0, 0, 1]⟩,
    ⟨2, ![0, 2, 1, 0, 0]⟩,
    ⟨2, ![0, 2, 1, 0, 1]⟩,
    ⟨-1, ![0, 2, 1, 1, 0]⟩,
    ⟨-1, ![0, 2, 1, 1, 1]⟩,
    ⟨1, ![0, 2, 2, 0, 0]⟩,
    ⟨1, ![0, 2, 2, 0, 1]⟩,
    ⟨-1, ![0, 2, 2, 1, 0]⟩,
    ⟨-1, ![0, 2, 2, 1, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 1]⟩,
    ⟨2, ![1, 0, 0, 1, 0]⟩,
    ⟨2, ![1, 0, 0, 1, 1]⟩,
    ⟨1, ![1, 0, 0, 2, 0]⟩,
    ⟨1, ![1, 0, 0, 2, 1]⟩,
    ⟨2, ![1, 0, 1, 0, 0]⟩,
    ⟨2, ![1, 0, 1, 0, 1]⟩,
    ⟨1, ![1, 0, 1, 1, 0]⟩,
    ⟨1, ![1, 0, 1, 1, 1]⟩,
    ⟨-1, ![1, 0, 1, 2, 0]⟩,
    ⟨-1, ![1, 0, 1, 2, 1]⟩,
    ⟨1, ![1, 0, 2, 0, 0]⟩,
    ⟨1, ![1, 0, 2, 0, 1]⟩,
    ⟨-1, ![1, 0, 2, 1, 0]⟩,
    ⟨-1, ![1, 0, 2, 1, 1]⟩,
    ⟨2, ![1, 1, 0, 0, 0]⟩,
    ⟨2, ![1, 1, 0, 0, 1]⟩,
    ⟨1, ![1, 1, 0, 1, 0]⟩,
    ⟨1, ![1, 1, 0, 1, 1]⟩,
    ⟨-1, ![1, 1, 0, 2, 0]⟩,
    ⟨-1, ![1, 1, 0, 2, 1]⟩,
    ⟨3, ![1, 1, 1, 0, 0]⟩,
    ⟨3, ![1, 1, 1, 0, 1]⟩,
    ⟨1, ![1, 1, 1, 2, 0]⟩,
    ⟨1, ![1, 1, 1, 2, 1]⟩,
    ⟨1, ![1, 1, 2, 0, 0]⟩,
    ⟨1, ![1, 1, 2, 0, 1]⟩,
    ⟨-1, ![1, 1, 2, 1, 0]⟩,
    ⟨-1, ![1, 1, 2, 1, 1]⟩,
    ⟨1, ![1, 2, 0, 0, 0]⟩,
    ⟨1, ![1, 2, 0, 0, 1]⟩,
    ⟨-1, ![1, 2, 0, 1, 0]⟩,
    ⟨-1, ![1, 2, 0, 1, 1]⟩,
    ⟨1, ![1, 2, 1, 0, 0]⟩,
    ⟨1, ![1, 2, 1, 0, 1]⟩,
    ⟨-1, ![1, 2, 1, 1, 0]⟩,
    ⟨-1, ![1, 2, 1, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 0, 1, 0]⟩,
    ⟨-1, ![2, 0, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 2, 0]⟩,
    ⟨-2, ![2, 0, 0, 2, 1]⟩,
    ⟨1, ![2, 0, 1, 0, 1]⟩,
    ⟨1, ![2, 0, 1, 1, 0]⟩,
    ⟨-1, ![2, 0, 1, 1, 1]⟩,
    ⟨1, ![2, 0, 1, 2, 1]⟩,
    ⟨1, ![2, 1, 0, 0, 1]⟩,
    ⟨1, ![2, 1, 0, 1, 0]⟩,
    ⟨-1, ![2, 1, 0, 1, 1]⟩,
    ⟨1, ![2, 1, 0, 2, 1]⟩,
    ⟨1, ![2, 1, 1, 0, 1]⟩,
    ⟨1, ![2, 1, 1, 1, 0]⟩,
    ⟨-1, ![2, 1, 1, 1, 1]⟩,
    ⟨-1, ![2, 1, 1, 2, 0]⟩],
   [⟨492861470400, ![0, 0, 0, 0, 0]⟩,
    ⟨35666935200, ![0, 0, 0, 1, 0]⟩,
    ⟨25806362400, ![0, 0, 1, 0, 0]⟩,
    ⟨29628986400, ![0, 0, 1, 1, 0]⟩,
    ⟨51895827360, ![0, 0, 2, 0, 0]⟩,
    ⟨25806362400, ![0, 1, 0, 0, 0]⟩,
    ⟨29628986400, ![0, 1, 0, 1, 0]⟩,
    ⟨51895827360, ![0, 2, 0, 0, 0]⟩,
    ⟨7960155840, ![1, 0, 0, 1, 0]⟩,
    ⟨18495622080, ![1, 0, 1, 0, 0]⟩,
    ⟨18495622080, ![1, 1, 0, 0, 0]⟩,
    ⟨17980560000, ![2, 0, 0, 0, 0]⟩],
   [⟨991891789200, ![0, 0, 1, 0, 0]⟩,
    ⟨1241406948600, ![0, 0, 1, 0, 1]⟩,
    ⟨1248514651800, ![0, 0, 1, 1, 0]⟩,
    ⟨635899991220, ![0, 0, 1, 1, 1]⟩,
    ⟨5812712640, ![0, 0, 1, 2, 1]⟩,
    ⟨699878574720, ![0, 0, 2, 0, 0]⟩,
    ⟨557117024220, ![0, 0, 2, 0, 1]⟩,
    ⟨260422324240, ![0, 0, 3, 1, 0]⟩,
    ⟨207243095400, ![0, 0, 3, 1, 1]⟩,
    ⟨47083860720, ![0, 0, 4, 0, 0]⟩,
    ⟨42465058020, ![0, 0, 4, 0, 1]⟩,
    ⟨991891789200, ![0, 1, 0, 0, 0]⟩,
    ⟨1241406948600, ![0, 1, 0, 0, 1]⟩,
    ⟨1248514651800, ![0, 1, 0, 1, 0]⟩,
    ⟨635899991220, ![0, 1, 0, 1, 1]⟩,
    ⟨5812712640, ![0, 1, 0, 2, 1]⟩,
    ⟨2771831184096, ![0, 1, 1, 0, 0]⟩,
    ⟨3127548719880, ![0, 1, 1, 0, 1]⟩,
    ⟨182862230928, ![0, 1, 1, 1, 0]⟩,
    ⟨99275554980, ![0, 1, 1, 2, 1]⟩,
    ⟨509977608400, ![0, 1, 2, 0, 0]⟩,
    ⟨752171726925, ![0, 1, 2, 0, 1]⟩,
    ⟨155869692992, ![0, 1, 3, 0, 0]⟩,
    ⟨699878574720, ![0, 2, 0, 0, 0]⟩,
    ⟨557117024220, ![0, 2, 0, 0, 1]⟩,
    ⟨4825833345, ![0, 2, 0, 2, 1]⟩,
    ⟨512240573520, ![0, 2, 1, 0, 0]⟩,
    ⟨742520060235, ![0, 2, 1, 0, 1]⟩,
    ⟨213115761664, ![0, 2, 2, 0, 0]⟩,
    ⟨3407312475, ![0, 2, 2, 0, 1]⟩,
    ⟨260422324240, ![0, 3, 0, 1, 0]⟩,
    ⟨207243095400, ![0, 3, 0, 1, 1]⟩,
    ⟨156322286016, ![0, 3, 1, 0, 0]⟩,
    ⟨47083860720, ![0, 4, 0, 0, 0]⟩,
    ⟨42465058020, ![0, 4, 0, 0, 1]⟩,
    ⟨482460474600, ![1, 0, 1, 0, 0]⟩,
    ⟨961262663400, ![1, 0, 1, 0, 1]⟩,
    ⟨923918434920, ![1, 0, 1, 1, 0]⟩,
    ⟨5103769320, ![1, 0, 1, 1, 1]⟩,
    ⟨82932080400, ![1, 0, 1, 2, 0]⟩,
    ⟨423921775680, ![1, 0, 2, 0, 0]⟩,
    ⟨427377281760, ![1, 0, 2, 0, 1]⟩,
    ⟨70337535840, ![1, 0, 2, 1, 0]⟩,
    ⟨261230693360, ![1, 0, 2, 2, 0]⟩,
    ⟨122833526400, ![1, 0, 2, 2, 1]⟩,
    ⟨40342011840, ![1, 0, 2, 3, 0]⟩,
    ⟨29628986400, ![1, 0, 2, 3, 1]⟩,
    ⟨36991244160, ![1, 0, 3, 0, 0]⟩,
    ⟨59206567680, ![1, 0, 3, 0, 1]⟩,
    ⟨451728745520, ![1, 0, 3, 1, 0]⟩,
    ⟨335164220100, ![1, 0, 3, 1, 1]⟩,
    ⟨42465058020, ![1, 0, 3, 2, 1]⟩,
    ⟨9056923200, ![1, 0, 3, 3, 0]⟩,
    ⟨51895827360, ![1, 0, 4, 0, 0]⟩,
    ⟨42465058020, ![1, 0, 4, 0, 1]⟩,
    ⟨9623933280, ![1, 0, 4, 2, 0]⟩,
    ⟨482460474600, ![1, 1, 0, 0, 0]⟩,
    ⟨961262663400, ![1, 1, 0, 0, 1]⟩,
    ⟨923918434920, ![1, 1, 0, 1, 0]⟩,
    ⟨5103769320, ![1, 1, 0, 1, 1]⟩,
    ⟨82932080400, ![1, 1, 0, 2, 0]⟩,
    ⟨1602971688240, ![1, 1, 1, 0, 0]⟩,
    ⟨2072514197520, ![1, 1, 1, 0, 1]⟩,
    ⟨733312185840, ![1, 1, 1, 1, 0]⟩,
    ⟨82672600400, ![1, 1, 1, 2, 0]⟩,
    ⟨1263858017760, ![1, 1, 1, 2, 1]⟩,
    ⟨8443805760, ![1, 1, 1, 3, 0]⟩,
    ⟨94924908000, ![1, 1, 1, 3, 1]⟩,
    ⟨438550847280, ![1, 1, 2, 0, 0]⟩,
    ⟨312386368320, ![1, 1, 2, 0, 1]⟩,
    ⟨910269592960, ![1, 1, 2, 1, 0]⟩,
    ⟨952164823830, ![1, 1, 2, 1, 1]⟩,
    ⟨107033886270, ![1, 1, 2, 2, 1]⟩,
    ⟨20572063200, ![1, 1, 2, 3, 0]⟩,
    ⟨29628986400, ![1, 1, 2, 3, 1]⟩,
    ⟨236980710720, ![1, 1, 3, 0, 0]⟩,
    ⟨279167601390, ![1, 1, 3, 0, 1]⟩,
    ⟨169698850048, ![1, 1, 3, 1, 0]⟩,
    ⟨134804720595, ![1, 1, 3, 1, 1]⟩,
    ⟨62276947200, ![1, 1, 3, 2, 0]⟩,
    ⟨70911669690, ![1, 1, 3, 2, 1]⟩,
    ⟨51895827360, ![1, 1, 4, 0, 0]⟩,
    ⟨51895827360, ![1, 1, 4, 0, 1]⟩,
    ⟨19010684160, ![1, 1, 4, 1, 0]⟩,
    ⟨423921775680, ![1, 2, 0, 0, 0]⟩,
    ⟨427377281760, ![1, 2, 0, 0, 1]⟩,
    ⟨70337535840, ![1, 2, 0, 1, 0]⟩,
    ⟨261230693360, ![1, 2, 0, 2, 0]⟩,
    ⟨122833526400, ![1, 2, 0, 2, 1]⟩,
    ⟨40342011840, ![1, 2, 0, 3, 0]⟩,
    ⟨29628986400, ![1, 2, 0, 3, 1]⟩,
    ⟨438550847280, ![1, 2, 1, 0, 0]⟩,
    ⟨312386368320, ![1, 2, 1, 0, 1]⟩,
    ⟨910269592960, ![1, 2, 1, 1, 0]⟩,
    ⟨957341334150, ![1, 2, 1, 1, 1]⟩,
    ⟨107033886270, ![1, 2, 1, 2, 1]⟩,
    ⟨20572063200, ![1, 2, 1, 3, 0]⟩,
    ⟨29628986400, ![1, 2, 1, 3, 1]⟩,
    ⟨266378112000, ![1, 2, 2, 0, 0]⟩,
    ⟨195133024320, ![1, 2, 2, 0, 1]⟩,
    ⟨254263381230, ![1, 2, 2, 1, 1]⟩,
    ⟨135841605120, ![1, 2, 2, 2, 0]⟩,
    ⟨30071528820, ![1, 2, 2, 2, 1]⟩,
    ⟨70391449440, ![1, 2, 3, 0, 0]⟩,
    ⟨56428253730, ![1, 2, 3, 0, 1]⟩,
    ⟨29628986400, ![1, 2, 3, 2, 0]⟩,
    ⟨36991244160, ![1, 3, 0, 0, 0]⟩,
    ⟨59206567680, ![1, 3, 0, 0, 1]⟩,
    ⟨451728745520, ![1, 3, 0, 1, 0]⟩,
    ⟨335164220100, ![1, 3, 0, 1, 1]⟩,
    ⟨42465058020, ![1, 3, 0, 2, 1]⟩,
    ⟨9056923200, ![1, 3, 0, 3, 0]⟩,
    ⟨236980710720, ![1, 3, 1, 0, 0]⟩,
    ⟨284344111710, ![1, 3, 1, 0, 1]⟩,
    ⟨170151443072, ![1, 3, 1, 1, 0]⟩,
    ⟨129628210275, ![1, 3, 1, 1, 1]⟩,
    ⟨62276947200, ![1, 3, 1, 2, 0]⟩,
    ⟨70911669690, ![1, 3, 1, 2, 1]⟩,
    ⟨70391449440, ![1, 3, 2, 0, 0]⟩,
    ⟨56428253730, ![1, 3, 2, 0, 1]⟩,
    ⟨452593024, ![1, 3, 2, 1, 0]⟩,
    ⟨29628986400, ![1, 3, 2, 2, 0]⟩,
    ⟨51895827360, ![1, 4, 0, 0, 0]⟩,
    ⟨42465058020, ![1, 4, 0, 0, 1]⟩,
    ⟨9623933280, ![1, 4, 0, 2, 0]⟩,
    ⟨51895827360, ![1, 4, 1, 0, 0]⟩,
    ⟨51895827360, ![1, 4, 1, 0, 1]⟩,
    ⟨19463277184, ![1, 4, 1, 1, 0]⟩,
    ⟨33713550000, ![2, 0, 1, 0, 0]⟩,
    ⟨242772449400, ![2, 0, 1, 0, 1]⟩,
    ⟨213416468200, ![2, 0, 1, 1, 0]⟩,
    ⟨114984175280, ![2, 0, 1, 2, 0]⟩,
    ⟨45538468560, ![2, 0, 1, 2, 1]⟩,
    ⟨1056943680, ![2, 0, 1, 3, 1]⟩,
    ⟨72952364160, ![2, 0, 2, 0, 0]⟩,
    ⟨187645798080, ![2, 0, 2, 0, 1]⟩,
    ⟨85663769360, ![2, 0, 2, 1, 0]⟩,
    ⟨90631719360, ![2, 0, 2, 2, 1]⟩,
    ⟨41713451520, ![2, 0, 2, 3, 0]⟩,
    ⟨29628986400, ![2, 0, 2, 3, 1]⟩,
    ⟨18495622080, ![2, 0, 3, 0, 0]⟩,
    ⟨119301267280, ![2, 0, 3, 1, 0]⟩,
    ⟨164246715360, ![2, 0, 3, 1, 1]⟩,
    ⟨51895827360, ![2, 0, 3, 2, 1]⟩,
    ⟨2588255160, ![2, 0, 4, 1, 1]⟩,
    ⟨33713550000, ![2, 1, 0, 0, 0]⟩,
    ⟨242772449400, ![2, 1, 0, 0, 1]⟩,
    ⟨213416468200, ![2, 1, 0, 1, 0]⟩,
    ⟨114984175280, ![2, 1, 0, 2, 0]⟩,
    ⟨45538468560, ![2, 1, 0, 2, 1]⟩,
    ⟨1056943680, ![2, 1, 0, 3, 1]⟩,
    ⟨199846408320, ![2, 1, 1, 0, 0]⟩,
    ⟨585676830960, ![2, 1, 1, 0, 1]⟩,
    ⟨326462979440, ![2, 1, 1, 1, 0]⟩,
    ⟨520877167200, ![2, 1, 1, 2, 1]⟩,
    ⟨63177036000, ![2, 1, 1, 3, 0]⟩,
    ⟨67218128640, ![2, 1, 1, 3, 1]⟩,
    ⟨127924168320, ![2, 1, 2, 0, 0]⟩,
    ⟨330696379520, ![2, 1, 2, 1, 0]⟩,
    ⟨668099454300, ![2, 1, 2, 1, 1]⟩,
    ⟨32802307200, ![2, 1, 2, 2, 1]⟩,
    ⟨18495622080, ![2, 1, 3, 0, 0]⟩,
    ⟨70391449440, ![2, 1, 3, 0, 1]⟩,
    ⟨72952364160, ![2, 2, 0, 0, 0]⟩,
    ⟨187645798080, ![2, 2, 0, 0, 1]⟩,
    ⟨85663769360, ![2, 2, 0, 1, 0]⟩,
    ⟨90631719360, ![2, 2, 0, 2, 1]⟩,
    ⟨41713451520, ![2, 2, 0, 3, 0]⟩,
    ⟨29628986400, ![2, 2, 0, 3, 1]⟩,
    ⟨127924168320, ![2, 2, 1, 0, 0]⟩,
    ⟨330696379520, ![2, 2, 1, 1, 0]⟩,
    ⟨668099454300, ![2, 2, 1, 1, 1]⟩,
    ⟨32802307200, ![2, 2, 1, 2, 1]⟩,
    ⟨54971804160, ![2, 2, 2, 0, 0]⟩,
    ⟨54971804160, ![2, 2, 2, 0, 1]⟩,
    ⟨18495622080, ![2, 3, 0, 0, 0]⟩,
    ⟨119301267280, ![2, 3, 0, 1, 0]⟩,
    ⟨164246715360, ![2, 3, 0, 1, 1]⟩,
    ⟨51895827360, ![2, 3, 0, 2, 1]⟩,
    ⟨18495622080, ![2, 3, 1, 0, 0]⟩,
    ⟨70391449440, ![2, 3, 1, 0, 1]⟩,
    ⟨20228130000, ![3, 0, 1, 0, 0]⟩,
    ⟨10207725840, ![3, 0, 1, 1, 1]⟩,
    ⟨7960155840, ![3, 0, 1, 3, 1]⟩,
    ⟨17980560000, ![3, 0, 2, 0, 0]⟩,
    ⟨515062080, ![3, 0, 2, 2, 0]⟩,
    ⟨49780710720, ![3, 0, 2, 2, 1]⟩,
    ⟨10428362880, ![3, 0, 2, 3, 0]⟩,
    ⟨46927632960, ![3, 0, 3, 1, 1]⟩,
    ⟨13252768880, ![3, 0, 3, 2, 0]⟩,
    ⟨20228130000, ![3, 1, 0, 0, 0]⟩,
    ⟨10207725840, ![3, 1, 0, 1, 1]⟩,
    ⟨7960155840, ![3, 1, 0, 3, 1]⟩,
    ⟨53941680000, ![3, 1, 1, 0, 0]⟩,
    ⟨6930031680, ![3, 1, 1, 2, 0]⟩,
    ⟨137531384640, ![3, 1, 1, 2, 1]⟩,
    ⟨22213089600, ![3, 1, 1, 3, 0]⟩,
    ⟨17980560000, ![3, 1, 2, 0, 0]⟩,
    ⟨36476182080, ![3, 1, 2, 0, 1]⟩,
    ⟨120736459710, ![3, 1, 2, 1, 1]⟩,
    ⟨17980560000, ![3, 2, 0, 0, 0]⟩,
    ⟨515062080, ![3, 2, 0, 2, 0]⟩,
    ⟨49780710720, ![3, 2, 0, 2, 1]⟩,
    ⟨10428362880, ![3, 2, 0, 3, 0]⟩,
    ⟨17980560000, ![3, 2, 1, 0, 0]⟩,
    ⟨36476182080, ![3, 2, 1, 0, 1]⟩,
    ⟨120736459710, ![3, 2, 1, 1, 1]⟩,
    ⟨46927632960, ![3, 3, 0, 1, 1]⟩,
    ⟨13252768880, ![3, 3, 0, 2, 0]⟩,
    ⟨2247570000, ![4, 0, 1, 1, 0]⟩,
    ⟨17980560000, ![4, 0, 1, 2, 1]⟩,
    ⟨36476182080, ![4, 0, 2, 1, 1]⟩,
    ⟨2247570000, ![4, 1, 0, 1, 0]⟩,
    ⟨17980560000, ![4, 1, 0, 2, 1]⟩,
    ⟨17980560000, ![4, 1, 1, 0, 1]⟩,
    ⟨17980560000, ![4, 1, 1, 1, 0]⟩,
    ⟨47011648320, ![4, 1, 1, 1, 1]⟩,
    ⟨36476182080, ![4, 2, 0, 1, 1]⟩],
   [⟨⟨35666935200, ![0, 0, 0, 1, 0]⟩, 10⟩,
    ⟨⟨35666935200, ![0, 0, 0, 2, 0]⟩, 10⟩,
    ⟨⟨22721938200, ![0, 0, 1, 0, 0]⟩, 10⟩,
    ⟨⟨22721938200, ![0, 1, 0, 0, 0]⟩, 10⟩,
    ⟨⟨126803149200, ![0, 1, 1, 0, 0]⟩, 10⟩,
    ⟨⟨7960155840, ![1, 0, 0, 1, 0]⟩, 10⟩,
    ⟨⟨7960155840, ![1, 0, 0, 2, 0]⟩, 10⟩,
    ⟨⟨25238332080, ![1, 0, 1, 0, 0]⟩, 10⟩,
    ⟨⟨25238332080, ![1, 1, 0, 0, 0]⟩, 10⟩,
    ⟨⟨17980560000, ![2, 0, 0, 0, 0]⟩, 10⟩,
    ⟨⟨17980560000, ![2, 0, 0, 1, 0]⟩, 10⟩,
    ⟨⟨15732990000, ![2, 0, 1, 0, 0]⟩, 10⟩,
    ⟨⟨15732990000, ![2, 1, 0, 0, 0]⟩, 10⟩,
    ⟨⟨246430735200, ![0, 0, 0, 0, 0]⟩, 11⟩,
    ⟨⟨246430735200, ![0, 0, 0, 0, 0]⟩, 12⟩,
    ⟨⟨515062080, ![1, 1, 2, 1, 0]⟩, 0⟩,
    ⟨⟨4532426370, ![1, 2, 1, 1, 1]⟩, 0⟩,
    ⟨⟨4532426370, ![1, 1, 2, 1, 1]⟩, 4⟩,
    ⟨⟨515062080, ![1, 2, 1, 1, 0]⟩, 4⟩,
    ⟨⟨13485420000, ![1, 0, 1, 0, 1]⟩, 13⟩,
    ⟨⟨13485420000, ![1, 1, 0, 0, 1]⟩, 13⟩,
    ⟨⟨61901835840, ![1, 1, 1, 0, 1]⟩, 13⟩,
    ⟨⟨56001928320, ![1, 1, 1, 1, 0]⟩, 13⟩,
    ⟨⟨2247570000, ![2, 0, 1, 0, 1]⟩, 13⟩,
    ⟨⟨13485420000, ![2, 0, 1, 1, 1]⟩, 13⟩,
    ⟨⟨2247570000, ![2, 1, 0, 0, 1]⟩, 13⟩,
    ⟨⟨13485420000, ![2, 1, 0, 1, 1]⟩, 13⟩,
    ⟨⟨143584767040, ![0, 0, 0, 2, 0]⟩, 6⟩,
    ⟨⟨4195845680, ![0, 0, 1, 2, 0]⟩, 6⟩,
    ⟨⟨9056923200, ![0, 0, 1, 3, 0]⟩, 6⟩,
    ⟨⟨4811966640, ![0, 0, 2, 2, 0]⟩, 6⟩,
    ⟨⟨4195845680, ![0, 1, 0, 2, 0]⟩, 6⟩,
    ⟨⟨9056923200, ![0, 1, 0, 3, 0]⟩, 6⟩,
    ⟨⟨58081392928, ![0, 1, 1, 1, 0]⟩, 6⟩,
    ⟨⟨26675156835, ![0, 1, 1, 1, 1]⟩, 6⟩,
    ⟨⟨28446611670, ![0, 1, 1, 2, 1]⟩, 6⟩,
    ⟨⟨4811966640, ![0, 2, 0, 2, 0]⟩, 6⟩,
    ⟨⟨25338238380, ![1, 0, 0, 1, 1]⟩, 6⟩,
    ⟨⟨72260453200, ![2, 0, 0, 2, 0]⟩, 6⟩,
    ⟨⟨6842514180, ![2, 0, 2, 1, 1]⟩, 6⟩,
    ⟨⟨4811966640, ![2, 0, 2, 2, 0]⟩, 6⟩,
    ⟨⟨26455777920, ![2, 1, 1, 1, 0]⟩, 6⟩,
    ⟨⟨9430769340, ![2, 2, 0, 1, 1]⟩, 6⟩,
    ⟨⟨4811966640, ![2, 2, 0, 2, 0]⟩, 6⟩,
    ⟨⟨515062080, ![4, 0, 0, 2, 0]⟩, 6⟩,
    ⟨⟨83757420360, ![0, 0, 2, 0, 1]⟩, 5⟩,
    ⟨⟨2987868240, ![0, 1, 0, 0, 1]⟩, 5⟩,
    ⟨⟨86236601265, ![0, 1, 1, 0, 1]⟩, 5⟩,
    ⟨⟨6582207840, ![2, 0, 1, 1, 0]⟩, 5⟩,
    ⟨⟨6944427360, ![2, 1, 1, 1, 0]⟩, 5⟩,
    ⟨⟨2987868240, ![0, 0, 1, 0, 1]⟩, 1⟩,
    ⟨⟨86236601265, ![0, 1, 1, 0, 1]⟩, 1⟩,
    ⟨⟨78931587015, ![0, 2, 0, 0, 1]⟩, 1⟩,
    ⟨⟨6582207840, ![2, 1, 0, 1, 0]⟩, 1⟩,
    ⟨⟨6944427360, ![2, 1, 1, 1, 0]⟩, 1⟩,
    ⟨⟨27835994160, ![1, 2, 1, 1, 0]⟩, 2⟩,
    ⟨⟨7960155840, ![3, 0, 1, 1, 0]⟩, 2⟩,
    ⟨⟨7960155840, ![3, 1, 0, 0, 1]⟩, 2⟩,
    ⟨⟨37459927440, ![1, 1, 2, 1, 0]⟩, 3⟩,
    ⟨⟨7960155840, ![3, 1, 0, 1, 0]⟩, 3⟩,
    ⟨⟨201602201580, ![0, 0, 1, 0, 1]⟩, 7⟩,
    ⟨⟨130033735520, ![0, 0, 2, 1, 0]⟩, 7⟩,
    ⟨⟨20198217060, ![0, 0, 2, 1, 1]⟩, 7⟩,
    ⟨⟨9056923200, ![0, 0, 2, 2, 0]⟩, 7⟩,
    ⟨⟨56707794000, ![0, 0, 3, 0, 0]⟩, 7⟩,
    ⟨⟨42465058020, ![0, 0, 3, 0, 1]⟩, 7⟩,
    ⟨⟨4811966640, ![0, 0, 3, 1, 0]⟩, 7⟩,
    ⟨⟨201602201580, ![0, 1, 0, 0, 1]⟩, 7⟩,
    ⟨⟨200787404480, ![0, 1, 1, 1, 0]⟩, 7⟩,
    ⟨⟨149607685530, ![0, 1, 1, 1, 1]⟩, 7⟩,
    ⟨⟨11515140000, ![0, 1, 1, 2, 0]⟩, 7⟩,
    ⟨⟨84639915568, ![0, 1, 2, 0, 0]⟩, 7⟩,
    ⟨⟨172593516375, ![0, 1, 2, 0, 1]⟩, 7⟩,
    ⟨⟨96717900240, ![0, 1, 2, 1, 0]⟩, 7⟩,
    ⟨⟨48644828730, ![0, 1, 2, 1, 1]⟩, 7⟩,
    ⟨⟨70906511520, ![0, 1, 3, 0, 0]⟩, 7⟩,
    ⟨⟨56428253730, ![0, 1, 3, 0, 1]⟩, 7⟩,
    ⟨⟨130033735520, ![0, 2, 0, 1, 0]⟩, 7⟩,
    ⟨⟨20198217060, ![0, 2, 0, 1, 1]⟩, 7⟩,
    ⟨⟨9056923200, ![0, 2, 0, 2, 0]⟩, 7⟩,
    ⟨⟨85092508592, ![0, 2, 1, 0, 0]⟩, 7⟩,
    ⟨⟨172593516375, ![0, 2, 1, 0, 1]⟩, 7⟩,
    ⟨⟨96717900240, ![0, 2, 1, 1, 0]⟩, 7⟩,
    ⟨⟨48644828730, ![0, 2, 1, 1, 1]⟩, 7⟩,
    ⟨⟨29628986400, ![0, 2, 2, 1, 0]⟩, 7⟩,
    ⟨⟨56707794000, ![0, 3, 0, 0, 0]⟩, 7⟩,
    ⟨⟨42465058020, ![0, 3, 0, 0, 1]⟩, 7⟩,
    ⟨⟨4811966640, ![0, 3, 0, 1, 0]⟩, 7⟩,
    ⟨⟨71359104544, ![0, 3, 1, 0, 0]⟩, 7⟩,
    ⟨⟨56428253730, ![0, 3, 1, 0, 1]⟩, 7⟩,
    ⟨⟨170444495520, ![1, 0, 1, 0, 1]⟩, 7⟩,
    ⟨⟨78079789840, ![1, 0, 2, 1, 0]⟩, 7⟩,
    ⟨⟨9430769340, ![1, 0, 3, 0, 1]⟩, 7⟩,
    ⟨⟨4811966640, ![1, 0, 3, 1, 0]⟩, 7⟩,
    ⟨⟨170444495520, ![1, 1, 0, 0, 1]⟩, 7⟩,
    ⟨⟨172140857200, ![1, 1, 1, 1, 0]⟩, 7⟩,
    ⟨⟨29628986400, ![1, 1, 1, 2, 0]⟩, 7⟩,
    ⟨⟨38210799000, ![1, 1, 2, 0, 1]⟩, 7⟩,
    ⟨⟨78079789840, ![1, 2, 0, 1, 0]⟩, 7⟩,
    ⟨⟨33034288680, ![1, 2, 1, 0, 1]⟩, 7⟩,
    ⟨⟨9623933280, ![1, 2, 1, 1, 0]⟩, 7⟩,
    ⟨⟨9430769340, ![1, 3, 0, 0, 1]⟩, 7⟩,
    ⟨⟨4811966640, ![1, 3, 0, 1, 0]⟩, 7⟩,
    ⟨⟨43696955120, ![2, 0, 2, 1, 0]⟩, 7⟩,
    ⟨⟨73957617760, ![2, 1, 1, 1, 0]⟩, 7⟩,
    ⟨⟨43696955120, ![2, 2, 0, 1, 0]⟩, 7⟩,
    ⟨⟨36476182080, ![3, 0, 1, 0, 1]⟩, 7⟩,
    ⟨⟨515062080, ![3, 0, 1, 1, 0]⟩, 7⟩,
    ⟨⟨28516026240, ![3, 1, 0, 0, 1]⟩, 7⟩,
    ⟨⟨515062080, ![3, 1, 0, 1, 0]⟩, 7⟩,
    ⟨⟨13963195710, ![0, 1, 3, 0, 1]⟩, 8⟩,
    ⟨⟨13963195710, ![0, 3, 1, 0, 1]⟩, 9⟩,
    ⟨⟨279667440, ![0, 0, 1, 0, 0]⟩, 14⟩,
    ⟨⟨1164564960, ![0, 0, 1, 0, 0]⟩, 15⟩,
    ⟨⟨279667440, ![0, 1, 0, 0, 0]⟩, 16⟩,
    ⟨⟨1164564960, ![0, 1, 0, 0, 0]⟩, 17⟩,
    ⟨⟨7400820960, ![0, 0, 1, 0, 0]⟩, 18⟩,
    ⟨⟨7400820960, ![0, 1, 0, 0, 0]⟩, 18⟩,
    ⟨⟨2607090720, ![0, 0, 1, 0, 0]⟩, 19⟩,
    ⟨⟨2607090720, ![0, 1, 0, 0, 0]⟩, 19⟩,
    ⟨⟨9430769340, ![0, 0, 2, 0, 1]⟩, 20⟩,
    ⟨⟨9430769340, ![0, 2, 0, 0, 1]⟩, 20⟩,
    ⟨⟨157534630864, ![0, 1, 1, 0, 0]⟩, 21⟩,
    ⟨⟨77274037485, ![0, 1, 1, 0, 1]⟩, 21⟩,
    ⟨⟨39680821440, ![0, 1, 2, 0, 0]⟩, 21⟩,
    ⟨⟨40345029000, ![0, 1, 2, 0, 1]⟩, 21⟩,
    ⟨⟨19010684160, ![0, 1, 3, 0, 0]⟩, 21⟩,
    ⟨⟨29628986400, ![0, 2, 1, 1, 1]⟩, 21⟩,
    ⟨⟨32432550176, ![0, 3, 1, 0, 0]⟩, 21⟩,
    ⟨⟨28501862310, ![0, 3, 1, 0, 1]⟩, 21⟩,
    ⟨⟨37504882480, ![2, 0, 1, 1, 0]⟩, 21⟩,
    ⟨⟨157987223888, ![0, 1, 1, 0, 0]⟩, 22⟩,
    ⟨⟨67622370795, ![0, 1, 1, 0, 1]⟩, 22⟩,
    ⟨⟨29628986400, ![0, 1, 2, 1, 1]⟩, 22⟩,
    ⟨⟨32885143200, ![0, 1, 3, 0, 0]⟩, 22⟩,
    ⟨⟨28501862310, ![0, 1, 3, 0, 1]⟩, 22⟩,
    ⟨⟨38775635392, ![0, 2, 1, 0, 0]⟩, 22⟩,
    ⟨⟨40345029000, ![0, 2, 1, 0, 1]⟩, 22⟩,
    ⟨⟨19463277184, ![0, 3, 1, 0, 0]⟩, 22⟩,
    ⟨⟨37504882480, ![2, 1, 0, 1, 0]⟩, 22⟩]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem row_1 (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (axes 37 i)) < -expectation (weight U) exceptional)
    (hbound : 1 ≤ x 0) : 0 < SectionBudget.evaluate x (polynomial (terms 37)) := by
  have h6 : 0 < generator6.value x :=
    lift_pos U 0 (FourSectionData.axes 14) (axes 37) faceMap37_6
      (by decide +kernel) (by decide +kernel) divisor6 divisor6_pos x hx hc
  have h7 : 0 ≤ generator7.value x :=
    differenceSquare_nonneg x 0 1 (1) (1)
  have h8 : 0 ≤ generator8.value x :=
    differenceSquare_nonneg x 2 3 (1) (1)
  have h9 : 0 ≤ generator9.value x :=
    dcf_nonneg U (axes 37) 0 costMap37_9 (by decide +kernel) x hx hc
  have h10 : 0 ≤ generator10.value x :=
    dcf_nonneg U (axes 37) 6 costMap37_10 (by decide +kernel) x hx hc
  have h15 : 0 ≤ generator15.value x :=
    differenceSquare_nonneg x 0 2 (1) (1)
  have h17 : 0 ≤ generator17.value x :=
    differenceSquare_nonneg x 1 3 (1) (1)
  have h82 : 0 ≤ generator82.value x :=
    differenceSquare_nonneg x 1 2 (1) (1)
  have h83 : 0 ≤ value x table83 := by rw [scalar83_value]; exact FiveFractionalBudget.merged_nonneg U 2 (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)
  have h84 : 0 < value x table84 := by rw [scalar84_value]; exact (FiveFractionalBudget.shifted_pos U (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)).1
  have h85 : 0 < value x table85 := by rw [scalar85_value]; exact (FiveFractionalBudget.shifted_pos U (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)).2
  have h86 : 0 < generator86.value x :=
    lift_pos U 0 (TripleSectionData.axes 13) (axes 37) faceMap37_86
      (by decide +kernel) (by decide +kernel) divisor86 divisor86_pos x hx hc
  have h87 : 0 < generator87.value x :=
    lift_pos U 0 (FourSectionData.axes 28) (axes 37) faceMap37_87
      (by decide +kernel) (by decide +kernel) divisor87 divisor87_pos x hx hc
  have h88 : 0 < generator88.value x :=
    lift_pos U 6 (FourSectionData.axes 28) (axes 37) faceMap37_88
      (by decide +kernel) (by decide +kernel) divisor88 divisor88_pos x hx hc
  have h89 : 0 ≤ generator89.value x :=
    differenceSquare_nonneg x 0 3 (1) (1)
  have h90 : 0 ≤ value x table90 := by rw [scalar90_value]; exact FiveFractionalBudget.fractional_nonneg U 0 false (n := 1) (k := 3) (by norm_num) (by norm_num) (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)
  have h91 : 0 ≤ value x table91 := by rw [scalar91_value]; exact FiveFractionalBudget.fractional_nonneg U 0 true (n := 2) (k := 3) (by norm_num) (by norm_num) (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)
  have h92 : 0 ≤ value x table92 := by rw [scalar92_value]; exact FiveFractionalBudget.fractional_nonneg U 1 false (n := 1) (k := 3) (by norm_num) (by norm_num) (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)
  have h93 : 0 ≤ value x table93 := by rw [scalar93_value]; exact FiveFractionalBudget.fractional_nonneg U 1 true (n := 2) (k := 3) (by norm_num) (by norm_num) (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)
  have h94 : 0 ≤ value x table94 := by rw [scalar94_value]; exact FiveFractionalBudget.fractional_nonneg U 2 false (n := 1) (k := 2) (by norm_num) (by norm_num) (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)
  have h95 : 0 ≤ value x table95 := by rw [scalar95_value]; exact FiveFractionalBudget.fractional_nonneg U 2 true (n := 2) (k := 3) (by norm_num) (by norm_num) (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)
  have h96 : 0 < generator96.value x := by
    let y := Function.update x 0 1
    obtain ⟨hy,hcost⟩ := decrease_budget U (axes 37) 0 x hx zero_le_one hbound hc
    rw [generator96, replace_value, constant_value, Int.cast_one]
    exact lift_pos U 0 (FourSectionData.axes 14) (axes 37) faceMap37_6
      (by decide +kernel) (by decide +kernel) divisor6 divisor6_pos y hy hcost
  have h97 : 0 < generator97.value x := by
    let y := Function.update x 0 1
    obtain ⟨hy,hcost⟩ := decrease_budget U (axes 37) 0 x hx zero_le_one hbound hc
    rw [generator97, replace_value, constant_value, Int.cast_one]
    change 0 < value y table84
    exact by rw [scalar84_value]; exact (FiveFractionalBudget.shifted_pos U (hy 0) (hy 1) (hy 2) (hy 3) (hy 4) (scalar_budget U y hcost)).1
  have h98 : 0 < generator98.value x := by
    let y := Function.update x 0 1
    obtain ⟨hy,hcost⟩ := decrease_budget U (axes 37) 0 x hx zero_le_one hbound hc
    rw [generator98, replace_value, constant_value, Int.cast_one]
    change 0 < value y table85
    exact by rw [scalar85_value]; exact (FiveFractionalBudget.shifted_pos U (hy 0) (hy 1) (hy 2) (hy 3) (hy 4) (scalar_budget U y hcost)).2
  have hg (i : Fin 23) : 0 ≤ value x (tables1 i) := by
    fin_cases i
    · change 0 ≤ value x table7
      rw [generator7_value]
      exact h7
    · change 0 ≤ value x table8
      rw [generator8_value]
      exact h8
    · change 0 ≤ value x table9
      rw [generator9_value]
      exact h9
    · change 0 ≤ value x table10
      rw [generator10_value]
      exact h10
    · change 0 ≤ value x table15
      rw [generator15_value]
      exact h15
    · change 0 ≤ value x table17
      rw [generator17_value]
      exact h17
    · change 0 ≤ value x table82
      rw [generator82_value]
      exact h82
    · exact h83
    · exact h84.le
    · exact h85.le
    · change 0 ≤ value x table86
      rw [generator86_value]
      exact h86.le
    · change 0 ≤ value x table87
      rw [generator87_value]
      exact h87.le
    · change 0 ≤ value x table88
      rw [generator88_value]
      exact h88.le
    · change 0 ≤ value x table89
      rw [generator89_value]
      exact h89
    · exact h90
    · exact h91
    · exact h92
    · exact h93
    · exact h94
    · exact h95
    · change 0 ≤ value x table96
      rw [generator96_value]
      exact h96.le
    · change 0 ≤ value x table97
      rw [generator97_value]
      exact h97.le
    · change 0 ≤ value x table98
      rw [generator98_value]
      exact h98.le
  have hs (i : Fin 23) (hi : strict1 i = true) : 0 < value x (tables1 i) := by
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
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · exact h84
    · exact h85
    · change 0 < value x table86
      rw [generator86_value]
      exact h86
    · change 0 < value x table87
      rw [generator87_value]
      exact h87
    · change 0 < value x table88
      rw [generator88_value]
      exact h88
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
    · change false = true at hi
      cases hi
    · change 0 < value x table96
      rw [generator96_value]
      exact h96
    · change 0 < value x table97
      rw [generator97_value]
      exact h97
    · change 0 < value x table98
      rw [generator98_value]
      exact h98
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact translated_product_pos 0 4 (fun j => .table (tables1 j)) strict1 _ certificate1
    (by decide +kernel) (by decide +kernel) x hx hbound hg hs

/-- Strict budget positivity for the five-axis fractional crossed-pair section. -/
theorem evaluate_pos : PositiveOnBudget (axes 37) (terms 37) := by
  intro U x hx hc
  rcases lt_or_ge (x 0) 1 with h | h
  · exact row_0 U x hx hc h
  · exact row_1 U x hx hc h

end OMA.MDO4.FiveChamberFractional
