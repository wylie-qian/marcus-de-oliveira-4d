import MDO4.FiveChamberCoordinates
import MDO4.FiveSectionData
import MDO4.NineMaximizers

/-! Ordered five-axis certificates rendered by `FiveChamberOrder.py`. -/

namespace OMA.MDO4.FiveChamberOrder

open scoped BigOperators Matrix
open SectionPolynomial (Term polynomial)
open SectionExpression (Expr)
open FiveChamberCertificate (Certificate coordinate coordinate_value)
open FiveChamberGenerators
open FiveChamberCoordinates
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open FiveSectionData (axes terms)
open SectionEmbedding (liftTable)
open SectionFactorBudget (PositiveOnBudget)

private def divisor1 : List (Term 3) := [⟨1, ![0, 0, 0]⟩,
    ⟨1, ![0, 0, 1]⟩,
    ⟨1, ![1, 0, 0]⟩,
    ⟨1, ![1, 0, 1]⟩,
    ⟨-1, ![1, 1, 0]⟩,
    ⟨-1, ![1, 1, 1]⟩,
    ⟨1, ![2, 0, 1]⟩,
    ⟨-1, ![2, 1, 0]⟩]

private def quotient1 : List (Term 3) := [⟨1, ![0, 0, 0]⟩,
    ⟨1, ![0, 0, 1]⟩,
    ⟨1, ![0, 1, 0]⟩,
    ⟨1, ![0, 1, 1]⟩]

private theorem divisor1_pos : PositiveOnBudget (TripleSectionData.axes 3) divisor1 :=
  SectionFactorBudget.positive_factor _ (TripleSectionData.terms 3) _ quotient1
    (fun U => ThreeAxisBudget.evaluate_pos U 3) (by decide +kernel) (by decide +kernel)

private def divisor4 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨2, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0]⟩,
    ⟨1, ![0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 1]⟩,
    ⟨2, ![0, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 1, 1]⟩,
    ⟨1, ![0, 1, 2, 0]⟩,
    ⟨1, ![1, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 1]⟩,
    ⟨2, ![1, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 2, 0]⟩,
    ⟨-1, ![1, 0, 2, 1]⟩,
    ⟨1, ![1, 1, 1, 0]⟩,
    ⟨1, ![1, 1, 2, 0]⟩,
    ⟨-1, ![1, 2, 0, 0]⟩,
    ⟨-1, ![1, 2, 0, 1]⟩,
    ⟨-1, ![1, 2, 1, 0]⟩,
    ⟨1, ![2, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 1, 1]⟩,
    ⟨-1, ![2, 1, 0, 0]⟩,
    ⟨1, ![2, 1, 0, 1]⟩,
    ⟨-1, ![2, 1, 1, 0]⟩,
    ⟨1, ![2, 1, 1, 1]⟩,
    ⟨-1, ![2, 2, 0, 0]⟩,
    ⟨-1, ![2, 2, 1, 0]⟩]

private def quotient4 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 1, 0]⟩]

private theorem divisor4_pos : PositiveOnBudget (FourSectionData.axes 6) divisor4 :=
  SectionFactorBudget.positive_factor _ (FourSectionData.terms 6) _ quotient4
    (fun U => NineMaximizers.evaluate_pos_table U 6) (by decide +kernel) (by decide +kernel)

private def divisor21 : List (Term 3) := [⟨1, ![0, 0, 0]⟩,
    ⟨1, ![0, 0, 1]⟩,
    ⟨1, ![1, 0, 0]⟩,
    ⟨1, ![1, 0, 1]⟩,
    ⟨-1, ![1, 1, 0]⟩,
    ⟨-1, ![1, 1, 1]⟩,
    ⟨1, ![2, 0, 1]⟩,
    ⟨-1, ![2, 1, 0]⟩]

private def quotient21 : List (Term 3) := [⟨1, ![0, 0, 0]⟩,
    ⟨1, ![0, 0, 1]⟩,
    ⟨1, ![0, 1, 0]⟩,
    ⟨1, ![0, 1, 1]⟩]

private theorem divisor21_pos : PositiveOnBudget (TripleSectionData.axes 3) divisor21 :=
  SectionFactorBudget.positive_factor _ (TripleSectionData.terms 3) _ quotient21
    (fun U => ThreeAxisBudget.evaluate_pos U 3) (by decide +kernel) (by decide +kernel)

private def divisor22 : List (Term 3) := [⟨1, ![0, 0, 0]⟩,
    ⟨1, ![0, 0, 1]⟩,
    ⟨1, ![0, 1, 0]⟩,
    ⟨1, ![1, 0, 0]⟩,
    ⟨1, ![1, 0, 1]⟩,
    ⟨1, ![1, 1, 0]⟩,
    ⟨-1, ![1, 1, 1]⟩,
    ⟨1, ![2, 0, 1]⟩]

private def quotient22 : List (Term 3) := [⟨1, ![0, 0, 0]⟩,
    ⟨1, ![0, 0, 1]⟩,
    ⟨2, ![0, 1, 0]⟩,
    ⟨1, ![0, 1, 1]⟩,
    ⟨1, ![0, 2, 0]⟩]

private theorem divisor22_pos : PositiveOnBudget (TripleSectionData.axes 8) divisor22 :=
  SectionFactorBudget.positive_factor _ (TripleSectionData.terms 8) _ quotient22
    (fun U => ThreeAxisBudget.evaluate_pos U 8) (by decide +kernel) (by decide +kernel)

private def divisor23 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨2, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0]⟩,
    ⟨1, ![0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 1]⟩,
    ⟨2, ![0, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 1, 1]⟩,
    ⟨1, ![0, 1, 2, 0]⟩,
    ⟨1, ![1, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 1]⟩,
    ⟨2, ![1, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 2, 0]⟩,
    ⟨-1, ![1, 0, 2, 1]⟩,
    ⟨1, ![1, 1, 1, 0]⟩,
    ⟨1, ![1, 1, 2, 0]⟩,
    ⟨-1, ![1, 2, 0, 0]⟩,
    ⟨-1, ![1, 2, 0, 1]⟩,
    ⟨-1, ![1, 2, 1, 0]⟩,
    ⟨1, ![2, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 1, 1]⟩,
    ⟨-1, ![2, 1, 0, 0]⟩,
    ⟨1, ![2, 1, 0, 1]⟩,
    ⟨-1, ![2, 1, 1, 0]⟩,
    ⟨1, ![2, 1, 1, 1]⟩,
    ⟨-1, ![2, 2, 0, 0]⟩,
    ⟨-1, ![2, 2, 1, 0]⟩]

private def quotient23 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 1, 0]⟩]

private theorem divisor23_pos : PositiveOnBudget (FourSectionData.axes 6) divisor23 :=
  SectionFactorBudget.positive_factor _ (FourSectionData.terms 6) _ quotient23
    (fun U => NineMaximizers.evaluate_pos_table U 6) (by decide +kernel) (by decide +kernel)

private def divisor39 : List (Term 3) := [⟨1, ![0, 0, 0]⟩,
    ⟨1, ![0, 0, 1]⟩,
    ⟨-1, ![1, 1, 0]⟩]

private def quotient39 : List (Term 3) := [⟨1, ![0, 0, 0]⟩,
    ⟨2, ![0, 0, 1]⟩,
    ⟨1, ![0, 0, 2]⟩,
    ⟨1, ![0, 1, 0]⟩,
    ⟨2, ![0, 1, 1]⟩,
    ⟨1, ![0, 1, 2]⟩,
    ⟨1, ![1, 0, 0]⟩,
    ⟨2, ![1, 0, 1]⟩,
    ⟨1, ![1, 0, 2]⟩,
    ⟨1, ![1, 1, 0]⟩,
    ⟨2, ![1, 1, 1]⟩,
    ⟨1, ![1, 1, 2]⟩]

private theorem divisor39_pos : PositiveOnBudget (TripleSectionData.axes 1) divisor39 :=
  SectionFactorBudget.positive_factor _ (TripleSectionData.terms 1) _ quotient39
    (fun U => ThreeAxisBudget.evaluate_pos U 1) (by decide +kernel) (by decide +kernel)

private def divisor44 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 1]⟩,
    ⟨2, ![0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 1]⟩,
    ⟨1, ![0, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 1, 1]⟩,
    ⟨1, ![0, 2, 0, 0]⟩,
    ⟨1, ![0, 2, 1, 1]⟩,
    ⟨1, ![1, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 1, 1]⟩,
    ⟨2, ![1, 1, 0, 0]⟩,
    ⟨1, ![1, 1, 1, 0]⟩,
    ⟨-1, ![1, 1, 1, 1]⟩,
    ⟨1, ![1, 2, 0, 0]⟩,
    ⟨-1, ![1, 2, 0, 1]⟩,
    ⟨1, ![2, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 1, 1]⟩,
    ⟨1, ![2, 1, 0, 1]⟩]

private def quotient44 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 1]⟩,
    ⟨1, ![0, 1, 0, 0]⟩]

private theorem divisor44_pos : PositiveOnBudget (FourSectionData.axes 21) divisor44 :=
  SectionFactorBudget.positive_factor _ (FourSectionData.terms 21) _ quotient44
    (fun U => NineMaximizers.evaluate_pos_table U 21) (by decide +kernel) (by decide +kernel)

private def divisor55 : List (Term 3) := [⟨1, ![0, 0, 0]⟩,
    ⟨1, ![0, 0, 1]⟩,
    ⟨1, ![0, 1, 0]⟩,
    ⟨1, ![1, 0, 0]⟩,
    ⟨1, ![1, 0, 1]⟩,
    ⟨1, ![1, 1, 0]⟩,
    ⟨-1, ![1, 1, 1]⟩,
    ⟨1, ![2, 0, 1]⟩]

private def quotient55 : List (Term 3) := [⟨1, ![0, 0, 0]⟩,
    ⟨1, ![0, 0, 1]⟩,
    ⟨2, ![0, 1, 0]⟩,
    ⟨1, ![0, 1, 1]⟩,
    ⟨1, ![0, 2, 0]⟩]

private theorem divisor55_pos : PositiveOnBudget (TripleSectionData.axes 8) divisor55 :=
  SectionFactorBudget.positive_factor _ (TripleSectionData.terms 8) _ quotient55
    (fun U => ThreeAxisBudget.evaluate_pos U 8) (by decide +kernel) (by decide +kernel)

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

private def divisor99 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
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

private def quotient99 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨1, ![0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 1]⟩]

private theorem divisor99_pos : PositiveOnBudget (FourSectionData.axes 28) divisor99 :=
  SectionFactorBudget.positive_factor _ (FourSectionData.terms 28) _ quotient99
    (fun U => NineMaximizers.evaluate_pos_table U 28) (by decide +kernel) (by decide +kernel)

private def divisor105 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 1]⟩,
    ⟨1, ![0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0]⟩,
    ⟨2, ![1, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 1, 1]⟩,
    ⟨2, ![1, 1, 0, 0]⟩,
    ⟨-1, ![1, 1, 0, 1]⟩,
    ⟨1, ![1, 1, 1, 0]⟩,
    ⟨-1, ![1, 1, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 0]⟩,
    ⟨1, ![2, 0, 1, 1]⟩,
    ⟨1, ![2, 1, 0, 0]⟩,
    ⟨-1, ![2, 1, 0, 1]⟩]

private def quotient105 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 1]⟩,
    ⟨2, ![0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 1]⟩,
    ⟨2, ![0, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 1, 1]⟩,
    ⟨1, ![0, 2, 0, 0]⟩,
    ⟨1, ![0, 2, 1, 0]⟩,
    ⟨1, ![1, 0, 0, 0]⟩,
    ⟨2, ![1, 1, 0, 0]⟩,
    ⟨1, ![1, 2, 0, 0]⟩]

private theorem divisor105_pos : PositiveOnBudget (FourSectionData.axes 37) divisor105 :=
  SectionFactorBudget.positive_factor _ (FourSectionData.terms 37) _ quotient105
    (fun U => NineMaximizers.evaluate_pos_table U 37) (by decide +kernel) (by decide +kernel)

private def generator19_0 : Expr 5 := slack 1 0

private def faceMap19_1 : Fin 3 → Fin 5 := ![0, 1, 3]

private def generator19_1 : Expr 5 := .table (liftTable faceMap19_1 divisor1)

private def faceMap19_4 : Fin 4 → Fin 5 := ![0, 1, 2, 3]

private def generator19_4 : Expr 5 := .table (liftTable faceMap19_4 divisor4)

private def faceMap19_21 : Fin 3 → Fin 5 := ![1, 0, 4]

private def generator19_21 : Expr 5 := .table (liftTable faceMap19_21 divisor21)

private def faceMap19_22 : Fin 3 → Fin 5 := ![0, 2, 3]

private def generator19_22 : Expr 5 := .table (liftTable faceMap19_22 divisor22)

private def faceMap19_23 : Fin 4 → Fin 5 := ![1, 0, 2, 4]

private def generator19_23 : Expr 5 := .table (liftTable faceMap19_23 divisor23)

private def generator19_24 : Expr 5 := differenceSquare 0 1 (1) (2)

private def generator19_25 : Expr 5 := differenceSquare 0 2 (1) (2)

private def generator19_26 : Expr 5 := differenceSquare 0 2 (2) (1)

private def generator19_27 : Expr 5 := differenceSquare 1 2 (1) (2)

private def generator19_28 : Expr 5 := differenceSquare 1 2 (2) (1)

private def generator19_29 : Expr 5 := differenceSquare 1 3 (2) (1)

private def generator19_30 : Expr 5 := differenceSquare 2 4 (1) (2)

private def generator19_31 : Expr 5 := .mul generator19_0 generator19_22

private def generator19_32 : Expr 5 := .mul generator19_0 generator19_27

private def generator19_33 : Expr 5 := differenceSquare 1 4 (2) (1)

private def generator19_34 : Expr 5 := .mul generator19_0 generator19_33

private def generator19_35 : Expr 5 := differenceSquare 2 4 (2) (1)

private def generator19_36 : Expr 5 := .mul generator19_0 generator19_35

private def generator19_37 : Expr 5 := differenceSquare 3 4 (2) (1)

private def generator19_38 : Expr 5 := .mul generator19_0 generator19_37

private def faceMap19_39 : Fin 3 → Fin 5 := ![0, 1, 2]

private def generator19_39 : Expr 5 := .table (liftTable faceMap19_39 divisor39)

private def generator19_40 : Expr 5 := replace 0 (coordinate 4) generator19_39

private def generator19_41 : Expr 5 := .mul generator19_0 generator19_40

private def generator19_42 : Expr 5 := .mul generator19_39 generator19_39

private def generator19_43 : Expr 5 := .mul generator19_39 generator19_22

private def faceMap19_44 : Fin 4 → Fin 5 := ![0, 2, 4, 3]

private def generator19_44 : Expr 5 := .table (liftTable faceMap19_44 divisor44)

private def generator19_45 : Expr 5 := .mul generator19_39 generator19_44

private def generator19_46 : Expr 5 := differenceSquare 1 3 (1) (2)

private def generator19_47 : Expr 5 := .mul generator19_25 generator19_46

private def generator19_48 : Expr 5 := .mul generator19_26 generator19_46

private def generator19_49 : Expr 5 := differenceSquare 0 4 (1) (2)

private def generator19_50 : Expr 5 := .mul generator19_49 generator19_33

private def generator19_51 : Expr 5 := replace 0 (coordinate 4) generator19_0

private def generator19_52 : Expr 5 := .mul generator19_27 generator19_51

private def generator19_53 : Expr 5 := differenceSquare 2 3 (2) (1)

private def generator19_54 : Expr 5 := .mul generator19_53 generator19_51

private def faceMap19_55 : Fin 3 → Fin 5 := ![1, 2, 4]

private def generator19_55 : Expr 5 := .table (liftTable faceMap19_55 divisor55)

private def generator19_56 : Expr 5 := differenceSquare 0 1 (2) (1)

private def generator19_57 : Expr 5 := differenceSquare 0 4 (2) (1)

private def generator19_58 : Expr 5 := .mul generator19_0 generator19_0

private def generator19_59 : Expr 5 := differenceSquare 0 3 (2) (1)

private def generator19_60 : Expr 5 := .mul generator19_0 generator19_59

private def generator19_61 : Expr 5 := .mul generator19_0 generator19_49

private def generator19_62 : Expr 5 := differenceSquare 1 4 (1) (2)

private def generator19_63 : Expr 5 := .mul generator19_0 generator19_62

private def generator19_64 : Expr 5 := .mul generator19_0 generator19_30

private def generator19_65 : Expr 5 := differenceSquare 3 4 (1) (2)

private def generator19_66 : Expr 5 := .mul generator19_0 generator19_65

private def generator19_67 : Expr 5 := .mul generator19_39 generator19_55

private def generator19_68 : Expr 5 := .mul generator19_39 generator19_56

private def generator19_69 : Expr 5 := .mul generator19_39 generator19_27

private def generator19_70 : Expr 5 := .mul generator19_24 generator19_49

private def generator19_71 : Expr 5 := .mul generator19_56 generator19_49

private def generator19_72 : Expr 5 := .mul generator19_26 generator19_49

private def generator19_73 : Expr 5 := differenceSquare 0 3 (1) (2)

private def generator19_74 : Expr 5 := .mul generator19_73 generator19_57

private def generator19_75 : Expr 5 := differenceSquare 1 2 (1) (1)

private def generator19_76 : Expr 5 := .mul generator19_49 generator19_75

private def generator19_77 : Expr 5 := .mul generator19_49 generator19_27

private def generator19_78 : Expr 5 := .mul generator19_49 generator19_28

private def generator19_79 : Expr 5 := .mul generator19_49 generator19_46

private def generators19_0 : Fin 27 → Expr 5 := ![generator19_0, generator19_1, generator19_4, generator19_21, generator19_22, generator19_23, generator19_24, generator19_25, generator19_26, generator19_27, generator19_28, generator19_29, generator19_30, generator19_31, generator19_32, generator19_34, generator19_36, generator19_38, generator19_41, generator19_42, generator19_43, generator19_45, generator19_47, generator19_48, generator19_50, generator19_52, generator19_54]
private def strict19_0 : Fin 27 → Bool := ![true, true, true, true, true, true, false, false, false, false, false, false, false, true, false, false, false, false, true, true, true, true, false, false, false, false, false]
private def certificate19_0 : List (Certificate 5 27) := [
  ⟨[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨2, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 0, 2]⟩,
    ⟨2, ![0, 0, 0, 1, 0]⟩,
    ⟨4, ![0, 0, 0, 1, 1]⟩,
    ⟨2, ![0, 0, 0, 1, 2]⟩,
    ⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨2, ![0, 0, 0, 2, 1]⟩,
    ⟨1, ![0, 0, 0, 2, 2]⟩,
    ⟨3, ![0, 0, 1, 0, 0]⟩,
    ⟨4, ![0, 0, 1, 0, 1]⟩,
    ⟨1, ![0, 0, 1, 0, 2]⟩,
    ⟨4, ![0, 0, 1, 1, 0]⟩,
    ⟨6, ![0, 0, 1, 1, 1]⟩,
    ⟨2, ![0, 0, 1, 1, 2]⟩,
    ⟨1, ![0, 0, 1, 2, 0]⟩,
    ⟨2, ![0, 0, 1, 2, 1]⟩,
    ⟨1, ![0, 0, 1, 2, 2]⟩,
    ⟨3, ![0, 0, 2, 0, 0]⟩,
    ⟨2, ![0, 0, 2, 0, 1]⟩,
    ⟨2, ![0, 0, 2, 1, 0]⟩,
    ⟨3, ![0, 0, 2, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 1, 2]⟩,
    ⟨1, ![0, 0, 2, 2, 1]⟩,
    ⟨1, ![0, 0, 2, 2, 2]⟩,
    ⟨1, ![0, 0, 3, 0, 0]⟩,
    ⟨1, ![0, 0, 3, 1, 1]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 0, 1]⟩,
    ⟨1, ![0, 1, 0, 0, 2]⟩,
    ⟨2, ![0, 1, 0, 1, 0]⟩,
    ⟨4, ![0, 1, 0, 1, 1]⟩,
    ⟨2, ![0, 1, 0, 1, 2]⟩,
    ⟨1, ![0, 1, 0, 2, 0]⟩,
    ⟨2, ![0, 1, 0, 2, 1]⟩,
    ⟨1, ![0, 1, 0, 2, 2]⟩,
    ⟨3, ![0, 1, 1, 0, 0]⟩,
    ⟨3, ![0, 1, 1, 0, 1]⟩,
    ⟨4, ![0, 1, 1, 1, 0]⟩,
    ⟨3, ![0, 1, 1, 1, 1]⟩,
    ⟨-1, ![0, 1, 1, 1, 2]⟩,
    ⟨1, ![0, 1, 1, 2, 0]⟩,
    ⟨-1, ![0, 1, 1, 2, 2]⟩,
    ⟨3, ![0, 1, 2, 0, 0]⟩,
    ⟨-1, ![0, 1, 2, 0, 2]⟩,
    ⟨2, ![0, 1, 2, 1, 0]⟩,
    ⟨-1, ![0, 1, 2, 1, 1]⟩,
    ⟨-1, ![0, 1, 2, 1, 2]⟩,
    ⟨1, ![0, 1, 3, 0, 0]⟩,
    ⟨-1, ![0, 1, 3, 0, 1]⟩,
    ⟨1, ![0, 2, 0, 0, 1]⟩,
    ⟨1, ![0, 2, 0, 0, 2]⟩,
    ⟨2, ![0, 2, 0, 1, 1]⟩,
    ⟨2, ![0, 2, 0, 1, 2]⟩,
    ⟨1, ![0, 2, 0, 2, 1]⟩,
    ⟨1, ![0, 2, 0, 2, 2]⟩,
    ⟨2, ![0, 2, 1, 0, 1]⟩,
    ⟨1, ![0, 2, 1, 0, 2]⟩,
    ⟨2, ![0, 2, 1, 1, 1]⟩,
    ⟨1, ![0, 2, 1, 1, 2]⟩,
    ⟨1, ![0, 2, 2, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨2, ![1, 0, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 2]⟩,
    ⟨2, ![1, 0, 0, 1, 0]⟩,
    ⟨4, ![1, 0, 0, 1, 1]⟩,
    ⟨2, ![1, 0, 0, 1, 2]⟩,
    ⟨1, ![1, 0, 0, 2, 0]⟩,
    ⟨2, ![1, 0, 0, 2, 1]⟩,
    ⟨1, ![1, 0, 0, 2, 2]⟩,
    ⟨3, ![1, 0, 1, 0, 0]⟩,
    ⟨4, ![1, 0, 1, 0, 1]⟩,
    ⟨1, ![1, 0, 1, 0, 2]⟩,
    ⟨3, ![1, 0, 1, 1, 0]⟩,
    ⟨3, ![1, 0, 1, 1, 1]⟩,
    ⟨-1, ![1, 0, 1, 2, 1]⟩,
    ⟨-1, ![1, 0, 1, 2, 2]⟩,
    ⟨3, ![1, 0, 2, 0, 0]⟩,
    ⟨2, ![1, 0, 2, 0, 1]⟩,
    ⟨-1, ![1, 0, 2, 1, 1]⟩,
    ⟨-1, ![1, 0, 2, 2, 0]⟩,
    ⟨-1, ![1, 0, 2, 2, 1]⟩,
    ⟨1, ![1, 0, 3, 0, 0]⟩,
    ⟨-1, ![1, 0, 3, 1, 0]⟩,
    ⟨-1, ![1, 1, 0, 1, 1]⟩,
    ⟨-1, ![1, 1, 0, 1, 2]⟩,
    ⟨-1, ![1, 1, 0, 2, 1]⟩,
    ⟨-1, ![1, 1, 0, 2, 2]⟩,
    ⟨1, ![1, 1, 1, 0, 0]⟩,
    ⟨1, ![1, 1, 1, 0, 1]⟩,
    ⟨1, ![1, 1, 1, 1, 0]⟩,
    ⟨2, ![1, 1, 2, 0, 0]⟩,
    ⟨1, ![1, 1, 2, 0, 1]⟩,
    ⟨1, ![1, 1, 2, 1, 0]⟩,
    ⟨1, ![1, 1, 3, 0, 0]⟩,
    ⟨-1, ![1, 2, 0, 0, 0]⟩,
    ⟨1, ![1, 2, 0, 0, 2]⟩,
    ⟨-2, ![1, 2, 0, 1, 0]⟩,
    ⟨-1, ![1, 2, 0, 1, 1]⟩,
    ⟨1, ![1, 2, 0, 1, 2]⟩,
    ⟨-1, ![1, 2, 0, 2, 0]⟩,
    ⟨-1, ![1, 2, 0, 2, 1]⟩,
    ⟨-2, ![1, 2, 1, 0, 0]⟩,
    ⟨1, ![1, 2, 1, 0, 1]⟩,
    ⟨1, ![1, 2, 1, 0, 2]⟩,
    ⟨-2, ![1, 2, 1, 1, 0]⟩,
    ⟨-1, ![1, 2, 2, 0, 0]⟩,
    ⟨1, ![1, 2, 2, 0, 1]⟩,
    ⟨1, ![2, 0, 0, 1, 0]⟩,
    ⟨2, ![2, 0, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 1, 2]⟩,
    ⟨1, ![2, 0, 0, 2, 0]⟩,
    ⟨2, ![2, 0, 0, 2, 1]⟩,
    ⟨1, ![2, 0, 0, 2, 2]⟩,
    ⟨2, ![2, 0, 1, 1, 0]⟩,
    ⟨2, ![2, 0, 1, 1, 1]⟩,
    ⟨1, ![2, 0, 1, 2, 0]⟩,
    ⟨1, ![2, 0, 1, 2, 1]⟩,
    ⟨1, ![2, 0, 2, 1, 0]⟩,
    ⟨-1, ![2, 1, 0, 0, 0]⟩,
    ⟨-2, ![2, 1, 0, 0, 1]⟩,
    ⟨-1, ![2, 1, 0, 0, 2]⟩,
    ⟨-1, ![2, 1, 0, 1, 1]⟩,
    ⟨-1, ![2, 1, 0, 1, 2]⟩,
    ⟨1, ![2, 1, 0, 2, 0]⟩,
    ⟨1, ![2, 1, 0, 2, 1]⟩,
    ⟨-2, ![2, 1, 1, 0, 0]⟩,
    ⟨-2, ![2, 1, 1, 0, 1]⟩,
    ⟨1, ![2, 1, 1, 1, 0]⟩,
    ⟨1, ![2, 1, 1, 2, 0]⟩,
    ⟨-1, ![2, 1, 2, 0, 0]⟩,
    ⟨1, ![2, 1, 2, 1, 0]⟩,
    ⟨-1, ![2, 2, 0, 0, 0]⟩,
    ⟨-1, ![2, 2, 0, 0, 1]⟩,
    ⟨-1, ![2, 2, 0, 1, 0]⟩,
    ⟨-1, ![2, 2, 0, 1, 1]⟩,
    ⟨-2, ![2, 2, 1, 0, 0]⟩,
    ⟨-1, ![2, 2, 1, 0, 1]⟩,
    ⟨-1, ![2, 2, 1, 1, 0]⟩,
    ⟨-1, ![2, 2, 2, 0, 0]⟩],
   [⟨2552304, ![0, 0, 0, 0, 0]⟩],
   [⟨55536, ![0, 0, 0, 0, 1]⟩,
    ⟨7703904, ![0, 0, 0, 1, 1]⟩,
    ⟨12799968, ![0, 0, 0, 1, 2]⟩,
    ⟨7627008, ![0, 0, 0, 1, 3]⟩,
    ⟨2505072, ![0, 0, 0, 1, 4]⟩,
    ⟨5096064, ![0, 0, 0, 2, 1]⟩,
    ⟨7648368, ![0, 0, 0, 2, 2]⟩,
    ⟨2975388, ![0, 0, 0, 2, 3]⟩,
    ⟨1248117, ![0, 0, 0, 2, 4]⟩,
    ⟨111072, ![0, 0, 1, 0, 1]⟩,
    ⟨64080, ![0, 0, 1, 0, 2]⟩,
    ⟨8544, ![0, 0, 1, 0, 3]⟩,
    ⟨8353728, ![0, 0, 1, 1, 1]⟩,
    ⟨10209216, ![0, 0, 1, 1, 2]⟩,
    ⟨2552304, ![0, 0, 1, 2, 1]⟩,
    ⟨2552304, ![0, 0, 1, 2, 2]⟩,
    ⟨55536, ![0, 0, 2, 0, 2]⟩,
    ⟨786528, ![0, 0, 2, 1, 1]⟩,
    ⟨2552304, ![0, 0, 2, 1, 2]⟩,
    ⟨2511186, ![0, 1, 0, 0, 1]⟩,
    ⟨1820244, ![0, 1, 0, 0, 2]⟩,
    ⟨10159554, ![0, 1, 0, 1, 1]⟩,
    ⟨7440162, ![0, 1, 0, 1, 2]⟩,
    ⟨2543760, ![0, 1, 0, 2, 1]⟩,
    ⟨2543760, ![0, 1, 0, 2, 2]⟩,
    ⟨8544, ![0, 1, 0, 2, 3]⟩,
    ⟨1703616, ![0, 1, 1, 0, 0]⟩,
    ⟨7578624, ![0, 1, 1, 0, 1]⟩,
    ⟨2402784, ![0, 1, 1, 0, 2]⟩,
    ⟨1703616, ![0, 1, 1, 1, 0]⟩,
    ⟨9043440, ![0, 1, 1, 1, 1]⟩,
    ⟨4250046, ![0, 1, 2, 0, 0]⟩,
    ⟨4174752, ![0, 1, 2, 0, 1]⟩,
    ⟨2502588, ![0, 1, 2, 1, 0]⟩,
    ⟨2552304, ![0, 1, 3, 0, 0]⟩,
    ⟨2544294, ![0, 2, 0, 0, 1]⟩,
    ⟨2601966, ![0, 2, 0, 0, 2]⟩,
    ⟨532464, ![0, 2, 0, 0, 3]⟩,
    ⟨4702920, ![0, 2, 0, 1, 1]⟩,
    ⟨3546720, ![0, 2, 0, 1, 2]⟩,
    ⟨563904, ![0, 2, 0, 1, 3]⟩,
    ⟨8544, ![0, 2, 0, 2, 1]⟩,
    ⟨5104608, ![0, 2, 1, 0, 1]⟩,
    ⟨2169360, ![0, 2, 1, 0, 2]⟩,
    ⟨5104608, ![0, 2, 1, 1, 1]⟩,
    ⟨911376, ![0, 2, 1, 1, 2]⟩,
    ⟨1312560, ![0, 2, 2, 0, 1]⟩,
    ⟨49716, ![0, 2, 2, 1, 1]⟩,
    ⟨8010, ![0, 3, 0, 0, 2]⟩,
    ⟨401688, ![0, 3, 0, 1, 2]⟩,
    ⟨7703904, ![1, 0, 0, 1, 1]⟩,
    ⟨10294656, ![1, 0, 0, 1, 2]⟩,
    ⟨5164896, ![1, 0, 0, 1, 3]⟩,
    ⟨5104608, ![1, 0, 0, 2, 1]⟩,
    ⟨3398472, ![1, 0, 0, 2, 2]⟩,
    ⟨2541090, ![1, 0, 0, 2, 3]⟩,
    ⟨55536, ![1, 0, 1, 0, 1]⟩,
    ⟨8544, ![1, 0, 1, 0, 2]⟩,
    ⟨5104608, ![1, 0, 1, 1, 1]⟩,
    ⟨55536, ![1, 0, 2, 0, 1]⟩,
    ⟨2335620, ![1, 1, 0, 0, 1]⟩,
    ⟨5874, ![1, 1, 0, 1, 0]⟩,
    ⟨3714180, ![1, 1, 0, 1, 1]⟩,
    ⟨3827232, ![1, 1, 0, 1, 2]⟩,
    ⟨2381424, ![1, 1, 0, 1, 3]⟩,
    ⟨2560848, ![1, 1, 0, 2, 2]⟩,
    ⟨1703616, ![1, 1, 1, 0, 0]⟩,
    ⟨2449776, ![1, 1, 1, 0, 1]⟩,
    ⟨4905744, ![1, 1, 1, 1, 1]⟩,
    ⟨2509584, ![1, 1, 1, 1, 2]⟩,
    ⟨4255920, ![1, 1, 2, 0, 0]⟩,
    ⟨198864, ![1, 1, 2, 1, 0]⟩,
    ⟨808848, ![1, 1, 2, 1, 1]⟩,
    ⟨2552304, ![1, 1, 3, 0, 0]⟩,
    ⟨2587548, ![1, 2, 0, 0, 1]⟩,
    ⟨532464, ![1, 2, 0, 0, 2]⟩,
    ⟨2169360, ![1, 2, 1, 0, 1]⟩,
    ⟨89712, ![1, 2, 1, 0, 2]⟩,
    ⟨2599296, ![2, 0, 0, 1, 1]⟩,
    ⟨2505072, ![2, 0, 0, 1, 2]⟩,
    ⟨423084, ![2, 0, 0, 2, 1]⟩,
    ⟨1270545, ![2, 0, 0, 2, 2]⟩,
    ⟨1908354, ![2, 1, 0, 1, 0]⟩,
    ⟨6348720, ![2, 1, 0, 1, 1]⟩,
    ⟨4831200, ![2, 1, 0, 1, 2]⟩,
    ⟨2552304, ![2, 1, 0, 2, 1]⟩,
    ⟨2353440, ![2, 1, 1, 1, 0]⟩,
    ⟨5151600, ![2, 1, 1, 1, 1]⟩,
    ⟨938880, ![2, 2, 0, 1, 0]⟩,
    ⟨330864, ![2, 2, 0, 1, 1]⟩,
    ⟨1902480, ![3, 1, 0, 1, 0]⟩,
    ⟨2449776, ![3, 1, 0, 1, 1]⟩,
    ⟨2552304, ![3, 1, 1, 1, 0]⟩,
    ⟨894768, ![3, 2, 0, 1, 0]⟩],
   [⟨⟨5874, ![0, 1, 0, 1, 0]⟩, 0⟩,
    ⟨⟨2287440, ![0, 1, 0, 2, 1]⟩, 0⟩,
    ⟨⟨797100, ![0, 1, 1, 0, 0]⟩, 0⟩,
    ⟨⟨49716, ![0, 1, 2, 1, 0]⟩, 0⟩,
    ⟨⟨52332, ![1, 0, 0, 0, 1]⟩, 0⟩,
    ⟨⟨52332, ![1, 0, 1, 0, 1]⟩, 0⟩,
    ⟨⟨108282, ![1, 1, 0, 0, 1]⟩, 0⟩,
    ⟨⟨808848, ![1, 1, 1, 0, 0]⟩, 0⟩,
    ⟨⟨894768, ![1, 1, 1, 1, 0]⟩, 0⟩,
    ⟨⟨2505312, ![1, 1, 2, 0, 0]⟩, 0⟩,
    ⟨⟨8544, ![0, 0, 0, 0, 2]⟩, 1⟩,
    ⟨⟨802974, ![0, 1, 0, 0, 0]⟩, 1⟩,
    ⟨⟨2552304, ![0, 1, 1, 0, 0]⟩, 1⟩,
    ⟨⟨8544, ![0, 0, 0, 2, 1]⟩, 3⟩,
    ⟨⟨5874, ![1, 1, 0, 0, 0]⟩, 3⟩,
    ⟨⟨2552304, ![0, 0, 1, 1, 1]⟩, 4⟩,
    ⟨⟨649824, ![0, 0, 0, 0, 0]⟩, 2⟩,
    ⟨⟨55536, ![0, 0, 0, 0, 1]⟩, 2⟩,
    ⟨⟨2552304, ![0, 0, 0, 1, 0]⟩, 2⟩,
    ⟨⟨2543760, ![0, 0, 0, 0, 1]⟩, 5⟩,
    ⟨⟨635940, ![0, 0, 0, 2, 1]⟩, 6⟩,
    ⟨⟨389339, ![0, 0, 0, 2, 2]⟩, 7⟩,
    ⟨⟨850248, ![0, 0, 0, 2, 1]⟩, 8⟩,
    ⟨⟨214561, ![0, 0, 0, 2, 2]⟩, 8⟩,
    ⟨⟨649824, ![0, 0, 1, 1, 1]⟩, 8⟩,
    ⟨⟨49716, ![1, 2, 0, 1, 0]⟩, 8⟩,
    ⟨⟨273408, ![1, 1, 0, 1, 1]⟩, 9⟩,
    ⟨⟨638076, ![0, 0, 0, 2, 2]⟩, 10⟩,
    ⟨⟨22428, ![0, 0, 1, 0, 3]⟩, 11⟩,
    ⟨⟨217128, ![0, 0, 2, 0, 1]⟩, 11⟩,
    ⟨⟨5607, ![0, 0, 0, 2, 2]⟩, 12⟩,
    ⟨⟨894768, ![0, 1, 0, 0, 0]⟩, 13⟩,
    ⟨⟨11748, ![0, 0, 0, 0, 1]⟩, 14⟩,
    ⟨⟨68352, ![0, 0, 0, 1, 1]⟩, 15⟩,
    ⟨⟨638076, ![0, 1, 0, 0, 0]⟩, 16⟩,
    ⟨⟨11748, ![1, 1, 0, 0, 0]⟩, 16⟩,
    ⟨⟨64080, ![0, 1, 0, 0, 1]⟩, 17⟩,
    ⟨⟨55536, ![0, 0, 0, 0, 2]⟩, 18⟩,
    ⟨⟨3204, ![1, 0, 0, 0, 1]⟩, 18⟩,
    ⟨⟨5874, ![0, 1, 0, 0, 0]⟩, 19⟩,
    ⟨⟨547296, ![0, 0, 0, 0, 1]⟩, 20⟩,
    ⟨⟨649824, ![0, 0, 1, 0, 0]⟩, 20⟩,
    ⟨⟨198864, ![0, 1, 0, 0, 0]⟩, 20⟩,
    ⟨⟨1902480, ![0, 0, 0, 0, 0]⟩, 21⟩,
    ⟨⟨88252, ![0, 0, 0, 0, 1]⟩, 22⟩,
    ⟨⟨8544, ![0, 0, 0, 0, 2]⟩, 22⟩,
    ⟨⟨18224, ![0, 0, 0, 0, 1]⟩, 23⟩,
    ⟨⟨38688, ![0, 0, 0, 1, 0]⟩, 24⟩,
    ⟨⟨2136, ![0, 0, 0, 0, 1]⟩, 25⟩,
    ⟨⟨128280, ![0, 0, 0, 1, 1]⟩, 25⟩,
    ⟨⟨8544, ![0, 1, 0, 0, 1]⟩, 26⟩]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem row19_0 (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes 19 i)) < -expectation (weight U) exceptional)
    (horder : x 4 ≤ x 0) : 0 < SectionBudget.evaluate x (polynomial (terms 19)) := by
  have h0 : 0 < (generator19_0).value x :=
    slack_pos U (axes 19) 1 0 (by decide) (by decide) (by decide) x hx hc
  have h1 : 0 < (generator19_1).value x :=
    lift_pos U 0 (TripleSectionData.axes 3) (axes 19) faceMap19_1
      (by decide +kernel) (by decide +kernel) divisor1 divisor1_pos x hx hc
  have h4 : 0 < (generator19_4).value x :=
    lift_pos U 0 (FourSectionData.axes 6) (axes 19) faceMap19_4
      (by decide +kernel) (by decide +kernel) divisor4 divisor4_pos x hx hc
  have h21 : 0 < (generator19_21).value x :=
    lift_pos U 2 (TripleSectionData.axes 3) (axes 19) faceMap19_21
      (by decide +kernel) (by decide +kernel) divisor21 divisor21_pos x hx hc
  have h22 : 0 < (generator19_22).value x :=
    lift_pos U 0 (TripleSectionData.axes 8) (axes 19) faceMap19_22
      (by decide +kernel) (by decide +kernel) divisor22 divisor22_pos x hx hc
  have h23 : 0 < (generator19_23).value x :=
    lift_pos U 2 (FourSectionData.axes 6) (axes 19) faceMap19_23
      (by decide +kernel) (by decide +kernel) divisor23 divisor23_pos x hx hc
  have h24 : 0 ≤ (generator19_24).value x :=
    differenceSquare_nonneg x 0 1 (1) (2)
  have h25 : 0 ≤ (generator19_25).value x :=
    differenceSquare_nonneg x 0 2 (1) (2)
  have h26 : 0 ≤ (generator19_26).value x :=
    differenceSquare_nonneg x 0 2 (2) (1)
  have h27 : 0 ≤ (generator19_27).value x :=
    differenceSquare_nonneg x 1 2 (1) (2)
  have h28 : 0 ≤ (generator19_28).value x :=
    differenceSquare_nonneg x 1 2 (2) (1)
  have h29 : 0 ≤ (generator19_29).value x :=
    differenceSquare_nonneg x 1 3 (2) (1)
  have h30 : 0 ≤ (generator19_30).value x :=
    differenceSquare_nonneg x 2 4 (1) (2)
  have h31 : 0 < (generator19_31).value x :=
    mul_pos h0 h22
  have h32 : 0 ≤ (generator19_32).value x :=
    mul_nonneg h0.le h27
  have h33 : 0 ≤ (generator19_33).value x :=
    differenceSquare_nonneg x 1 4 (2) (1)
  have h34 : 0 ≤ (generator19_34).value x :=
    mul_nonneg h0.le h33
  have h35 : 0 ≤ (generator19_35).value x :=
    differenceSquare_nonneg x 2 4 (2) (1)
  have h36 : 0 ≤ (generator19_36).value x :=
    mul_nonneg h0.le h35
  have h37 : 0 ≤ (generator19_37).value x :=
    differenceSquare_nonneg x 3 4 (2) (1)
  have h38 : 0 ≤ (generator19_38).value x :=
    mul_nonneg h0.le h37
  have h39 : 0 < (generator19_39).value x :=
    lift_pos U 0 (TripleSectionData.axes 1) (axes 19) faceMap19_39
      (by decide +kernel) (by decide +kernel) divisor39 divisor39_pos x hx hc
  have h40 : 0 < (generator19_40).value x := by
    let y := Function.update x 0 (x 4)
    obtain ⟨hy,hbudget⟩ := decrease_budget U (axes 19) 0 x hx (hx 4) horder hc
    rw [generator19_40, replace_value, coordinate_value]
    exact lift_pos U 0 (TripleSectionData.axes 1) (axes 19) faceMap19_39
      (by decide +kernel) (by decide +kernel) divisor39 divisor39_pos y hy hbudget
  have h41 : 0 < (generator19_41).value x :=
    mul_pos h0 h40
  have h42 : 0 < (generator19_42).value x :=
    mul_pos h39 h39
  have h43 : 0 < (generator19_43).value x :=
    mul_pos h39 h22
  have h44 : 0 < (generator19_44).value x :=
    lift_pos U 1 (FourSectionData.axes 21) (axes 19) faceMap19_44
      (by decide +kernel) (by decide +kernel) divisor44 divisor44_pos x hx hc
  have h45 : 0 < (generator19_45).value x :=
    mul_pos h39 h44
  have h46 : 0 ≤ (generator19_46).value x :=
    differenceSquare_nonneg x 1 3 (1) (2)
  have h47 : 0 ≤ (generator19_47).value x :=
    mul_nonneg h25 h46
  have h48 : 0 ≤ (generator19_48).value x :=
    mul_nonneg h26 h46
  have h49 : 0 ≤ (generator19_49).value x :=
    differenceSquare_nonneg x 0 4 (1) (2)
  have h50 : 0 ≤ (generator19_50).value x :=
    mul_nonneg h49 h33
  have h51 : 0 < (generator19_51).value x := by
    let y := Function.update x 0 (x 4)
    obtain ⟨hy,hbudget⟩ := decrease_budget U (axes 19) 0 x hx (hx 4) horder hc
    rw [generator19_51, replace_value, coordinate_value]
    exact slack_pos U (axes 19) 1 0 (by decide) (by decide) (by decide) y hy hbudget
  have h52 : 0 ≤ (generator19_52).value x :=
    mul_nonneg h27 h51.le
  have h53 : 0 ≤ (generator19_53).value x :=
    differenceSquare_nonneg x 2 3 (2) (1)
  have h54 : 0 ≤ (generator19_54).value x :=
    mul_nonneg h53 h51.le
  have hg (i : Fin 27) : 0 ≤ (generators19_0 i).value x := by
    fin_cases i
    · exact h0.le
    · exact h1.le
    · exact h4.le
    · exact h21.le
    · exact h22.le
    · exact h23.le
    · exact h24
    · exact h25
    · exact h26
    · exact h27
    · exact h28
    · exact h29
    · exact h30
    · exact h31.le
    · exact h32
    · exact h34
    · exact h36
    · exact h38
    · exact h41.le
    · exact h42.le
    · exact h43.le
    · exact h45.le
    · exact h47
    · exact h48
    · exact h50
    · exact h52
    · exact h54
  have hs (i : Fin 27) (hi : strict19_0 i = true) : 0 < (generators19_0 i).value x := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h4
    · exact h21
    · exact h22
    · exact h23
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
    · exact h31
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · exact h41
    · exact h42
    · exact h43
    · exact h45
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
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact ordered_product_pos 0 4 (by decide) 4 generators19_0 strict19_0 _ certificate19_0
    (by decide +kernel) (by decide +kernel) x hx horder hg hs

private def generators19_1 : Fin 32 → Expr 5 := ![generator19_0, generator19_1, generator19_22, generator19_23, generator19_24, generator19_27, generator19_28, generator19_31, generator19_32, generator19_37, generator19_42, generator19_46, generator19_55, generator19_56, generator19_57, generator19_58, generator19_60, generator19_61, generator19_63, generator19_64, generator19_66, generator19_67, generator19_68, generator19_69, generator19_70, generator19_71, generator19_72, generator19_74, generator19_76, generator19_77, generator19_78, generator19_79]
private def strict19_1 : Fin 32 → Bool := ![true, true, true, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false]
private def certificate19_1 : List (Certificate 5 32) := [
  ⟨[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨2, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 0, 2]⟩,
    ⟨2, ![0, 0, 0, 1, 0]⟩,
    ⟨4, ![0, 0, 0, 1, 1]⟩,
    ⟨2, ![0, 0, 0, 1, 2]⟩,
    ⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨2, ![0, 0, 0, 2, 1]⟩,
    ⟨1, ![0, 0, 0, 2, 2]⟩,
    ⟨3, ![0, 0, 1, 0, 0]⟩,
    ⟨4, ![0, 0, 1, 0, 1]⟩,
    ⟨1, ![0, 0, 1, 0, 2]⟩,
    ⟨4, ![0, 0, 1, 1, 0]⟩,
    ⟨6, ![0, 0, 1, 1, 1]⟩,
    ⟨2, ![0, 0, 1, 1, 2]⟩,
    ⟨1, ![0, 0, 1, 2, 0]⟩,
    ⟨2, ![0, 0, 1, 2, 1]⟩,
    ⟨1, ![0, 0, 1, 2, 2]⟩,
    ⟨3, ![0, 0, 2, 0, 0]⟩,
    ⟨2, ![0, 0, 2, 0, 1]⟩,
    ⟨2, ![0, 0, 2, 1, 0]⟩,
    ⟨3, ![0, 0, 2, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 1, 2]⟩,
    ⟨1, ![0, 0, 2, 2, 1]⟩,
    ⟨1, ![0, 0, 2, 2, 2]⟩,
    ⟨1, ![0, 0, 3, 0, 0]⟩,
    ⟨1, ![0, 0, 3, 1, 1]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 0, 1]⟩,
    ⟨1, ![0, 1, 0, 0, 2]⟩,
    ⟨2, ![0, 1, 0, 1, 0]⟩,
    ⟨4, ![0, 1, 0, 1, 1]⟩,
    ⟨2, ![0, 1, 0, 1, 2]⟩,
    ⟨1, ![0, 1, 0, 2, 0]⟩,
    ⟨2, ![0, 1, 0, 2, 1]⟩,
    ⟨1, ![0, 1, 0, 2, 2]⟩,
    ⟨3, ![0, 1, 1, 0, 0]⟩,
    ⟨3, ![0, 1, 1, 0, 1]⟩,
    ⟨4, ![0, 1, 1, 1, 0]⟩,
    ⟨3, ![0, 1, 1, 1, 1]⟩,
    ⟨-1, ![0, 1, 1, 1, 2]⟩,
    ⟨1, ![0, 1, 1, 2, 0]⟩,
    ⟨-1, ![0, 1, 1, 2, 2]⟩,
    ⟨3, ![0, 1, 2, 0, 0]⟩,
    ⟨-1, ![0, 1, 2, 0, 2]⟩,
    ⟨2, ![0, 1, 2, 1, 0]⟩,
    ⟨-1, ![0, 1, 2, 1, 1]⟩,
    ⟨-1, ![0, 1, 2, 1, 2]⟩,
    ⟨1, ![0, 1, 3, 0, 0]⟩,
    ⟨-1, ![0, 1, 3, 0, 1]⟩,
    ⟨1, ![0, 2, 0, 0, 1]⟩,
    ⟨1, ![0, 2, 0, 0, 2]⟩,
    ⟨2, ![0, 2, 0, 1, 1]⟩,
    ⟨2, ![0, 2, 0, 1, 2]⟩,
    ⟨1, ![0, 2, 0, 2, 1]⟩,
    ⟨1, ![0, 2, 0, 2, 2]⟩,
    ⟨2, ![0, 2, 1, 0, 1]⟩,
    ⟨1, ![0, 2, 1, 0, 2]⟩,
    ⟨2, ![0, 2, 1, 1, 1]⟩,
    ⟨1, ![0, 2, 1, 1, 2]⟩,
    ⟨1, ![0, 2, 2, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨2, ![1, 0, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 2]⟩,
    ⟨2, ![1, 0, 0, 1, 0]⟩,
    ⟨4, ![1, 0, 0, 1, 1]⟩,
    ⟨2, ![1, 0, 0, 1, 2]⟩,
    ⟨1, ![1, 0, 0, 2, 0]⟩,
    ⟨2, ![1, 0, 0, 2, 1]⟩,
    ⟨1, ![1, 0, 0, 2, 2]⟩,
    ⟨3, ![1, 0, 1, 0, 0]⟩,
    ⟨4, ![1, 0, 1, 0, 1]⟩,
    ⟨1, ![1, 0, 1, 0, 2]⟩,
    ⟨3, ![1, 0, 1, 1, 0]⟩,
    ⟨3, ![1, 0, 1, 1, 1]⟩,
    ⟨-1, ![1, 0, 1, 2, 1]⟩,
    ⟨-1, ![1, 0, 1, 2, 2]⟩,
    ⟨3, ![1, 0, 2, 0, 0]⟩,
    ⟨2, ![1, 0, 2, 0, 1]⟩,
    ⟨-1, ![1, 0, 2, 1, 1]⟩,
    ⟨-1, ![1, 0, 2, 2, 0]⟩,
    ⟨-1, ![1, 0, 2, 2, 1]⟩,
    ⟨1, ![1, 0, 3, 0, 0]⟩,
    ⟨-1, ![1, 0, 3, 1, 0]⟩,
    ⟨-1, ![1, 1, 0, 1, 1]⟩,
    ⟨-1, ![1, 1, 0, 1, 2]⟩,
    ⟨-1, ![1, 1, 0, 2, 1]⟩,
    ⟨-1, ![1, 1, 0, 2, 2]⟩,
    ⟨1, ![1, 1, 1, 0, 0]⟩,
    ⟨1, ![1, 1, 1, 0, 1]⟩,
    ⟨1, ![1, 1, 1, 1, 0]⟩,
    ⟨2, ![1, 1, 2, 0, 0]⟩,
    ⟨1, ![1, 1, 2, 0, 1]⟩,
    ⟨1, ![1, 1, 2, 1, 0]⟩,
    ⟨1, ![1, 1, 3, 0, 0]⟩,
    ⟨-1, ![1, 2, 0, 0, 0]⟩,
    ⟨1, ![1, 2, 0, 0, 2]⟩,
    ⟨-2, ![1, 2, 0, 1, 0]⟩,
    ⟨-1, ![1, 2, 0, 1, 1]⟩,
    ⟨1, ![1, 2, 0, 1, 2]⟩,
    ⟨-1, ![1, 2, 0, 2, 0]⟩,
    ⟨-1, ![1, 2, 0, 2, 1]⟩,
    ⟨-2, ![1, 2, 1, 0, 0]⟩,
    ⟨1, ![1, 2, 1, 0, 1]⟩,
    ⟨1, ![1, 2, 1, 0, 2]⟩,
    ⟨-2, ![1, 2, 1, 1, 0]⟩,
    ⟨-1, ![1, 2, 2, 0, 0]⟩,
    ⟨1, ![1, 2, 2, 0, 1]⟩,
    ⟨1, ![2, 0, 0, 1, 0]⟩,
    ⟨2, ![2, 0, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 1, 2]⟩,
    ⟨1, ![2, 0, 0, 2, 0]⟩,
    ⟨2, ![2, 0, 0, 2, 1]⟩,
    ⟨1, ![2, 0, 0, 2, 2]⟩,
    ⟨2, ![2, 0, 1, 1, 0]⟩,
    ⟨2, ![2, 0, 1, 1, 1]⟩,
    ⟨1, ![2, 0, 1, 2, 0]⟩,
    ⟨1, ![2, 0, 1, 2, 1]⟩,
    ⟨1, ![2, 0, 2, 1, 0]⟩,
    ⟨-1, ![2, 1, 0, 0, 0]⟩,
    ⟨-2, ![2, 1, 0, 0, 1]⟩,
    ⟨-1, ![2, 1, 0, 0, 2]⟩,
    ⟨-1, ![2, 1, 0, 1, 1]⟩,
    ⟨-1, ![2, 1, 0, 1, 2]⟩,
    ⟨1, ![2, 1, 0, 2, 0]⟩,
    ⟨1, ![2, 1, 0, 2, 1]⟩,
    ⟨-2, ![2, 1, 1, 0, 0]⟩,
    ⟨-2, ![2, 1, 1, 0, 1]⟩,
    ⟨1, ![2, 1, 1, 1, 0]⟩,
    ⟨1, ![2, 1, 1, 2, 0]⟩,
    ⟨-1, ![2, 1, 2, 0, 0]⟩,
    ⟨1, ![2, 1, 2, 1, 0]⟩,
    ⟨-1, ![2, 2, 0, 0, 0]⟩,
    ⟨-1, ![2, 2, 0, 0, 1]⟩,
    ⟨-1, ![2, 2, 0, 1, 0]⟩,
    ⟨-1, ![2, 2, 0, 1, 1]⟩,
    ⟨-2, ![2, 2, 1, 0, 0]⟩,
    ⟨-1, ![2, 2, 1, 0, 1]⟩,
    ⟨-1, ![2, 2, 1, 1, 0]⟩,
    ⟨-1, ![2, 2, 2, 0, 0]⟩],
   [⟨6074880, ![0, 0, 0, 0, 0]⟩],
   [⟨12149760, ![0, 0, 0, 1, 0]⟩,
    ⟨24299520, ![0, 0, 0, 1, 1]⟩,
    ⟨9853632, ![0, 0, 0, 1, 2]⟩,
    ⟨5673024, ![0, 0, 0, 2, 0]⟩,
    ⟨12149760, ![0, 0, 0, 2, 1]⟩,
    ⟨24299520, ![0, 0, 1, 1, 0]⟩,
    ⟨32670528, ![0, 0, 1, 1, 1]⟩,
    ⟨6074880, ![0, 0, 1, 1, 2]⟩,
    ⟨5889552, ![0, 0, 1, 2, 0]⟩,
    ⟨12149760, ![0, 0, 1, 2, 1]⟩,
    ⟨6074880, ![0, 0, 1, 2, 2]⟩,
    ⟨11575728, ![0, 0, 2, 1, 0]⟩,
    ⟨6074880, ![0, 0, 2, 1, 1]⟩,
    ⟨6074880, ![0, 0, 2, 2, 1]⟩,
    ⟨1735680, ![0, 0, 2, 2, 2]⟩,
    ⟨12004650, ![0, 1, 0, 1, 0]⟩,
    ⟨24299520, ![0, 1, 0, 1, 1]⟩,
    ⟨12149760, ![0, 1, 0, 1, 2]⟩,
    ⟨6074880, ![0, 1, 0, 2, 0]⟩,
    ⟨12149760, ![0, 1, 0, 2, 1]⟩,
    ⟨6074880, ![0, 1, 0, 2, 2]⟩,
    ⟨24299520, ![0, 1, 1, 1, 0]⟩,
    ⟨18224640, ![0, 1, 1, 1, 1]⟩,
    ⟨6074880, ![0, 1, 1, 2, 0]⟩,
    ⟨12149760, ![0, 1, 2, 1, 0]⟩,
    ⟨9452412, ![0, 2, 0, 1, 1]⟩,
    ⟨6074880, ![0, 2, 0, 2, 1]⟩,
    ⟨433920, ![0, 2, 0, 2, 2]⟩,
    ⟨1407936, ![1, 0, 0, 0, 0]⟩,
    ⟨1595904, ![1, 0, 0, 0, 1]⟩,
    ⟨38000064, ![1, 0, 0, 1, 0]⟩,
    ⟨43739136, ![1, 0, 0, 1, 1]⟩,
    ⟨5875392, ![1, 0, 0, 1, 2]⟩,
    ⟨18224640, ![1, 0, 0, 2, 0]⟩,
    ⟨18224640, ![1, 0, 0, 2, 1]⟩,
    ⟨2872512, ![1, 0, 1, 0, 0]⟩,
    ⟨2262528, ![1, 0, 1, 0, 1]⟩,
    ⟨783792, ![1, 0, 1, 0, 2]⟩,
    ⟨56626560, ![1, 0, 1, 1, 0]⟩,
    ⟨36449280, ![1, 0, 1, 1, 1]⟩,
    ⟨11064960, ![1, 0, 1, 2, 0]⟩,
    ⟨4277196, ![1, 0, 1, 2, 1]⟩,
    ⟨1464576, ![1, 0, 2, 0, 0]⟩,
    ⟨398976, ![1, 0, 2, 0, 1]⟩,
    ⟨17139840, ![1, 0, 2, 1, 0]⟩,
    ⟨1464576, ![1, 1, 0, 0, 0]⟩,
    ⟨2262528, ![1, 1, 0, 0, 1]⟩,
    ⟨598464, ![1, 1, 0, 0, 2]⟩,
    ⟨22939152, ![1, 1, 0, 1, 0]⟩,
    ⟨24299520, ![1, 1, 0, 1, 1]⟩,
    ⟨9585984, ![1, 1, 0, 1, 2]⟩,
    ⟨11141376, ![1, 1, 0, 2, 0]⟩,
    ⟨6074880, ![1, 1, 0, 2, 1]⟩,
    ⟨2262528, ![1, 1, 1, 0, 0]⟩,
    ⟨1595904, ![1, 1, 1, 0, 1]⟩,
    ⟨24299520, ![1, 1, 1, 1, 0]⟩,
    ⟨18880, ![1, 1, 1, 1, 2]⟩,
    ⟨185328, ![1, 1, 1, 2, 0]⟩,
    ⟨1464576, ![1, 1, 2, 0, 0]⟩,
    ⟨574032, ![1, 1, 2, 1, 0]⟩,
    ⟨2131200, ![1, 2, 0, 0, 1]⟩,
    ⟨77184, ![1, 2, 0, 0, 2]⟩,
    ⟨6074880, ![1, 2, 0, 1, 1]⟩,
    ⟨6074880, ![1, 2, 0, 1, 2]⟩,
    ⟨348531, ![1, 2, 1, 0, 1]⟩,
    ⟨666624, ![1, 3, 0, 0, 1]⟩,
    ⟨797952, ![1, 3, 0, 0, 2]⟩,
    ⟨2697348, ![1, 3, 0, 1, 1]⟩,
    ⟨39572928, ![2, 0, 0, 1, 0]⟩,
    ⟨24031872, ![2, 0, 0, 1, 1]⟩,
    ⟨22780800, ![2, 0, 0, 2, 0]⟩,
    ⟨18224640, ![2, 0, 0, 2, 1]⟩,
    ⟨2262528, ![2, 0, 1, 0, 0]⟩,
    ⟨1581744, ![2, 0, 1, 0, 1]⟩,
    ⟨41496000, ![2, 0, 1, 1, 0]⟩,
    ⟨6970545, ![2, 0, 1, 1, 1]⟩,
    ⟨4990080, ![2, 0, 1, 2, 0]⟩,
    ⟨797952, ![2, 0, 2, 0, 0]⟩,
    ⟨3471360, ![2, 0, 2, 1, 0]⟩,
    ⟨4524096, ![2, 1, 0, 1, 0]⟩,
    ⟨199488, ![2, 1, 0, 1, 2]⟩,
    ⟨2048016, ![2, 1, 0, 2, 0]⟩,
    ⟨187968, ![2, 1, 1, 0, 0]⟩,
    ⟨396160, ![2, 1, 1, 2, 0]⟩,
    ⟨666624, ![2, 2, 0, 0, 0]⟩,
    ⟨77184, ![2, 2, 0, 0, 1]⟩,
    ⟨199488, ![2, 2, 0, 0, 2]⟩,
    ⟨797952, ![2, 3, 0, 0, 1]⟩,
    ⟨145110, ![2, 3, 0, 1, 0]⟩,
    ⟨20817984, ![3, 0, 0, 1, 0]⟩,
    ⟨5807232, ![3, 0, 0, 1, 1]⟩,
    ⟨14806272, ![3, 0, 0, 2, 0]⟩,
    ⟨6074880, ![3, 0, 0, 2, 1]⟩,
    ⟨783792, ![3, 0, 1, 0, 0]⟩,
    ⟨12149760, ![3, 0, 1, 1, 0]⟩,
    ⟨433920, ![3, 0, 1, 2, 0]⟩,
    ⟨158352, ![3, 1, 0, 2, 0]⟩,
    ⟨4720, ![3, 1, 1, 0, 1]⟩,
    ⟨1364352, ![4, 0, 0, 2, 0]⟩],
   [⟨⟨666624, ![1, 1, 1, 0, 0]⟩, 0⟩,
    ⟨⟨530304, ![2, 0, 0, 0, 1]⟩, 0⟩,
    ⟨⟨854592, ![2, 1, 0, 0, 0]⟩, 0⟩,
    ⟨⟨387180, ![3, 0, 0, 1, 0]⟩, 0⟩,
    ⟨⟨10620, ![3, 0, 1, 0, 0]⟩, 0⟩,
    ⟨⟨598464, ![3, 1, 0, 0, 0]⟩, 0⟩,
    ⟨⟨267648, ![1, 0, 0, 0, 1]⟩, 1⟩,
    ⟨⟨1360368, ![1, 1, 0, 1, 0]⟩, 1⟩,
    ⟨⟨598464, ![2, 0, 0, 0, 0]⟩, 1⟩,
    ⟨⟨1084800, ![1, 0, 1, 1, 0]⟩, 2⟩,
    ⟨⟨6074880, ![0, 0, 1, 1, 1]⟩, 12⟩,
    ⟨⟨5408256, ![0, 0, 0, 0, 0]⟩, 3⟩,
    ⟨⟨5276928, ![0, 0, 0, 0, 1]⟩, 3⟩,
    ⟨⟨6074880, ![0, 0, 1, 0, 0]⟩, 3⟩,
    ⟨⟨5276928, ![1, 0, 0, 0, 0]⟩, 3⟩,
    ⟨⟨464703, ![0, 0, 1, 1, 1]⟩, 4⟩,
    ⟨⟨989424, ![2, 0, 0, 1, 0]⟩, 13⟩,
    ⟨⟨1427520, ![0, 1, 1, 2, 0]⟩, 14⟩,
    ⟨⟨433920, ![1, 0, 0, 2, 1]⟩, 5⟩,
    ⟨⟨2024960, ![0, 0, 1, 1, 1]⟩, 6⟩,
    ⟨⟨449421, ![1, 0, 1, 0, 1]⟩, 11⟩,
    ⟨⟨666624, ![2, 1, 0, 0, 0]⟩, 11⟩,
    ⟨⟨474912, ![3, 0, 0, 0, 0]⟩, 11⟩,
    ⟨⟨797952, ![4, 0, 0, 0, 0]⟩, 11⟩,
    ⟨⟨9440, ![2, 1, 1, 0, 0]⟩, 9⟩,
    ⟨⟨145110, ![0, 1, 0, 1, 0]⟩, 15⟩,
    ⟨⟨56640, ![1, 0, 0, 0, 0]⟩, 7⟩,
    ⟨⟨401856, ![0, 0, 0, 0, 0]⟩, 16⟩,
    ⟨⟨185328, ![0, 0, 1, 0, 0]⟩, 16⟩,
    ⟨⟨1518720, ![0, 0, 0, 2, 0]⟩, 17⟩,
    ⟨⟨199488, ![1, 0, 0, 0, 0]⟩, 17⟩,
    ⟨⟨1278372, ![1, 0, 0, 1, 0]⟩, 17⟩,
    ⟨⟨3540, ![1, 0, 1, 0, 0]⟩, 17⟩,
    ⟨⟨506240, ![0, 0, 0, 1, 1]⟩, 8⟩,
    ⟨⟨290220, ![1, 0, 0, 1, 0]⟩, 18⟩,
    ⟨⟨574032, ![0, 0, 0, 1, 0]⟩, 19⟩,
    ⟨⟨49872, ![1, 1, 0, 0, 0]⟩, 20⟩,
    ⟨⟨398976, ![1, 0, 0, 0, 1]⟩, 10⟩,
    ⟨⟨666624, ![0, 0, 0, 0, 0]⟩, 21⟩,
    ⟨⟨797952, ![0, 0, 0, 0, 1]⟩, 21⟩,
    ⟨⟨1178628, ![0, 0, 0, 1, 1]⟩, 22⟩,
    ⟨⟨1012480, ![0, 0, 0, 1, 1]⟩, 23⟩,
    ⟨⟨101248, ![0, 0, 0, 1, 0]⟩, 24⟩,
    ⟨⟨354368, ![0, 0, 0, 1, 0]⟩, 25⟩,
    ⟨⟨379680, ![0, 0, 0, 2, 0]⟩, 26⟩,
    ⟨⟨4720, ![0, 1, 1, 0, 0]⟩, 27⟩,
    ⟨⟨470080, ![0, 0, 0, 2, 0]⟩, 28⟩,
    ⟨⟨253120, ![0, 0, 0, 1, 0]⟩, 29⟩,
    ⟨⟨506240, ![0, 0, 0, 1, 0]⟩, 30⟩,
    ⟨⟨235040, ![0, 0, 0, 2, 0]⟩, 30⟩,
    ⟨⟨379680, ![1, 0, 0, 0, 0]⟩, 31⟩]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem row19_1 (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes 19 i)) < -expectation (weight U) exceptional)
    (horder : x 0 ≤ x 4) : 0 < SectionBudget.evaluate x (polynomial (terms 19)) := by
  have h0 : 0 < (generator19_0).value x :=
    slack_pos U (axes 19) 1 0 (by decide) (by decide) (by decide) x hx hc
  have h1 : 0 < (generator19_1).value x :=
    lift_pos U 0 (TripleSectionData.axes 3) (axes 19) faceMap19_1
      (by decide +kernel) (by decide +kernel) divisor1 divisor1_pos x hx hc
  have h22 : 0 < (generator19_22).value x :=
    lift_pos U 0 (TripleSectionData.axes 8) (axes 19) faceMap19_22
      (by decide +kernel) (by decide +kernel) divisor22 divisor22_pos x hx hc
  have h23 : 0 < (generator19_23).value x :=
    lift_pos U 2 (FourSectionData.axes 6) (axes 19) faceMap19_23
      (by decide +kernel) (by decide +kernel) divisor23 divisor23_pos x hx hc
  have h24 : 0 ≤ (generator19_24).value x :=
    differenceSquare_nonneg x 0 1 (1) (2)
  have h26 : 0 ≤ (generator19_26).value x :=
    differenceSquare_nonneg x 0 2 (2) (1)
  have h27 : 0 ≤ (generator19_27).value x :=
    differenceSquare_nonneg x 1 2 (1) (2)
  have h28 : 0 ≤ (generator19_28).value x :=
    differenceSquare_nonneg x 1 2 (2) (1)
  have h30 : 0 ≤ (generator19_30).value x :=
    differenceSquare_nonneg x 2 4 (1) (2)
  have h31 : 0 < (generator19_31).value x :=
    mul_pos h0 h22
  have h32 : 0 ≤ (generator19_32).value x :=
    mul_nonneg h0.le h27
  have h37 : 0 ≤ (generator19_37).value x :=
    differenceSquare_nonneg x 3 4 (2) (1)
  have h39 : 0 < (generator19_39).value x :=
    lift_pos U 0 (TripleSectionData.axes 1) (axes 19) faceMap19_39
      (by decide +kernel) (by decide +kernel) divisor39 divisor39_pos x hx hc
  have h42 : 0 < (generator19_42).value x :=
    mul_pos h39 h39
  have h46 : 0 ≤ (generator19_46).value x :=
    differenceSquare_nonneg x 1 3 (1) (2)
  have h49 : 0 ≤ (generator19_49).value x :=
    differenceSquare_nonneg x 0 4 (1) (2)
  have h55 : 0 < (generator19_55).value x :=
    lift_pos U 2 (TripleSectionData.axes 8) (axes 19) faceMap19_55
      (by decide +kernel) (by decide +kernel) divisor55 divisor55_pos x hx hc
  have h56 : 0 ≤ (generator19_56).value x :=
    differenceSquare_nonneg x 0 1 (2) (1)
  have h57 : 0 ≤ (generator19_57).value x :=
    differenceSquare_nonneg x 0 4 (2) (1)
  have h58 : 0 < (generator19_58).value x :=
    mul_pos h0 h0
  have h59 : 0 ≤ (generator19_59).value x :=
    differenceSquare_nonneg x 0 3 (2) (1)
  have h60 : 0 ≤ (generator19_60).value x :=
    mul_nonneg h0.le h59
  have h61 : 0 ≤ (generator19_61).value x :=
    mul_nonneg h0.le h49
  have h62 : 0 ≤ (generator19_62).value x :=
    differenceSquare_nonneg x 1 4 (1) (2)
  have h63 : 0 ≤ (generator19_63).value x :=
    mul_nonneg h0.le h62
  have h64 : 0 ≤ (generator19_64).value x :=
    mul_nonneg h0.le h30
  have h65 : 0 ≤ (generator19_65).value x :=
    differenceSquare_nonneg x 3 4 (1) (2)
  have h66 : 0 ≤ (generator19_66).value x :=
    mul_nonneg h0.le h65
  have h67 : 0 < (generator19_67).value x :=
    mul_pos h39 h55
  have h68 : 0 ≤ (generator19_68).value x :=
    mul_nonneg h39.le h56
  have h69 : 0 ≤ (generator19_69).value x :=
    mul_nonneg h39.le h27
  have h70 : 0 ≤ (generator19_70).value x :=
    mul_nonneg h24 h49
  have h71 : 0 ≤ (generator19_71).value x :=
    mul_nonneg h56 h49
  have h72 : 0 ≤ (generator19_72).value x :=
    mul_nonneg h26 h49
  have h73 : 0 ≤ (generator19_73).value x :=
    differenceSquare_nonneg x 0 3 (1) (2)
  have h74 : 0 ≤ (generator19_74).value x :=
    mul_nonneg h73 h57
  have h75 : 0 ≤ (generator19_75).value x :=
    differenceSquare_nonneg x 1 2 (1) (1)
  have h76 : 0 ≤ (generator19_76).value x :=
    mul_nonneg h49 h75
  have h77 : 0 ≤ (generator19_77).value x :=
    mul_nonneg h49 h27
  have h78 : 0 ≤ (generator19_78).value x :=
    mul_nonneg h49 h28
  have h79 : 0 ≤ (generator19_79).value x :=
    mul_nonneg h49 h46
  have hg (i : Fin 32) : 0 ≤ (generators19_1 i).value x := by
    fin_cases i
    · exact h0.le
    · exact h1.le
    · exact h22.le
    · exact h23.le
    · exact h24
    · exact h27
    · exact h28
    · exact h31.le
    · exact h32
    · exact h37
    · exact h42.le
    · exact h46
    · exact h55.le
    · exact h56
    · exact h57
    · exact h58.le
    · exact h60
    · exact h61
    · exact h63
    · exact h64
    · exact h66
    · exact h67.le
    · exact h68
    · exact h69
    · exact h70
    · exact h71
    · exact h72
    · exact h74
    · exact h76
    · exact h77
    · exact h78
    · exact h79
  have hs (i : Fin 32) (hi : strict19_1 i = true) : 0 < (generators19_1 i).value x := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h22
    · exact h23
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · exact h31
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · exact h42
    · change false = true at hi
      cases hi
    · exact h55
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · exact h58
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
    · exact h67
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
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact ordered_product_pos 4 0 (by decide) 4 generators19_1 strict19_1 _ certificate19_1
    (by decide +kernel) (by decide +kernel) x hx horder hg hs

private theorem row19_pos : PositiveOnBudget (axes 19) (terms 19) := by
  intro U x hx hc
  rcases le_total (x 4) (x 0) with h | h
  · exact row19_0 U x hx hc h
  · exact row19_1 U x hx hc h

private def costMap43_9 : Fin 3 ↪ Fin 5 := ⟨![0, 1, 3], by decide +kernel⟩

private def generator43_9 : Expr 5 := dcf costMap43_9

private def generator43_17 : Expr 5 := differenceSquare 1 3 (1) (1)

private def faceMap43_86 : Fin 3 → Fin 5 := ![0, 3, 4]

private def generator43_86 : Expr 5 := .table (liftTable faceMap43_86 divisor86)

private def faceMap43_87 : Fin 4 → Fin 5 := ![0, 1, 3, 4]

private def generator43_87 : Expr 5 := .table (liftTable faceMap43_87 divisor87)

private def faceMap43_99 : Fin 4 → Fin 5 := ![0, 2, 4, 3]

private def generator43_99 : Expr 5 := .table (liftTable faceMap43_99 divisor99)

private def generator43_100 : Expr 5 := differenceSquare 3 4 (1) (1)

private def costMap43_101 : Fin 3 ↪ Fin 5 := ⟨![0, 3, 4], by decide +kernel⟩

private def generator43_101 : Expr 5 := crossed costMap43_101

private def generator43_102 : Expr 5 := differenceSquare 2 4 (1) (1)

private def costMap43_103 : Fin 3 ↪ Fin 5 := ⟨![0, 2, 4], by decide +kernel⟩

private def generator43_103 : Expr 5 := dcf costMap43_103

private def generators43_0 : Fin 7 → Expr 5 := ![generator43_9, generator43_17, generator43_86, generator43_87, generator43_99, generator43_100, generator43_101]
private def strict43_0 : Fin 7 → Bool := ![false, false, true, true, true, false, true]
private def certificate43_0 : List (Certificate 5 7) := [
  ⟨[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨2, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 0, 2]⟩,
    ⟨2, ![0, 0, 0, 1, 0]⟩,
    ⟨4, ![0, 0, 0, 1, 1]⟩,
    ⟨2, ![0, 0, 0, 1, 2]⟩,
    ⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨2, ![0, 0, 0, 2, 1]⟩,
    ⟨1, ![0, 0, 0, 2, 2]⟩,
    ⟨3, ![0, 0, 1, 0, 0]⟩,
    ⟨4, ![0, 0, 1, 0, 1]⟩,
    ⟨1, ![0, 0, 1, 0, 2]⟩,
    ⟨6, ![0, 0, 1, 1, 0]⟩,
    ⟨8, ![0, 0, 1, 1, 1]⟩,
    ⟨2, ![0, 0, 1, 1, 2]⟩,
    ⟨3, ![0, 0, 1, 2, 0]⟩,
    ⟨4, ![0, 0, 1, 2, 1]⟩,
    ⟨1, ![0, 0, 1, 2, 2]⟩,
    ⟨3, ![0, 0, 2, 0, 0]⟩,
    ⟨2, ![0, 0, 2, 0, 1]⟩,
    ⟨6, ![0, 0, 2, 1, 0]⟩,
    ⟨4, ![0, 0, 2, 1, 1]⟩,
    ⟨3, ![0, 0, 2, 2, 0]⟩,
    ⟨2, ![0, 0, 2, 2, 1]⟩,
    ⟨1, ![0, 0, 3, 0, 0]⟩,
    ⟨2, ![0, 0, 3, 1, 0]⟩,
    ⟨1, ![0, 0, 3, 2, 0]⟩,
    ⟨3, ![0, 1, 0, 0, 0]⟩,
    ⟨6, ![0, 1, 0, 0, 1]⟩,
    ⟨3, ![0, 1, 0, 0, 2]⟩,
    ⟨4, ![0, 1, 0, 1, 0]⟩,
    ⟨8, ![0, 1, 0, 1, 1]⟩,
    ⟨4, ![0, 1, 0, 1, 2]⟩,
    ⟨1, ![0, 1, 0, 2, 0]⟩,
    ⟨2, ![0, 1, 0, 2, 1]⟩,
    ⟨1, ![0, 1, 0, 2, 2]⟩,
    ⟨9, ![0, 1, 1, 0, 0]⟩,
    ⟨12, ![0, 1, 1, 0, 1]⟩,
    ⟨3, ![0, 1, 1, 0, 2]⟩,
    ⟨12, ![0, 1, 1, 1, 0]⟩,
    ⟨16, ![0, 1, 1, 1, 1]⟩,
    ⟨4, ![0, 1, 1, 1, 2]⟩,
    ⟨3, ![0, 1, 1, 2, 0]⟩,
    ⟨4, ![0, 1, 1, 2, 1]⟩,
    ⟨1, ![0, 1, 1, 2, 2]⟩,
    ⟨9, ![0, 1, 2, 0, 0]⟩,
    ⟨6, ![0, 1, 2, 0, 1]⟩,
    ⟨12, ![0, 1, 2, 1, 0]⟩,
    ⟨8, ![0, 1, 2, 1, 1]⟩,
    ⟨3, ![0, 1, 2, 2, 0]⟩,
    ⟨2, ![0, 1, 2, 2, 1]⟩,
    ⟨3, ![0, 1, 3, 0, 0]⟩,
    ⟨4, ![0, 1, 3, 1, 0]⟩,
    ⟨1, ![0, 1, 3, 2, 0]⟩,
    ⟨3, ![0, 2, 0, 0, 0]⟩,
    ⟨6, ![0, 2, 0, 0, 1]⟩,
    ⟨3, ![0, 2, 0, 0, 2]⟩,
    ⟨2, ![0, 2, 0, 1, 0]⟩,
    ⟨4, ![0, 2, 0, 1, 1]⟩,
    ⟨2, ![0, 2, 0, 1, 2]⟩,
    ⟨9, ![0, 2, 1, 0, 0]⟩,
    ⟨12, ![0, 2, 1, 0, 1]⟩,
    ⟨3, ![0, 2, 1, 0, 2]⟩,
    ⟨6, ![0, 2, 1, 1, 0]⟩,
    ⟨8, ![0, 2, 1, 1, 1]⟩,
    ⟨2, ![0, 2, 1, 1, 2]⟩,
    ⟨9, ![0, 2, 2, 0, 0]⟩,
    ⟨6, ![0, 2, 2, 0, 1]⟩,
    ⟨6, ![0, 2, 2, 1, 0]⟩,
    ⟨4, ![0, 2, 2, 1, 1]⟩,
    ⟨3, ![0, 2, 3, 0, 0]⟩,
    ⟨2, ![0, 2, 3, 1, 0]⟩,
    ⟨1, ![0, 3, 0, 0, 0]⟩,
    ⟨2, ![0, 3, 0, 0, 1]⟩,
    ⟨1, ![0, 3, 0, 0, 2]⟩,
    ⟨3, ![0, 3, 1, 0, 0]⟩,
    ⟨4, ![0, 3, 1, 0, 1]⟩,
    ⟨1, ![0, 3, 1, 0, 2]⟩,
    ⟨3, ![0, 3, 2, 0, 0]⟩,
    ⟨2, ![0, 3, 2, 0, 1]⟩,
    ⟨1, ![0, 3, 3, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨2, ![1, 0, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 2]⟩,
    ⟨2, ![1, 0, 0, 1, 0]⟩,
    ⟨4, ![1, 0, 0, 1, 1]⟩,
    ⟨2, ![1, 0, 0, 1, 2]⟩,
    ⟨1, ![1, 0, 0, 2, 0]⟩,
    ⟨2, ![1, 0, 0, 2, 1]⟩,
    ⟨1, ![1, 0, 0, 2, 2]⟩,
    ⟨3, ![1, 0, 1, 0, 0]⟩,
    ⟨3, ![1, 0, 1, 0, 1]⟩,
    ⟨6, ![1, 0, 1, 1, 0]⟩,
    ⟨6, ![1, 0, 1, 1, 1]⟩,
    ⟨3, ![1, 0, 1, 2, 0]⟩,
    ⟨3, ![1, 0, 1, 2, 1]⟩,
    ⟨3, ![1, 0, 2, 0, 0]⟩,
    ⟨-1, ![1, 0, 2, 0, 2]⟩,
    ⟨6, ![1, 0, 2, 1, 0]⟩,
    ⟨-2, ![1, 0, 2, 1, 2]⟩,
    ⟨3, ![1, 0, 2, 2, 0]⟩,
    ⟨-1, ![1, 0, 2, 2, 2]⟩,
    ⟨1, ![1, 0, 3, 0, 0]⟩,
    ⟨-1, ![1, 0, 3, 0, 1]⟩,
    ⟨2, ![1, 0, 3, 1, 0]⟩,
    ⟨-2, ![1, 0, 3, 1, 1]⟩,
    ⟨1, ![1, 0, 3, 2, 0]⟩,
    ⟨-1, ![1, 0, 3, 2, 1]⟩,
    ⟨3, ![1, 1, 0, 0, 0]⟩,
    ⟨6, ![1, 1, 0, 0, 1]⟩,
    ⟨3, ![1, 1, 0, 0, 2]⟩,
    ⟨3, ![1, 1, 0, 1, 0]⟩,
    ⟨6, ![1, 1, 0, 1, 1]⟩,
    ⟨3, ![1, 1, 0, 1, 2]⟩,
    ⟨9, ![1, 1, 1, 0, 0]⟩,
    ⟨10, ![1, 1, 1, 0, 1]⟩,
    ⟨1, ![1, 1, 1, 0, 2]⟩,
    ⟨10, ![1, 1, 1, 1, 0]⟩,
    ⟨11, ![1, 1, 1, 1, 1]⟩,
    ⟨1, ![1, 1, 1, 1, 2]⟩,
    ⟨1, ![1, 1, 1, 2, 0]⟩,
    ⟨1, ![1, 1, 1, 2, 1]⟩,
    ⟨9, ![1, 1, 2, 0, 0]⟩,
    ⟨2, ![1, 1, 2, 0, 1]⟩,
    ⟨-2, ![1, 1, 2, 0, 2]⟩,
    ⟨11, ![1, 1, 2, 1, 0]⟩,
    ⟨3, ![1, 1, 2, 1, 1]⟩,
    ⟨-2, ![1, 1, 2, 1, 2]⟩,
    ⟨2, ![1, 1, 2, 2, 0]⟩,
    ⟨1, ![1, 1, 2, 2, 1]⟩,
    ⟨3, ![1, 1, 3, 0, 0]⟩,
    ⟨-2, ![1, 1, 3, 0, 1]⟩,
    ⟨4, ![1, 1, 3, 1, 0]⟩,
    ⟨-2, ![1, 1, 3, 1, 1]⟩,
    ⟨1, ![1, 1, 3, 2, 0]⟩,
    ⟨3, ![1, 2, 0, 0, 0]⟩,
    ⟨6, ![1, 2, 0, 0, 1]⟩,
    ⟨3, ![1, 2, 0, 0, 2]⟩,
    ⟨-1, ![1, 2, 0, 2, 0]⟩,
    ⟨-2, ![1, 2, 0, 2, 1]⟩,
    ⟨-1, ![1, 2, 0, 2, 2]⟩,
    ⟨9, ![1, 2, 1, 0, 0]⟩,
    ⟨11, ![1, 2, 1, 0, 1]⟩,
    ⟨2, ![1, 2, 1, 0, 2]⟩,
    ⟨2, ![1, 2, 1, 1, 0]⟩,
    ⟨3, ![1, 2, 1, 1, 1]⟩,
    ⟨1, ![1, 2, 1, 1, 2]⟩,
    ⟨-2, ![1, 2, 1, 2, 0]⟩,
    ⟨-2, ![1, 2, 1, 2, 1]⟩,
    ⟨9, ![1, 2, 2, 0, 0]⟩,
    ⟨4, ![1, 2, 2, 0, 1]⟩,
    ⟨-1, ![1, 2, 2, 0, 2]⟩,
    ⟨4, ![1, 2, 2, 1, 0]⟩,
    ⟨3, ![1, 2, 2, 1, 1]⟩,
    ⟨-1, ![1, 2, 2, 2, 0]⟩,
    ⟨3, ![1, 2, 3, 0, 0]⟩,
    ⟨-1, ![1, 2, 3, 0, 1]⟩,
    ⟨2, ![1, 2, 3, 1, 0]⟩,
    ⟨1, ![1, 3, 0, 0, 0]⟩,
    ⟨2, ![1, 3, 0, 0, 1]⟩,
    ⟨1, ![1, 3, 0, 0, 2]⟩,
    ⟨-1, ![1, 3, 0, 1, 0]⟩,
    ⟨-2, ![1, 3, 0, 1, 1]⟩,
    ⟨-1, ![1, 3, 0, 1, 2]⟩,
    ⟨3, ![1, 3, 1, 0, 0]⟩,
    ⟨4, ![1, 3, 1, 0, 1]⟩,
    ⟨1, ![1, 3, 1, 0, 2]⟩,
    ⟨-2, ![1, 3, 1, 1, 0]⟩,
    ⟨-2, ![1, 3, 1, 1, 1]⟩,
    ⟨3, ![1, 3, 2, 0, 0]⟩,
    ⟨2, ![1, 3, 2, 0, 1]⟩,
    ⟨-1, ![1, 3, 2, 1, 0]⟩,
    ⟨1, ![1, 3, 3, 0, 0]⟩,
    ⟨1, ![2, 0, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 0, 0, 2]⟩,
    ⟨1, ![2, 0, 0, 1, 0]⟩,
    ⟨-1, ![2, 0, 0, 1, 2]⟩,
    ⟨1, ![2, 0, 0, 2, 0]⟩,
    ⟨-1, ![2, 0, 0, 2, 1]⟩,
    ⟨-2, ![2, 0, 0, 2, 2]⟩,
    ⟨2, ![2, 0, 1, 0, 1]⟩,
    ⟨1, ![2, 0, 1, 0, 2]⟩,
    ⟨2, ![2, 0, 1, 1, 0]⟩,
    ⟨2, ![2, 0, 1, 2, 0]⟩,
    ⟨-2, ![2, 0, 1, 2, 1]⟩,
    ⟨-1, ![2, 0, 1, 2, 2]⟩,
    ⟨1, ![2, 0, 2, 0, 1]⟩,
    ⟨1, ![2, 0, 2, 1, 0]⟩,
    ⟨1, ![2, 0, 2, 1, 2]⟩,
    ⟨1, ![2, 0, 2, 2, 0]⟩,
    ⟨-1, ![2, 0, 2, 2, 1]⟩,
    ⟨1, ![2, 0, 2, 2, 2]⟩,
    ⟨2, ![2, 1, 0, 0, 1]⟩,
    ⟨2, ![2, 1, 0, 0, 2]⟩,
    ⟨2, ![2, 1, 0, 1, 0]⟩,
    ⟨-2, ![2, 1, 0, 1, 2]⟩,
    ⟨1, ![2, 1, 0, 2, 0]⟩,
    ⟨-1, ![2, 1, 0, 2, 2]⟩,
    ⟨4, ![2, 1, 1, 0, 1]⟩,
    ⟨2, ![2, 1, 1, 0, 2]⟩,
    ⟨4, ![2, 1, 1, 1, 0]⟩,
    ⟨-1, ![2, 1, 1, 1, 1]⟩,
    ⟨-1, ![2, 1, 1, 1, 2]⟩,
    ⟨2, ![2, 1, 1, 2, 0]⟩,
    ⟨-1, ![2, 1, 1, 2, 1]⟩,
    ⟨-1, ![2, 1, 1, 2, 2]⟩,
    ⟨2, ![2, 1, 2, 0, 1]⟩,
    ⟨2, ![2, 1, 2, 1, 0]⟩,
    ⟨-1, ![2, 1, 2, 1, 1]⟩,
    ⟨1, ![2, 1, 2, 1, 2]⟩,
    ⟨1, ![2, 1, 2, 2, 0]⟩,
    ⟨-1, ![2, 1, 2, 2, 1]⟩,
    ⟨1, ![2, 2, 0, 0, 1]⟩,
    ⟨1, ![2, 2, 0, 0, 2]⟩,
    ⟨1, ![2, 2, 0, 1, 0]⟩,
    ⟨-1, ![2, 2, 0, 1, 2]⟩,
    ⟨1, ![2, 2, 0, 2, 1]⟩,
    ⟨1, ![2, 2, 0, 2, 2]⟩,
    ⟨2, ![2, 2, 1, 0, 1]⟩,
    ⟨1, ![2, 2, 1, 0, 2]⟩,
    ⟨2, ![2, 2, 1, 1, 0]⟩,
    ⟨-1, ![2, 2, 1, 1, 1]⟩,
    ⟨-1, ![2, 2, 1, 1, 2]⟩,
    ⟨1, ![2, 2, 1, 2, 1]⟩,
    ⟨1, ![2, 2, 2, 0, 1]⟩,
    ⟨1, ![2, 2, 2, 1, 0]⟩,
    ⟨-1, ![2, 2, 2, 1, 1]⟩],
   [⟨4, ![0, 0, 0, 0, 0]⟩,
    ⟨4, ![1, 0, 0, 0, 0]⟩],
   [⟨16, ![0, 0, 1, 0, 0]⟩,
    ⟨16, ![0, 0, 1, 0, 1]⟩,
    ⟨28, ![0, 0, 1, 1, 0]⟩,
    ⟨28, ![0, 0, 1, 1, 1]⟩,
    ⟨12, ![0, 0, 1, 2, 0]⟩,
    ⟨12, ![0, 0, 1, 2, 1]⟩,
    ⟨56, ![0, 0, 2, 0, 0]⟩,
    ⟨72, ![0, 0, 2, 0, 1]⟩,
    ⟨20, ![0, 0, 2, 0, 2]⟩,
    ⟨78, ![0, 0, 2, 1, 0]⟩,
    ⟨90, ![0, 0, 2, 1, 1]⟩,
    ⟨20, ![0, 0, 2, 1, 2]⟩,
    ⟨22, ![0, 0, 2, 2, 0]⟩,
    ⟨18, ![0, 0, 2, 2, 1]⟩,
    ⟨80, ![0, 0, 3, 0, 0]⟩,
    ⟨80, ![0, 0, 3, 0, 1]⟩,
    ⟨16, ![0, 0, 3, 0, 2]⟩,
    ⟨80, ![0, 0, 3, 1, 0]⟩,
    ⟨64, ![0, 0, 3, 1, 1]⟩,
    ⟨8, ![0, 0, 3, 1, 2]⟩,
    ⟨16, ![0, 0, 3, 2, 0]⟩,
    ⟨8, ![0, 0, 3, 2, 1]⟩,
    ⟨60, ![0, 0, 4, 0, 0]⟩,
    ⟨40, ![0, 0, 4, 0, 1]⟩,
    ⟨4, ![0, 0, 4, 0, 2]⟩,
    ⟨40, ![0, 0, 4, 1, 0]⟩,
    ⟨16, ![0, 0, 4, 1, 1]⟩,
    ⟨4, ![0, 0, 4, 2, 0]⟩,
    ⟨24, ![0, 0, 5, 0, 0]⟩,
    ⟨8, ![0, 0, 5, 0, 1]⟩,
    ⟨8, ![0, 0, 5, 1, 0]⟩,
    ⟨4, ![0, 0, 6, 0, 0]⟩,
    ⟨44, ![0, 1, 1, 0, 0]⟩,
    ⟨59, ![0, 1, 1, 0, 1]⟩,
    ⟨15, ![0, 1, 1, 0, 2]⟩,
    ⟨56, ![0, 1, 1, 1, 0]⟩,
    ⟨71, ![0, 1, 1, 1, 1]⟩,
    ⟨15, ![0, 1, 1, 1, 2]⟩,
    ⟨4, ![0, 1, 1, 2, 0]⟩,
    ⟨4, ![0, 1, 1, 2, 1]⟩,
    ⟨116, ![0, 1, 2, 0, 0]⟩,
    ⟨136, ![0, 1, 2, 0, 1]⟩,
    ⟨32, ![0, 1, 2, 0, 2]⟩,
    ⟨88, ![0, 1, 2, 1, 0]⟩,
    ⟨88, ![0, 1, 2, 1, 1]⟩,
    ⟨16, ![0, 1, 2, 1, 2]⟩,
    ⟨8, ![0, 1, 2, 2, 0]⟩,
    ⟨8, ![0, 1, 2, 2, 1]⟩,
    ⟨120, ![0, 1, 3, 0, 0]⟩,
    ⟨96, ![0, 1, 3, 0, 1]⟩,
    ⟨12, ![0, 1, 3, 0, 2]⟩,
    ⟨60, ![0, 1, 3, 1, 0]⟩,
    ⟨32, ![0, 1, 3, 1, 1]⟩,
    ⟨4, ![0, 1, 3, 2, 0]⟩,
    ⟨60, ![0, 1, 4, 0, 0]⟩,
    ⟨24, ![0, 1, 4, 0, 1]⟩,
    ⟨16, ![0, 1, 4, 1, 0]⟩,
    ⟨12, ![0, 1, 5, 0, 0]⟩,
    ⟨40, ![0, 2, 1, 0, 0]⟩,
    ⟨56, ![0, 2, 1, 0, 1]⟩,
    ⟨16, ![0, 2, 1, 0, 2]⟩,
    ⟨8, ![0, 2, 1, 1, 0]⟩,
    ⟨16, ![0, 2, 1, 1, 1]⟩,
    ⟨8, ![0, 2, 1, 1, 2]⟩,
    ⟨64, ![0, 2, 2, 0, 0]⟩,
    ⟨64, ![0, 2, 2, 0, 1]⟩,
    ⟨12, ![0, 2, 2, 0, 2]⟩,
    ⟨16, ![0, 2, 2, 1, 0]⟩,
    ⟨16, ![0, 2, 2, 1, 1]⟩,
    ⟨44, ![0, 2, 3, 0, 0]⟩,
    ⟨24, ![0, 2, 3, 0, 1]⟩,
    ⟨8, ![0, 2, 3, 1, 0]⟩,
    ⟨12, ![0, 2, 4, 0, 0]⟩,
    ⟨4, ![0, 3, 1, 0, 0]⟩,
    ⟨8, ![0, 3, 1, 0, 1]⟩,
    ⟨4, ![0, 3, 1, 0, 2]⟩,
    ⟨8, ![0, 3, 2, 0, 0]⟩,
    ⟨8, ![0, 3, 2, 0, 1]⟩,
    ⟨4, ![0, 3, 3, 0, 0]⟩,
    ⟨24, ![1, 0, 1, 0, 0]⟩,
    ⟨24, ![1, 0, 1, 0, 1]⟩,
    ⟨36, ![1, 0, 1, 1, 0]⟩,
    ⟨36, ![1, 0, 1, 1, 1]⟩,
    ⟨12, ![1, 0, 1, 2, 0]⟩,
    ⟨6, ![1, 0, 1, 2, 1]⟩,
    ⟨96, ![1, 0, 2, 0, 0]⟩,
    ⟨108, ![1, 0, 2, 0, 1]⟩,
    ⟨24, ![1, 0, 2, 0, 2]⟩,
    ⟨120, ![1, 0, 2, 1, 0]⟩,
    ⟨106, ![1, 0, 2, 1, 1]⟩,
    ⟨12, ![1, 0, 2, 1, 2]⟩,
    ⟨24, ![1, 0, 2, 2, 0]⟩,
    ⟨2, ![1, 0, 2, 2, 1]⟩,
    ⟨152, ![1, 0, 3, 0, 0]⟩,
    ⟨132, ![1, 0, 3, 0, 1]⟩,
    ⟨12, ![1, 0, 3, 0, 2]⟩,
    ⟨128, ![1, 0, 3, 1, 0]⟩,
    ⟨62, ![1, 0, 3, 1, 1]⟩,
    ⟨16, ![1, 0, 3, 2, 0]⟩,
    ⟨120, ![1, 0, 4, 0, 0]⟩,
    ⟨60, ![1, 0, 4, 0, 1]⟩,
    ⟨4, ![1, 0, 4, 0, 2]⟩,
    ⟨64, ![1, 0, 4, 1, 0]⟩,
    ⟨12, ![1, 0, 4, 1, 1]⟩,
    ⟨4, ![1, 0, 4, 2, 0]⟩,
    ⟨48, ![1, 0, 5, 0, 0]⟩,
    ⟨12, ![1, 0, 5, 0, 1]⟩,
    ⟨12, ![1, 0, 5, 1, 0]⟩,
    ⟨8, ![1, 0, 6, 0, 0]⟩,
    ⟨76, ![1, 1, 1, 0, 0]⟩,
    ⟨99, ![1, 1, 1, 0, 1]⟩,
    ⟨23, ![1, 1, 1, 0, 2]⟩,
    ⟨84, ![1, 1, 1, 1, 0]⟩,
    ⟨97, ![1, 1, 1, 1, 1]⟩,
    ⟨17, ![1, 1, 1, 1, 2]⟩,
    ⟨4, ![1, 1, 1, 2, 0]⟩,
    ⟨6, ![1, 1, 1, 2, 1]⟩,
    ⟨216, ![1, 1, 2, 0, 0]⟩,
    ⟨232, ![1, 1, 2, 0, 1]⟩,
    ⟨36, ![1, 1, 2, 0, 2]⟩,
    ⟨136, ![1, 1, 2, 1, 0]⟩,
    ⟨102, ![1, 1, 2, 1, 1]⟩,
    ⟨8, ![1, 1, 2, 1, 2]⟩,
    ⟨8, ![1, 1, 2, 2, 0]⟩,
    ⟨4, ![1, 1, 2, 2, 1]⟩,
    ⟨236, ![1, 1, 3, 0, 0]⟩,
    ⟨160, ![1, 1, 3, 0, 1]⟩,
    ⟨16, ![1, 1, 3, 0, 2]⟩,
    ⟨84, ![1, 1, 3, 1, 0]⟩,
    ⟨24, ![1, 1, 3, 1, 1]⟩,
    ⟨4, ![1, 1, 3, 2, 0]⟩,
    ⟨120, ![1, 1, 4, 0, 0]⟩,
    ⟨40, ![1, 1, 4, 0, 1]⟩,
    ⟨20, ![1, 1, 4, 1, 0]⟩,
    ⟨24, ![1, 1, 5, 0, 0]⟩,
    ⟨68, ![1, 2, 1, 0, 0]⟩,
    ⟨96, ![1, 2, 1, 0, 1]⟩,
    ⟨24, ![1, 2, 1, 0, 2]⟩,
    ⟨12, ![1, 2, 1, 1, 0]⟩,
    ⟨24, ![1, 2, 1, 1, 1]⟩,
    ⟨8, ![1, 2, 1, 1, 2]⟩,
    ⟨132, ![1, 2, 2, 0, 0]⟩,
    ⟨124, ![1, 2, 2, 0, 1]⟩,
    ⟨20, ![1, 2, 2, 0, 2]⟩,
    ⟨16, ![1, 2, 2, 1, 0]⟩,
    ⟨12, ![1, 2, 2, 1, 1]⟩,
    ⟨92, ![1, 2, 3, 0, 0]⟩,
    ⟨44, ![1, 2, 3, 0, 1]⟩,
    ⟨8, ![1, 2, 3, 1, 0]⟩,
    ⟨24, ![1, 2, 4, 0, 0]⟩,
    ⟨16, ![1, 3, 1, 0, 0]⟩,
    ⟨24, ![1, 3, 1, 0, 1]⟩,
    ⟨8, ![1, 3, 1, 0, 2]⟩,
    ⟨20, ![1, 3, 2, 0, 0]⟩,
    ⟨16, ![1, 3, 2, 0, 1]⟩,
    ⟨8, ![1, 3, 3, 0, 0]⟩,
    ⟨8, ![2, 0, 1, 0, 0]⟩,
    ⟨20, ![2, 0, 1, 0, 1]⟩,
    ⟨20, ![2, 0, 1, 1, 0]⟩,
    ⟨16, ![2, 0, 1, 2, 0]⟩,
    ⟨40, ![2, 0, 2, 0, 0]⟩,
    ⟨64, ![2, 0, 2, 0, 1]⟩,
    ⟨20, ![2, 0, 2, 0, 2]⟩,
    ⟨70, ![2, 0, 2, 1, 0]⟩,
    ⟨28, ![2, 0, 2, 1, 1]⟩,
    ⟨16, ![2, 0, 2, 2, 0]⟩,
    ⟨72, ![2, 0, 3, 0, 0]⟩,
    ⟨72, ![2, 0, 3, 0, 1]⟩,
    ⟨8, ![2, 0, 3, 0, 2]⟩,
    ⟨68, ![2, 0, 3, 1, 0]⟩,
    ⟨8, ![2, 0, 3, 1, 1]⟩,
    ⟨4, ![2, 0, 3, 2, 0]⟩,
    ⟨60, ![2, 0, 4, 0, 0]⟩,
    ⟨24, ![2, 0, 4, 0, 1]⟩,
    ⟨28, ![2, 0, 4, 1, 0]⟩,
    ⟨24, ![2, 0, 5, 0, 0]⟩,
    ⟨2, ![2, 0, 5, 0, 1]⟩,
    ⟨4, ![2, 0, 5, 1, 0]⟩,
    ⟨4, ![2, 0, 6, 0, 0]⟩,
    ⟨32, ![2, 1, 1, 0, 0]⟩,
    ⟨60, ![2, 1, 1, 0, 1]⟩,
    ⟨15, ![2, 1, 1, 0, 2]⟩,
    ⟨52, ![2, 1, 1, 1, 0]⟩,
    ⟨27, ![2, 1, 1, 1, 1]⟩,
    ⟨8, ![2, 1, 1, 2, 0]⟩,
    ⟨100, ![2, 1, 2, 0, 0]⟩,
    ⟨120, ![2, 1, 2, 0, 1]⟩,
    ⟨20, ![2, 1, 2, 0, 2]⟩,
    ⟨80, ![2, 1, 2, 1, 0]⟩,
    ⟨8, ![2, 1, 2, 1, 1]⟩,
    ⟨4, ![2, 1, 2, 2, 0]⟩,
    ⟨116, ![2, 1, 3, 0, 0]⟩,
    ⟨68, ![2, 1, 3, 0, 1]⟩,
    ⟨4, ![2, 1, 3, 0, 2]⟩,
    ⟨36, ![2, 1, 3, 1, 0]⟩,
    ⟨60, ![2, 1, 4, 0, 0]⟩,
    ⟨10, ![2, 1, 4, 0, 1]⟩,
    ⟨4, ![2, 1, 4, 1, 0]⟩,
    ⟨12, ![2, 1, 5, 0, 0]⟩,
    ⟨28, ![2, 2, 1, 0, 0]⟩,
    ⟨48, ![2, 2, 1, 0, 1]⟩,
    ⟨12, ![2, 2, 1, 0, 2]⟩,
    ⟨12, ![2, 2, 1, 1, 0]⟩,
    ⟨64, ![2, 2, 2, 0, 0]⟩,
    ⟨56, ![2, 2, 2, 0, 1]⟩,
    ⟨8, ![2, 2, 2, 0, 2]⟩,
    ⟨8, ![2, 2, 2, 1, 0]⟩,
    ⟨48, ![2, 2, 3, 0, 0]⟩,
    ⟨14, ![2, 2, 3, 0, 1]⟩,
    ⟨12, ![2, 2, 4, 0, 0]⟩,
    ⟨8, ![2, 3, 1, 0, 0]⟩,
    ⟨12, ![2, 3, 1, 0, 1]⟩,
    ⟨4, ![2, 3, 1, 0, 2]⟩,
    ⟨12, ![2, 3, 2, 0, 0]⟩,
    ⟨6, ![2, 3, 2, 0, 1]⟩,
    ⟨4, ![2, 3, 3, 0, 0]⟩,
    ⟨4, ![3, 0, 1, 0, 1]⟩,
    ⟨4, ![3, 0, 1, 0, 2]⟩,
    ⟨4, ![3, 0, 1, 1, 0]⟩,
    ⟨4, ![3, 0, 1, 2, 0]⟩,
    ⟨16, ![3, 0, 2, 0, 1]⟩,
    ⟨5, ![3, 0, 2, 0, 2]⟩,
    ⟨16, ![3, 0, 2, 1, 0]⟩,
    ⟨3, ![3, 0, 2, 2, 0]⟩,
    ⟨16, ![3, 0, 3, 0, 1]⟩,
    ⟨16, ![3, 0, 3, 1, 0]⟩,
    ⟨4, ![3, 0, 4, 0, 1]⟩,
    ⟨4, ![3, 0, 4, 1, 0]⟩,
    ⟨12, ![3, 1, 1, 0, 1]⟩,
    ⟨8, ![3, 1, 1, 0, 2]⟩,
    ⟨12, ![3, 1, 1, 1, 0]⟩,
    ⟨4, ![3, 1, 1, 2, 0]⟩,
    ⟨4, ![3, 1, 1, 2, 1]⟩,
    ⟨20, ![3, 1, 2, 0, 1]⟩,
    ⟨4, ![3, 1, 2, 0, 2]⟩,
    ⟨20, ![3, 1, 2, 1, 0]⟩,
    ⟨8, ![3, 1, 3, 0, 1]⟩,
    ⟨8, ![3, 1, 3, 1, 0]⟩,
    ⟨4, ![3, 2, 1, 0, 1]⟩,
    ⟨4, ![3, 2, 1, 0, 2]⟩,
    ⟨4, ![3, 2, 1, 1, 0]⟩,
    ⟨4, ![3, 2, 2, 0, 1]⟩,
    ⟨4, ![3, 2, 2, 1, 0]⟩],
   [⟨⟨8, ![0, 0, 1, 0, 1]⟩, 2⟩,
    ⟨⟨4, ![0, 0, 1, 1, 0]⟩, 2⟩,
    ⟨⟨8, ![0, 0, 1, 1, 1]⟩, 2⟩,
    ⟨⟨2, ![0, 0, 2, 1, 0]⟩, 2⟩,
    ⟨⟨5, ![0, 1, 1, 0, 1]⟩, 2⟩,
    ⟨⟨2, ![0, 1, 1, 1, 1]⟩, 2⟩,
    ⟨⟨4, ![1, 0, 2, 0, 1]⟩, 2⟩,
    ⟨⟨2, ![1, 0, 2, 1, 0]⟩, 2⟩,
    ⟨⟨4, ![1, 1, 1, 0, 1]⟩, 2⟩,
    ⟨⟨4, ![0, 0, 0, 0, 0]⟩, 3⟩,
    ⟨⟨4, ![0, 0, 0, 0, 1]⟩, 3⟩,
    ⟨⟨4, ![0, 1, 0, 0, 0]⟩, 3⟩,
    ⟨⟨4, ![0, 1, 0, 0, 1]⟩, 3⟩,
    ⟨⟨4, ![1, 0, 0, 0, 0]⟩, 3⟩,
    ⟨⟨4, ![1, 0, 0, 0, 1]⟩, 3⟩,
    ⟨⟨4, ![1, 0, 1, 0, 0]⟩, 3⟩,
    ⟨⟨4, ![1, 1, 0, 0, 0]⟩, 3⟩,
    ⟨⟨4, ![1, 1, 0, 0, 1]⟩, 3⟩,
    ⟨⟨4, ![1, 1, 1, 0, 0]⟩, 3⟩,
    ⟨⟨4, ![1, 0, 1, 0, 0]⟩, 4⟩,
    ⟨⟨4, ![1, 0, 1, 1, 0]⟩, 4⟩,
    ⟨⟨2, ![2, 0, 3, 0, 1]⟩, 1⟩,
    ⟨⟨2, ![2, 1, 2, 0, 1]⟩, 1⟩,
    ⟨⟨3, ![3, 0, 2, 0, 0]⟩, 5⟩,
    ⟨⟨4, ![3, 0, 3, 0, 0]⟩, 5⟩,
    ⟨⟨4, ![3, 1, 2, 0, 0]⟩, 5⟩,
    ⟨⟨8, ![0, 1, 1, 1, 0]⟩, 0⟩,
    ⟨⟨8, ![0, 1, 1, 1, 1]⟩, 0⟩,
    ⟨⟨4, ![0, 1, 2, 1, 0]⟩, 0⟩,
    ⟨⟨8, ![0, 2, 1, 0, 0]⟩, 0⟩,
    ⟨⟨8, ![0, 2, 1, 0, 1]⟩, 0⟩,
    ⟨⟨4, ![0, 2, 2, 0, 0]⟩, 0⟩,
    ⟨⟨6, ![1, 0, 1, 1, 1]⟩, 0⟩,
    ⟨⟨8, ![1, 0, 2, 0, 2]⟩, 0⟩,
    ⟨⟨6, ![1, 0, 2, 1, 1]⟩, 0⟩,
    ⟨⟨4, ![1, 0, 3, 0, 1]⟩, 0⟩,
    ⟨⟨4, ![1, 1, 1, 0, 2]⟩, 0⟩,
    ⟨⟨4, ![1, 1, 1, 1, 0]⟩, 0⟩,
    ⟨⟨4, ![1, 1, 2, 1, 0]⟩, 0⟩,
    ⟨⟨4, ![1, 2, 1, 0, 0]⟩, 0⟩,
    ⟨⟨4, ![1, 2, 1, 0, 1]⟩, 0⟩,
    ⟨⟨4, ![1, 2, 2, 0, 0]⟩, 0⟩,
    ⟨⟨4, ![2, 0, 3, 0, 1]⟩, 0⟩,
    ⟨⟨4, ![2, 1, 1, 0, 2]⟩, 0⟩,
    ⟨⟨4, ![2, 1, 2, 0, 1]⟩, 0⟩,
    ⟨⟨4, ![0, 0, 2, 1, 1]⟩, 6⟩,
    ⟨⟨2, ![0, 1, 1, 1, 1]⟩, 6⟩,
    ⟨⟨8, ![1, 0, 1, 1, 0]⟩, 6⟩,
    ⟨⟨4, ![2, 0, 1, 1, 1]⟩, 6⟩]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem row43_0 (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes 43 i)) < -expectation (weight U) exceptional)
    (horder : x 2 ≤ x 1) : 0 < SectionBudget.evaluate x (polynomial (terms 43)) := by
  have h9 : 0 ≤ (generator43_9).value x :=
    dcf_nonneg U (axes 43) 0 costMap43_9 (by decide +kernel) x hx hc
  have h17 : 0 ≤ (generator43_17).value x :=
    differenceSquare_nonneg x 1 3 (1) (1)
  have h86 : 0 < (generator43_86).value x :=
    lift_pos U 0 (TripleSectionData.axes 13) (axes 43) faceMap43_86
      (by decide +kernel) (by decide +kernel) divisor86 divisor86_pos x hx hc
  have h87 : 0 < (generator43_87).value x :=
    lift_pos U 0 (FourSectionData.axes 28) (axes 43) faceMap43_87
      (by decide +kernel) (by decide +kernel) divisor87 divisor87_pos x hx hc
  have h99 : 0 < (generator43_99).value x :=
    lift_pos U 16 (FourSectionData.axes 28) (axes 43) faceMap43_99
      (by decide +kernel) (by decide +kernel) divisor99 divisor99_pos x hx hc
  have h100 : 0 ≤ (generator43_100).value x :=
    differenceSquare_nonneg x 3 4 (1) (1)
  have h101 : 0 < (generator43_101).value x :=
    dff_pos U (axes 43) 0 costMap43_101 (by decide +kernel) x hx hc
  have hg (i : Fin 7) : 0 ≤ (generators43_0 i).value x := by
    fin_cases i
    · exact h9
    · exact h17
    · exact h86.le
    · exact h87.le
    · exact h99.le
    · exact h100
    · exact h101.le
  have hs (i : Fin 7) (hi : strict43_0 i = true) : 0 < (generators43_0 i).value x := by
    fin_cases i
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · exact h86
    · exact h87
    · exact h99
    · change false = true at hi
      cases hi
    · exact h101
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact ordered_product_pos 1 2 (by decide) 6 generators43_0 strict43_0 _ certificate43_0
    (by decide +kernel) (by decide +kernel) x hx horder hg hs

private def generators43_1 : Fin 8 → Expr 5 := ![generator43_9, generator43_86, generator43_87, generator43_99, generator43_100, generator43_101, generator43_102, generator43_103]
private def strict43_1 : Fin 8 → Bool := ![false, true, true, true, false, true, false, false]
private def certificate43_1 : List (Certificate 5 8) := [
  ⟨[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨2, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 0, 2]⟩,
    ⟨2, ![0, 0, 0, 1, 0]⟩,
    ⟨4, ![0, 0, 0, 1, 1]⟩,
    ⟨2, ![0, 0, 0, 1, 2]⟩,
    ⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨2, ![0, 0, 0, 2, 1]⟩,
    ⟨1, ![0, 0, 0, 2, 2]⟩,
    ⟨3, ![0, 0, 1, 0, 0]⟩,
    ⟨4, ![0, 0, 1, 0, 1]⟩,
    ⟨1, ![0, 0, 1, 0, 2]⟩,
    ⟨6, ![0, 0, 1, 1, 0]⟩,
    ⟨8, ![0, 0, 1, 1, 1]⟩,
    ⟨2, ![0, 0, 1, 1, 2]⟩,
    ⟨3, ![0, 0, 1, 2, 0]⟩,
    ⟨4, ![0, 0, 1, 2, 1]⟩,
    ⟨1, ![0, 0, 1, 2, 2]⟩,
    ⟨3, ![0, 0, 2, 0, 0]⟩,
    ⟨2, ![0, 0, 2, 0, 1]⟩,
    ⟨6, ![0, 0, 2, 1, 0]⟩,
    ⟨4, ![0, 0, 2, 1, 1]⟩,
    ⟨3, ![0, 0, 2, 2, 0]⟩,
    ⟨2, ![0, 0, 2, 2, 1]⟩,
    ⟨1, ![0, 0, 3, 0, 0]⟩,
    ⟨2, ![0, 0, 3, 1, 0]⟩,
    ⟨1, ![0, 0, 3, 2, 0]⟩,
    ⟨3, ![0, 1, 0, 0, 0]⟩,
    ⟨6, ![0, 1, 0, 0, 1]⟩,
    ⟨3, ![0, 1, 0, 0, 2]⟩,
    ⟨4, ![0, 1, 0, 1, 0]⟩,
    ⟨8, ![0, 1, 0, 1, 1]⟩,
    ⟨4, ![0, 1, 0, 1, 2]⟩,
    ⟨1, ![0, 1, 0, 2, 0]⟩,
    ⟨2, ![0, 1, 0, 2, 1]⟩,
    ⟨1, ![0, 1, 0, 2, 2]⟩,
    ⟨9, ![0, 1, 1, 0, 0]⟩,
    ⟨12, ![0, 1, 1, 0, 1]⟩,
    ⟨3, ![0, 1, 1, 0, 2]⟩,
    ⟨12, ![0, 1, 1, 1, 0]⟩,
    ⟨16, ![0, 1, 1, 1, 1]⟩,
    ⟨4, ![0, 1, 1, 1, 2]⟩,
    ⟨3, ![0, 1, 1, 2, 0]⟩,
    ⟨4, ![0, 1, 1, 2, 1]⟩,
    ⟨1, ![0, 1, 1, 2, 2]⟩,
    ⟨9, ![0, 1, 2, 0, 0]⟩,
    ⟨6, ![0, 1, 2, 0, 1]⟩,
    ⟨12, ![0, 1, 2, 1, 0]⟩,
    ⟨8, ![0, 1, 2, 1, 1]⟩,
    ⟨3, ![0, 1, 2, 2, 0]⟩,
    ⟨2, ![0, 1, 2, 2, 1]⟩,
    ⟨3, ![0, 1, 3, 0, 0]⟩,
    ⟨4, ![0, 1, 3, 1, 0]⟩,
    ⟨1, ![0, 1, 3, 2, 0]⟩,
    ⟨3, ![0, 2, 0, 0, 0]⟩,
    ⟨6, ![0, 2, 0, 0, 1]⟩,
    ⟨3, ![0, 2, 0, 0, 2]⟩,
    ⟨2, ![0, 2, 0, 1, 0]⟩,
    ⟨4, ![0, 2, 0, 1, 1]⟩,
    ⟨2, ![0, 2, 0, 1, 2]⟩,
    ⟨9, ![0, 2, 1, 0, 0]⟩,
    ⟨12, ![0, 2, 1, 0, 1]⟩,
    ⟨3, ![0, 2, 1, 0, 2]⟩,
    ⟨6, ![0, 2, 1, 1, 0]⟩,
    ⟨8, ![0, 2, 1, 1, 1]⟩,
    ⟨2, ![0, 2, 1, 1, 2]⟩,
    ⟨9, ![0, 2, 2, 0, 0]⟩,
    ⟨6, ![0, 2, 2, 0, 1]⟩,
    ⟨6, ![0, 2, 2, 1, 0]⟩,
    ⟨4, ![0, 2, 2, 1, 1]⟩,
    ⟨3, ![0, 2, 3, 0, 0]⟩,
    ⟨2, ![0, 2, 3, 1, 0]⟩,
    ⟨1, ![0, 3, 0, 0, 0]⟩,
    ⟨2, ![0, 3, 0, 0, 1]⟩,
    ⟨1, ![0, 3, 0, 0, 2]⟩,
    ⟨3, ![0, 3, 1, 0, 0]⟩,
    ⟨4, ![0, 3, 1, 0, 1]⟩,
    ⟨1, ![0, 3, 1, 0, 2]⟩,
    ⟨3, ![0, 3, 2, 0, 0]⟩,
    ⟨2, ![0, 3, 2, 0, 1]⟩,
    ⟨1, ![0, 3, 3, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨2, ![1, 0, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 2]⟩,
    ⟨2, ![1, 0, 0, 1, 0]⟩,
    ⟨4, ![1, 0, 0, 1, 1]⟩,
    ⟨2, ![1, 0, 0, 1, 2]⟩,
    ⟨1, ![1, 0, 0, 2, 0]⟩,
    ⟨2, ![1, 0, 0, 2, 1]⟩,
    ⟨1, ![1, 0, 0, 2, 2]⟩,
    ⟨3, ![1, 0, 1, 0, 0]⟩,
    ⟨3, ![1, 0, 1, 0, 1]⟩,
    ⟨6, ![1, 0, 1, 1, 0]⟩,
    ⟨6, ![1, 0, 1, 1, 1]⟩,
    ⟨3, ![1, 0, 1, 2, 0]⟩,
    ⟨3, ![1, 0, 1, 2, 1]⟩,
    ⟨3, ![1, 0, 2, 0, 0]⟩,
    ⟨-1, ![1, 0, 2, 0, 2]⟩,
    ⟨6, ![1, 0, 2, 1, 0]⟩,
    ⟨-2, ![1, 0, 2, 1, 2]⟩,
    ⟨3, ![1, 0, 2, 2, 0]⟩,
    ⟨-1, ![1, 0, 2, 2, 2]⟩,
    ⟨1, ![1, 0, 3, 0, 0]⟩,
    ⟨-1, ![1, 0, 3, 0, 1]⟩,
    ⟨2, ![1, 0, 3, 1, 0]⟩,
    ⟨-2, ![1, 0, 3, 1, 1]⟩,
    ⟨1, ![1, 0, 3, 2, 0]⟩,
    ⟨-1, ![1, 0, 3, 2, 1]⟩,
    ⟨3, ![1, 1, 0, 0, 0]⟩,
    ⟨6, ![1, 1, 0, 0, 1]⟩,
    ⟨3, ![1, 1, 0, 0, 2]⟩,
    ⟨3, ![1, 1, 0, 1, 0]⟩,
    ⟨6, ![1, 1, 0, 1, 1]⟩,
    ⟨3, ![1, 1, 0, 1, 2]⟩,
    ⟨9, ![1, 1, 1, 0, 0]⟩,
    ⟨10, ![1, 1, 1, 0, 1]⟩,
    ⟨1, ![1, 1, 1, 0, 2]⟩,
    ⟨10, ![1, 1, 1, 1, 0]⟩,
    ⟨11, ![1, 1, 1, 1, 1]⟩,
    ⟨1, ![1, 1, 1, 1, 2]⟩,
    ⟨1, ![1, 1, 1, 2, 0]⟩,
    ⟨1, ![1, 1, 1, 2, 1]⟩,
    ⟨9, ![1, 1, 2, 0, 0]⟩,
    ⟨2, ![1, 1, 2, 0, 1]⟩,
    ⟨-2, ![1, 1, 2, 0, 2]⟩,
    ⟨11, ![1, 1, 2, 1, 0]⟩,
    ⟨3, ![1, 1, 2, 1, 1]⟩,
    ⟨-2, ![1, 1, 2, 1, 2]⟩,
    ⟨2, ![1, 1, 2, 2, 0]⟩,
    ⟨1, ![1, 1, 2, 2, 1]⟩,
    ⟨3, ![1, 1, 3, 0, 0]⟩,
    ⟨-2, ![1, 1, 3, 0, 1]⟩,
    ⟨4, ![1, 1, 3, 1, 0]⟩,
    ⟨-2, ![1, 1, 3, 1, 1]⟩,
    ⟨1, ![1, 1, 3, 2, 0]⟩,
    ⟨3, ![1, 2, 0, 0, 0]⟩,
    ⟨6, ![1, 2, 0, 0, 1]⟩,
    ⟨3, ![1, 2, 0, 0, 2]⟩,
    ⟨-1, ![1, 2, 0, 2, 0]⟩,
    ⟨-2, ![1, 2, 0, 2, 1]⟩,
    ⟨-1, ![1, 2, 0, 2, 2]⟩,
    ⟨9, ![1, 2, 1, 0, 0]⟩,
    ⟨11, ![1, 2, 1, 0, 1]⟩,
    ⟨2, ![1, 2, 1, 0, 2]⟩,
    ⟨2, ![1, 2, 1, 1, 0]⟩,
    ⟨3, ![1, 2, 1, 1, 1]⟩,
    ⟨1, ![1, 2, 1, 1, 2]⟩,
    ⟨-2, ![1, 2, 1, 2, 0]⟩,
    ⟨-2, ![1, 2, 1, 2, 1]⟩,
    ⟨9, ![1, 2, 2, 0, 0]⟩,
    ⟨4, ![1, 2, 2, 0, 1]⟩,
    ⟨-1, ![1, 2, 2, 0, 2]⟩,
    ⟨4, ![1, 2, 2, 1, 0]⟩,
    ⟨3, ![1, 2, 2, 1, 1]⟩,
    ⟨-1, ![1, 2, 2, 2, 0]⟩,
    ⟨3, ![1, 2, 3, 0, 0]⟩,
    ⟨-1, ![1, 2, 3, 0, 1]⟩,
    ⟨2, ![1, 2, 3, 1, 0]⟩,
    ⟨1, ![1, 3, 0, 0, 0]⟩,
    ⟨2, ![1, 3, 0, 0, 1]⟩,
    ⟨1, ![1, 3, 0, 0, 2]⟩,
    ⟨-1, ![1, 3, 0, 1, 0]⟩,
    ⟨-2, ![1, 3, 0, 1, 1]⟩,
    ⟨-1, ![1, 3, 0, 1, 2]⟩,
    ⟨3, ![1, 3, 1, 0, 0]⟩,
    ⟨4, ![1, 3, 1, 0, 1]⟩,
    ⟨1, ![1, 3, 1, 0, 2]⟩,
    ⟨-2, ![1, 3, 1, 1, 0]⟩,
    ⟨-2, ![1, 3, 1, 1, 1]⟩,
    ⟨3, ![1, 3, 2, 0, 0]⟩,
    ⟨2, ![1, 3, 2, 0, 1]⟩,
    ⟨-1, ![1, 3, 2, 1, 0]⟩,
    ⟨1, ![1, 3, 3, 0, 0]⟩,
    ⟨1, ![2, 0, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 0, 0, 2]⟩,
    ⟨1, ![2, 0, 0, 1, 0]⟩,
    ⟨-1, ![2, 0, 0, 1, 2]⟩,
    ⟨1, ![2, 0, 0, 2, 0]⟩,
    ⟨-1, ![2, 0, 0, 2, 1]⟩,
    ⟨-2, ![2, 0, 0, 2, 2]⟩,
    ⟨2, ![2, 0, 1, 0, 1]⟩,
    ⟨1, ![2, 0, 1, 0, 2]⟩,
    ⟨2, ![2, 0, 1, 1, 0]⟩,
    ⟨2, ![2, 0, 1, 2, 0]⟩,
    ⟨-2, ![2, 0, 1, 2, 1]⟩,
    ⟨-1, ![2, 0, 1, 2, 2]⟩,
    ⟨1, ![2, 0, 2, 0, 1]⟩,
    ⟨1, ![2, 0, 2, 1, 0]⟩,
    ⟨1, ![2, 0, 2, 1, 2]⟩,
    ⟨1, ![2, 0, 2, 2, 0]⟩,
    ⟨-1, ![2, 0, 2, 2, 1]⟩,
    ⟨1, ![2, 0, 2, 2, 2]⟩,
    ⟨2, ![2, 1, 0, 0, 1]⟩,
    ⟨2, ![2, 1, 0, 0, 2]⟩,
    ⟨2, ![2, 1, 0, 1, 0]⟩,
    ⟨-2, ![2, 1, 0, 1, 2]⟩,
    ⟨1, ![2, 1, 0, 2, 0]⟩,
    ⟨-1, ![2, 1, 0, 2, 2]⟩,
    ⟨4, ![2, 1, 1, 0, 1]⟩,
    ⟨2, ![2, 1, 1, 0, 2]⟩,
    ⟨4, ![2, 1, 1, 1, 0]⟩,
    ⟨-1, ![2, 1, 1, 1, 1]⟩,
    ⟨-1, ![2, 1, 1, 1, 2]⟩,
    ⟨2, ![2, 1, 1, 2, 0]⟩,
    ⟨-1, ![2, 1, 1, 2, 1]⟩,
    ⟨-1, ![2, 1, 1, 2, 2]⟩,
    ⟨2, ![2, 1, 2, 0, 1]⟩,
    ⟨2, ![2, 1, 2, 1, 0]⟩,
    ⟨-1, ![2, 1, 2, 1, 1]⟩,
    ⟨1, ![2, 1, 2, 1, 2]⟩,
    ⟨1, ![2, 1, 2, 2, 0]⟩,
    ⟨-1, ![2, 1, 2, 2, 1]⟩,
    ⟨1, ![2, 2, 0, 0, 1]⟩,
    ⟨1, ![2, 2, 0, 0, 2]⟩,
    ⟨1, ![2, 2, 0, 1, 0]⟩,
    ⟨-1, ![2, 2, 0, 1, 2]⟩,
    ⟨1, ![2, 2, 0, 2, 1]⟩,
    ⟨1, ![2, 2, 0, 2, 2]⟩,
    ⟨2, ![2, 2, 1, 0, 1]⟩,
    ⟨1, ![2, 2, 1, 0, 2]⟩,
    ⟨2, ![2, 2, 1, 1, 0]⟩,
    ⟨-1, ![2, 2, 1, 1, 1]⟩,
    ⟨-1, ![2, 2, 1, 1, 2]⟩,
    ⟨1, ![2, 2, 1, 2, 1]⟩,
    ⟨1, ![2, 2, 2, 0, 1]⟩,
    ⟨1, ![2, 2, 2, 1, 0]⟩,
    ⟨-1, ![2, 2, 2, 1, 1]⟩],
   [⟨4, ![0, 0, 0, 0, 0]⟩,
    ⟨4, ![1, 0, 0, 0, 0]⟩],
   [⟨16, ![0, 1, 0, 0, 0]⟩,
    ⟨28, ![0, 1, 0, 0, 1]⟩,
    ⟨12, ![0, 1, 0, 0, 2]⟩,
    ⟨16, ![0, 1, 0, 1, 0]⟩,
    ⟨28, ![0, 1, 0, 1, 1]⟩,
    ⟨12, ![0, 1, 0, 1, 2]⟩,
    ⟨44, ![0, 1, 1, 0, 0]⟩,
    ⟨56, ![0, 1, 1, 0, 1]⟩,
    ⟨4, ![0, 1, 1, 0, 2]⟩,
    ⟨59, ![0, 1, 1, 1, 0]⟩,
    ⟨71, ![0, 1, 1, 1, 1]⟩,
    ⟨4, ![0, 1, 1, 1, 2]⟩,
    ⟨15, ![0, 1, 1, 2, 0]⟩,
    ⟨15, ![0, 1, 1, 2, 1]⟩,
    ⟨40, ![0, 1, 2, 0, 0]⟩,
    ⟨8, ![0, 1, 2, 0, 1]⟩,
    ⟨56, ![0, 1, 2, 1, 0]⟩,
    ⟨16, ![0, 1, 2, 1, 1]⟩,
    ⟨16, ![0, 1, 2, 2, 0]⟩,
    ⟨8, ![0, 1, 2, 2, 1]⟩,
    ⟨4, ![0, 1, 3, 0, 0]⟩,
    ⟨8, ![0, 1, 3, 1, 0]⟩,
    ⟨4, ![0, 1, 3, 2, 0]⟩,
    ⟨56, ![0, 2, 0, 0, 0]⟩,
    ⟨80, ![0, 2, 0, 0, 1]⟩,
    ⟨24, ![0, 2, 0, 0, 2]⟩,
    ⟨72, ![0, 2, 0, 1, 0]⟩,
    ⟨92, ![0, 2, 0, 1, 1]⟩,
    ⟨20, ![0, 2, 0, 1, 2]⟩,
    ⟨20, ![0, 2, 0, 2, 0]⟩,
    ⟨20, ![0, 2, 0, 2, 1]⟩,
    ⟨116, ![0, 2, 1, 0, 0]⟩,
    ⟨88, ![0, 2, 1, 0, 1]⟩,
    ⟨8, ![0, 2, 1, 0, 2]⟩,
    ⟨136, ![0, 2, 1, 1, 0]⟩,
    ⟨88, ![0, 2, 1, 1, 1]⟩,
    ⟨8, ![0, 2, 1, 1, 2]⟩,
    ⟨32, ![0, 2, 1, 2, 0]⟩,
    ⟨16, ![0, 2, 1, 2, 1]⟩,
    ⟨64, ![0, 2, 2, 0, 0]⟩,
    ⟨16, ![0, 2, 2, 0, 1]⟩,
    ⟨64, ![0, 2, 2, 1, 0]⟩,
    ⟨16, ![0, 2, 2, 1, 1]⟩,
    ⟨12, ![0, 2, 2, 2, 0]⟩,
    ⟨8, ![0, 2, 3, 0, 0]⟩,
    ⟨8, ![0, 2, 3, 1, 0]⟩,
    ⟨80, ![0, 3, 0, 0, 0]⟩,
    ⟨80, ![0, 3, 0, 0, 1]⟩,
    ⟨16, ![0, 3, 0, 0, 2]⟩,
    ⟨80, ![0, 3, 0, 1, 0]⟩,
    ⟨64, ![0, 3, 0, 1, 1]⟩,
    ⟨8, ![0, 3, 0, 1, 2]⟩,
    ⟨16, ![0, 3, 0, 2, 0]⟩,
    ⟨8, ![0, 3, 0, 2, 1]⟩,
    ⟨120, ![0, 3, 1, 0, 0]⟩,
    ⟨60, ![0, 3, 1, 0, 1]⟩,
    ⟨4, ![0, 3, 1, 0, 2]⟩,
    ⟨96, ![0, 3, 1, 1, 0]⟩,
    ⟨32, ![0, 3, 1, 1, 1]⟩,
    ⟨12, ![0, 3, 1, 2, 0]⟩,
    ⟨44, ![0, 3, 2, 0, 0]⟩,
    ⟨8, ![0, 3, 2, 0, 1]⟩,
    ⟨24, ![0, 3, 2, 1, 0]⟩,
    ⟨4, ![0, 3, 3, 0, 0]⟩,
    ⟨60, ![0, 4, 0, 0, 0]⟩,
    ⟨40, ![0, 4, 0, 0, 1]⟩,
    ⟨4, ![0, 4, 0, 0, 2]⟩,
    ⟨40, ![0, 4, 0, 1, 0]⟩,
    ⟨16, ![0, 4, 0, 1, 1]⟩,
    ⟨4, ![0, 4, 0, 2, 0]⟩,
    ⟨60, ![0, 4, 1, 0, 0]⟩,
    ⟨16, ![0, 4, 1, 0, 1]⟩,
    ⟨24, ![0, 4, 1, 1, 0]⟩,
    ⟨12, ![0, 4, 2, 0, 0]⟩,
    ⟨24, ![0, 5, 0, 0, 0]⟩,
    ⟨8, ![0, 5, 0, 0, 1]⟩,
    ⟨8, ![0, 5, 0, 1, 0]⟩,
    ⟨12, ![0, 5, 1, 0, 0]⟩,
    ⟨4, ![0, 6, 0, 0, 0]⟩,
    ⟨24, ![1, 1, 0, 0, 0]⟩,
    ⟨36, ![1, 1, 0, 0, 1]⟩,
    ⟨12, ![1, 1, 0, 0, 2]⟩,
    ⟨24, ![1, 1, 0, 1, 0]⟩,
    ⟨36, ![1, 1, 0, 1, 1]⟩,
    ⟨2, ![1, 1, 0, 1, 2]⟩,
    ⟨76, ![1, 1, 1, 0, 0]⟩,
    ⟨84, ![1, 1, 1, 0, 1]⟩,
    ⟨4, ![1, 1, 1, 0, 2]⟩,
    ⟨99, ![1, 1, 1, 1, 0]⟩,
    ⟨97, ![1, 1, 1, 1, 1]⟩,
    ⟨6, ![1, 1, 1, 1, 2]⟩,
    ⟨23, ![1, 1, 1, 2, 0]⟩,
    ⟨17, ![1, 1, 1, 2, 1]⟩,
    ⟨68, ![1, 1, 2, 0, 0]⟩,
    ⟨12, ![1, 1, 2, 0, 1]⟩,
    ⟨96, ![1, 1, 2, 1, 0]⟩,
    ⟨24, ![1, 1, 2, 1, 1]⟩,
    ⟨24, ![1, 1, 2, 2, 0]⟩,
    ⟨8, ![1, 1, 2, 2, 1]⟩,
    ⟨16, ![1, 1, 3, 0, 0]⟩,
    ⟨24, ![1, 1, 3, 1, 0]⟩,
    ⟨8, ![1, 1, 3, 2, 0]⟩,
    ⟨96, ![1, 2, 0, 0, 0]⟩,
    ⟨122, ![1, 2, 0, 0, 1]⟩,
    ⟨22, ![1, 2, 0, 0, 2]⟩,
    ⟨108, ![1, 2, 0, 1, 0]⟩,
    ⟨108, ![1, 2, 0, 1, 1]⟩,
    ⟨4, ![1, 2, 0, 1, 2]⟩,
    ⟨24, ![1, 2, 0, 2, 0]⟩,
    ⟨12, ![1, 2, 0, 2, 1]⟩,
    ⟨216, ![1, 2, 1, 0, 0]⟩,
    ⟨136, ![1, 2, 1, 0, 1]⟩,
    ⟨8, ![1, 2, 1, 0, 2]⟩,
    ⟨232, ![1, 2, 1, 1, 0]⟩,
    ⟨102, ![1, 2, 1, 1, 1]⟩,
    ⟨4, ![1, 2, 1, 1, 2]⟩,
    ⟨36, ![1, 2, 1, 2, 0]⟩,
    ⟨8, ![1, 2, 1, 2, 1]⟩,
    ⟨132, ![1, 2, 2, 0, 0]⟩,
    ⟨16, ![1, 2, 2, 0, 1]⟩,
    ⟨124, ![1, 2, 2, 1, 0]⟩,
    ⟨12, ![1, 2, 2, 1, 1]⟩,
    ⟨20, ![1, 2, 2, 2, 0]⟩,
    ⟨20, ![1, 2, 3, 0, 0]⟩,
    ⟨16, ![1, 2, 3, 1, 0]⟩,
    ⟨152, ![1, 3, 0, 0, 0]⟩,
    ⟨128, ![1, 3, 0, 0, 1]⟩,
    ⟨16, ![1, 3, 0, 0, 2]⟩,
    ⟨132, ![1, 3, 0, 1, 0]⟩,
    ⟨62, ![1, 3, 0, 1, 1]⟩,
    ⟨12, ![1, 3, 0, 2, 0]⟩,
    ⟨236, ![1, 3, 1, 0, 0]⟩,
    ⟨84, ![1, 3, 1, 0, 1]⟩,
    ⟨4, ![1, 3, 1, 0, 2]⟩,
    ⟨160, ![1, 3, 1, 1, 0]⟩,
    ⟨24, ![1, 3, 1, 1, 1]⟩,
    ⟨16, ![1, 3, 1, 2, 0]⟩,
    ⟨92, ![1, 3, 2, 0, 0]⟩,
    ⟨8, ![1, 3, 2, 0, 1]⟩,
    ⟨44, ![1, 3, 2, 1, 0]⟩,
    ⟨8, ![1, 3, 3, 0, 0]⟩,
    ⟨120, ![1, 4, 0, 0, 0]⟩,
    ⟨64, ![1, 4, 0, 0, 1]⟩,
    ⟨4, ![1, 4, 0, 0, 2]⟩,
    ⟨60, ![1, 4, 0, 1, 0]⟩,
    ⟨12, ![1, 4, 0, 1, 1]⟩,
    ⟨4, ![1, 4, 0, 2, 0]⟩,
    ⟨120, ![1, 4, 1, 0, 0]⟩,
    ⟨20, ![1, 4, 1, 0, 1]⟩,
    ⟨40, ![1, 4, 1, 1, 0]⟩,
    ⟨24, ![1, 4, 2, 0, 0]⟩,
    ⟨48, ![1, 5, 0, 0, 0]⟩,
    ⟨12, ![1, 5, 0, 0, 1]⟩,
    ⟨12, ![1, 5, 0, 1, 0]⟩,
    ⟨24, ![1, 5, 1, 0, 0]⟩,
    ⟨8, ![1, 6, 0, 0, 0]⟩,
    ⟨8, ![2, 1, 0, 0, 0]⟩,
    ⟨20, ![2, 1, 0, 0, 1]⟩,
    ⟨16, ![2, 1, 0, 0, 2]⟩,
    ⟨20, ![2, 1, 0, 1, 0]⟩,
    ⟨32, ![2, 1, 1, 0, 0]⟩,
    ⟨52, ![2, 1, 1, 0, 1]⟩,
    ⟨8, ![2, 1, 1, 0, 2]⟩,
    ⟨60, ![2, 1, 1, 1, 0]⟩,
    ⟨27, ![2, 1, 1, 1, 1]⟩,
    ⟨15, ![2, 1, 1, 2, 0]⟩,
    ⟨28, ![2, 1, 2, 0, 0]⟩,
    ⟨12, ![2, 1, 2, 0, 1]⟩,
    ⟨48, ![2, 1, 2, 1, 0]⟩,
    ⟨12, ![2, 1, 2, 2, 0]⟩,
    ⟨8, ![2, 1, 3, 0, 0]⟩,
    ⟨12, ![2, 1, 3, 1, 0]⟩,
    ⟨4, ![2, 1, 3, 2, 0]⟩,
    ⟨40, ![2, 2, 0, 0, 0]⟩,
    ⟨70, ![2, 2, 0, 0, 1]⟩,
    ⟨18, ![2, 2, 0, 0, 2]⟩,
    ⟨64, ![2, 2, 0, 1, 0]⟩,
    ⟨30, ![2, 2, 0, 1, 1]⟩,
    ⟨20, ![2, 2, 0, 2, 0]⟩,
    ⟨100, ![2, 2, 1, 0, 0]⟩,
    ⟨80, ![2, 2, 1, 0, 1]⟩,
    ⟨4, ![2, 2, 1, 0, 2]⟩,
    ⟨120, ![2, 2, 1, 1, 0]⟩,
    ⟨8, ![2, 2, 1, 1, 1]⟩,
    ⟨20, ![2, 2, 1, 2, 0]⟩,
    ⟨64, ![2, 2, 2, 0, 0]⟩,
    ⟨8, ![2, 2, 2, 0, 1]⟩,
    ⟨56, ![2, 2, 2, 1, 0]⟩,
    ⟨8, ![2, 2, 2, 2, 0]⟩,
    ⟨12, ![2, 2, 3, 0, 0]⟩,
    ⟨6, ![2, 2, 3, 1, 0]⟩,
    ⟨72, ![2, 3, 0, 0, 0]⟩,
    ⟨68, ![2, 3, 0, 0, 1]⟩,
    ⟨4, ![2, 3, 0, 0, 2]⟩,
    ⟨72, ![2, 3, 0, 1, 0]⟩,
    ⟨8, ![2, 3, 0, 1, 1]⟩,
    ⟨8, ![2, 3, 0, 2, 0]⟩,
    ⟨116, ![2, 3, 1, 0, 0]⟩,
    ⟨36, ![2, 3, 1, 0, 1]⟩,
    ⟨68, ![2, 3, 1, 1, 0]⟩,
    ⟨4, ![2, 3, 1, 2, 0]⟩,
    ⟨48, ![2, 3, 2, 0, 0]⟩,
    ⟨14, ![2, 3, 2, 1, 0]⟩,
    ⟨4, ![2, 3, 3, 0, 0]⟩,
    ⟨60, ![2, 4, 0, 0, 0]⟩,
    ⟨28, ![2, 4, 0, 0, 1]⟩,
    ⟨24, ![2, 4, 0, 1, 0]⟩,
    ⟨60, ![2, 4, 1, 0, 0]⟩,
    ⟨4, ![2, 4, 1, 0, 1]⟩,
    ⟨10, ![2, 4, 1, 1, 0]⟩,
    ⟨12, ![2, 4, 2, 0, 0]⟩,
    ⟨24, ![2, 5, 0, 0, 0]⟩,
    ⟨4, ![2, 5, 0, 0, 1]⟩,
    ⟨2, ![2, 5, 0, 1, 0]⟩,
    ⟨12, ![2, 5, 1, 0, 0]⟩,
    ⟨4, ![2, 6, 0, 0, 0]⟩,
    ⟨4, ![3, 1, 0, 0, 1]⟩,
    ⟨4, ![3, 1, 0, 0, 2]⟩,
    ⟨4, ![3, 1, 0, 1, 0]⟩,
    ⟨4, ![3, 1, 0, 2, 0]⟩,
    ⟨12, ![3, 1, 1, 0, 1]⟩,
    ⟨4, ![3, 1, 1, 0, 2]⟩,
    ⟨12, ![3, 1, 1, 1, 0]⟩,
    ⟨4, ![3, 1, 1, 1, 2]⟩,
    ⟨8, ![3, 1, 1, 2, 0]⟩,
    ⟨4, ![3, 1, 2, 0, 1]⟩,
    ⟨4, ![3, 1, 2, 1, 0]⟩,
    ⟨4, ![3, 1, 2, 2, 0]⟩,
    ⟨16, ![3, 2, 0, 0, 1]⟩,
    ⟨3, ![3, 2, 0, 0, 2]⟩,
    ⟨16, ![3, 2, 0, 1, 0]⟩,
    ⟨5, ![3, 2, 0, 2, 0]⟩,
    ⟨20, ![3, 2, 1, 0, 1]⟩,
    ⟨20, ![3, 2, 1, 1, 0]⟩,
    ⟨4, ![3, 2, 1, 2, 0]⟩,
    ⟨4, ![3, 2, 2, 0, 1]⟩,
    ⟨4, ![3, 2, 2, 1, 0]⟩,
    ⟨16, ![3, 3, 0, 0, 1]⟩,
    ⟨16, ![3, 3, 0, 1, 0]⟩,
    ⟨8, ![3, 3, 1, 0, 1]⟩,
    ⟨8, ![3, 3, 1, 1, 0]⟩,
    ⟨4, ![3, 4, 0, 0, 1]⟩,
    ⟨4, ![3, 4, 0, 1, 0]⟩],
   [⟨⟨4, ![0, 1, 0, 0, 1]⟩, 1⟩,
    ⟨⟨8, ![0, 1, 0, 1, 0]⟩, 1⟩,
    ⟨⟨8, ![0, 1, 0, 1, 1]⟩, 1⟩,
    ⟨⟨5, ![0, 1, 1, 1, 0]⟩, 1⟩,
    ⟨⟨2, ![0, 1, 1, 1, 1]⟩, 1⟩,
    ⟨⟨4, ![1, 1, 1, 1, 0]⟩, 1⟩,
    ⟨⟨2, ![1, 2, 0, 0, 1]⟩, 1⟩,
    ⟨⟨4, ![1, 2, 0, 1, 0]⟩, 1⟩,
    ⟨⟨4, ![1, 1, 0, 0, 0]⟩, 2⟩,
    ⟨⟨4, ![1, 1, 0, 0, 1]⟩, 2⟩,
    ⟨⟨4, ![0, 0, 0, 0, 0]⟩, 3⟩,
    ⟨⟨4, ![0, 0, 0, 1, 0]⟩, 3⟩,
    ⟨⟨4, ![0, 0, 1, 0, 0]⟩, 3⟩,
    ⟨⟨4, ![0, 0, 1, 1, 0]⟩, 3⟩,
    ⟨⟨4, ![1, 0, 0, 0, 0]⟩, 3⟩,
    ⟨⟨4, ![1, 0, 0, 1, 0]⟩, 3⟩,
    ⟨⟨4, ![1, 0, 1, 0, 0]⟩, 3⟩,
    ⟨⟨4, ![1, 0, 1, 1, 0]⟩, 3⟩,
    ⟨⟨4, ![1, 1, 0, 0, 0]⟩, 3⟩,
    ⟨⟨4, ![1, 1, 1, 0, 0]⟩, 3⟩,
    ⟨⟨2, ![2, 2, 1, 1, 0]⟩, 6⟩,
    ⟨⟨2, ![2, 3, 0, 1, 0]⟩, 6⟩,
    ⟨⟨3, ![3, 2, 0, 0, 0]⟩, 4⟩,
    ⟨⟨4, ![3, 2, 1, 0, 0]⟩, 4⟩,
    ⟨⟨4, ![3, 3, 0, 0, 0]⟩, 4⟩,
    ⟨⟨4, ![1, 1, 0, 0, 2]⟩, 0⟩,
    ⟨⟨8, ![0, 1, 1, 0, 1]⟩, 7⟩,
    ⟨⟨8, ![0, 1, 1, 1, 1]⟩, 7⟩,
    ⟨⟨8, ![0, 1, 2, 0, 0]⟩, 7⟩,
    ⟨⟨8, ![0, 1, 2, 1, 0]⟩, 7⟩,
    ⟨⟨4, ![0, 2, 1, 0, 1]⟩, 7⟩,
    ⟨⟨4, ![0, 2, 2, 0, 0]⟩, 7⟩,
    ⟨⟨6, ![1, 1, 0, 1, 1]⟩, 7⟩,
    ⟨⟨4, ![1, 1, 1, 0, 1]⟩, 7⟩,
    ⟨⟨4, ![1, 1, 1, 2, 0]⟩, 7⟩,
    ⟨⟨4, ![1, 1, 2, 0, 0]⟩, 7⟩,
    ⟨⟨4, ![1, 1, 2, 1, 0]⟩, 7⟩,
    ⟨⟨6, ![1, 2, 0, 1, 1]⟩, 7⟩,
    ⟨⟨8, ![1, 2, 0, 2, 0]⟩, 7⟩,
    ⟨⟨4, ![1, 2, 1, 0, 1]⟩, 7⟩,
    ⟨⟨4, ![1, 2, 2, 0, 0]⟩, 7⟩,
    ⟨⟨4, ![1, 3, 0, 1, 0]⟩, 7⟩,
    ⟨⟨4, ![2, 1, 1, 2, 0]⟩, 7⟩,
    ⟨⟨4, ![2, 2, 1, 1, 0]⟩, 7⟩,
    ⟨⟨4, ![2, 3, 0, 1, 0]⟩, 7⟩,
    ⟨⟨2, ![0, 1, 1, 1, 1]⟩, 5⟩,
    ⟨⟨4, ![0, 2, 0, 1, 1]⟩, 5⟩,
    ⟨⟨8, ![1, 1, 0, 0, 1]⟩, 5⟩,
    ⟨⟨4, ![2, 1, 0, 1, 1]⟩, 5⟩]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem row43_1 (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes 43 i)) < -expectation (weight U) exceptional)
    (horder : x 1 ≤ x 2) : 0 < SectionBudget.evaluate x (polynomial (terms 43)) := by
  have h9 : 0 ≤ (generator43_9).value x :=
    dcf_nonneg U (axes 43) 0 costMap43_9 (by decide +kernel) x hx hc
  have h86 : 0 < (generator43_86).value x :=
    lift_pos U 0 (TripleSectionData.axes 13) (axes 43) faceMap43_86
      (by decide +kernel) (by decide +kernel) divisor86 divisor86_pos x hx hc
  have h87 : 0 < (generator43_87).value x :=
    lift_pos U 0 (FourSectionData.axes 28) (axes 43) faceMap43_87
      (by decide +kernel) (by decide +kernel) divisor87 divisor87_pos x hx hc
  have h99 : 0 < (generator43_99).value x :=
    lift_pos U 16 (FourSectionData.axes 28) (axes 43) faceMap43_99
      (by decide +kernel) (by decide +kernel) divisor99 divisor99_pos x hx hc
  have h100 : 0 ≤ (generator43_100).value x :=
    differenceSquare_nonneg x 3 4 (1) (1)
  have h101 : 0 < (generator43_101).value x :=
    dff_pos U (axes 43) 0 costMap43_101 (by decide +kernel) x hx hc
  have h102 : 0 ≤ (generator43_102).value x :=
    differenceSquare_nonneg x 2 4 (1) (1)
  have h103 : 0 ≤ (generator43_103).value x :=
    dcf_nonneg U (axes 43) 16 costMap43_103 (by decide +kernel) x hx hc
  have hg (i : Fin 8) : 0 ≤ (generators43_1 i).value x := by
    fin_cases i
    · exact h9
    · exact h86.le
    · exact h87.le
    · exact h99.le
    · exact h100
    · exact h101.le
    · exact h102
    · exact h103
  have hs (i : Fin 8) (hi : strict43_1 i = true) : 0 < (generators43_1 i).value x := by
    fin_cases i
    · change false = true at hi
      cases hi
    · exact h86
    · exact h87
    · exact h99
    · change false = true at hi
      cases hi
    · exact h101
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact ordered_product_pos 2 1 (by decide) 6 generators43_1 strict43_1 _ certificate43_1
    (by decide +kernel) (by decide +kernel) x hx horder hg hs

private theorem row43_pos : PositiveOnBudget (axes 43) (terms 43) := by
  intro U x hx hc
  rcases le_total (x 2) (x 1) with h | h
  · exact row43_0 U x hx hc h
  · exact row43_1 U x hx hc h

private def costMap44_9 : Fin 3 ↪ Fin 5 := ⟨![0, 1, 3], by decide +kernel⟩

private def generator44_9 : Expr 5 := dcf costMap44_9

private def costMap44_104 : Fin 3 ↪ Fin 5 := ⟨![4, 1, 2], by decide +kernel⟩

private def generator44_104 : Expr 5 := crossed costMap44_104

private def faceMap44_105 : Fin 4 → Fin 5 := ![1, 2, 3, 4]

private def generator44_105 : Expr 5 := .table (liftTable faceMap44_105 divisor105)

private def generator44_106 : Expr 5 := differenceSquare 0 2 (1) (1)

private def generator44_107 : Expr 5 := differenceSquare 0 4 (1) (1)

private def generator44_108 : Expr 5 := differenceSquare 1 4 (1) (1)

private def generators44_0 : Fin 6 → Expr 5 := ![generator44_9, generator44_104, generator44_105, generator44_106, generator44_107, generator44_108]
private def strict44_0 : Fin 6 → Bool := ![false, true, true, false, false, false]
private def certificate44_0 : List (Certificate 5 6) := [
  ⟨[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 0]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 0]⟩],
   []⟩,
  ⟨[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 1]⟩,
    ⟨2, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 1]⟩,
    ⟨2, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0, 0]⟩,
    ⟨1, ![0, 0, 2, 1, 0]⟩,
    ⟨2, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 1]⟩,
    ⟨1, ![0, 1, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 1, 1]⟩,
    ⟨4, ![0, 1, 1, 0, 0]⟩,
    ⟨2, ![0, 1, 1, 1, 0]⟩,
    ⟨2, ![0, 1, 2, 0, 0]⟩,
    ⟨-1, ![0, 1, 2, 0, 1]⟩,
    ⟨1, ![0, 1, 2, 1, 0]⟩,
    ⟨-1, ![0, 1, 2, 1, 1]⟩,
    ⟨1, ![0, 2, 0, 0, 0]⟩,
    ⟨1, ![0, 2, 0, 1, 1]⟩,
    ⟨2, ![0, 2, 1, 0, 0]⟩,
    ⟨-1, ![0, 2, 1, 0, 1]⟩,
    ⟨1, ![0, 2, 1, 1, 1]⟩,
    ⟨1, ![0, 2, 2, 0, 0]⟩,
    ⟨-1, ![0, 2, 2, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 0, 1, 1]⟩,
    ⟨2, ![1, 0, 1, 0, 0]⟩,
    ⟨1, ![1, 0, 1, 0, 1]⟩,
    ⟨2, ![1, 0, 1, 1, 0]⟩,
    ⟨1, ![1, 0, 1, 1, 1]⟩,
    ⟨1, ![1, 0, 2, 0, 0]⟩,
    ⟨1, ![1, 0, 2, 1, 0]⟩,
    ⟨2, ![1, 1, 0, 0, 0]⟩,
    ⟨1, ![1, 1, 0, 0, 1]⟩,
    ⟨-1, ![1, 1, 0, 1, 1]⟩,
    ⟨4, ![1, 1, 1, 0, 0]⟩,
    ⟨1, ![1, 1, 1, 0, 1]⟩,
    ⟨1, ![1, 1, 1, 1, 0]⟩,
    ⟨-1, ![1, 1, 1, 1, 1]⟩,
    ⟨2, ![1, 1, 2, 0, 0]⟩,
    ⟨1, ![1, 1, 2, 1, 0]⟩,
    ⟨1, ![1, 2, 0, 0, 0]⟩,
    ⟨-1, ![1, 2, 0, 1, 0]⟩,
    ⟨2, ![1, 2, 1, 0, 0]⟩,
    ⟨-1, ![1, 2, 1, 1, 0]⟩,
    ⟨1, ![1, 2, 2, 0, 0]⟩,
    ⟨1, ![2, 0, 0, 1, 0]⟩,
    ⟨1, ![2, 0, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 1, 1, 0]⟩,
    ⟨1, ![2, 1, 0, 1, 0]⟩,
    ⟨1, ![2, 1, 1, 1, 0]⟩],
   [⟨34, ![0, 0, 0, 0, 0]⟩,
    ⟨4, ![0, 0, 0, 0, 1]⟩,
    ⟨2, ![0, 1, 0, 0, 0]⟩],
   [⟨34, ![0, 0, 0, 0, 0]⟩,
    ⟨38, ![0, 0, 0, 0, 1]⟩,
    ⟨4, ![0, 0, 0, 0, 2]⟩,
    ⟨34, ![0, 0, 0, 1, 0]⟩,
    ⟨38, ![0, 0, 0, 1, 1]⟩,
    ⟨4, ![0, 0, 0, 1, 2]⟩,
    ⟨38, ![0, 0, 1, 0, 0]⟩,
    ⟨8, ![0, 0, 1, 0, 1]⟩,
    ⟨36, ![0, 0, 1, 1, 0]⟩,
    ⟨4, ![0, 0, 2, 0, 0]⟩,
    ⟨2, ![0, 0, 2, 1, 0]⟩,
    ⟨104, ![0, 1, 0, 0, 0]⟩,
    ⟨82, ![0, 1, 0, 0, 1]⟩,
    ⟨8, ![0, 1, 0, 0, 2]⟩,
    ⟨70, ![0, 1, 0, 1, 0]⟩,
    ⟨78, ![0, 1, 0, 1, 1]⟩,
    ⟨8, ![0, 1, 0, 1, 2]⟩,
    ⟨150, ![0, 1, 1, 0, 0]⟩,
    ⟨18, ![0, 1, 1, 0, 1]⟩,
    ⟨108, ![0, 1, 1, 1, 0]⟩,
    ⟨20, ![0, 1, 1, 1, 1]⟩,
    ⟨46, ![0, 1, 2, 0, 0]⟩,
    ⟨38, ![0, 1, 2, 1, 0]⟩,
    ⟨108, ![0, 2, 0, 0, 0]⟩,
    ⟨50, ![0, 2, 0, 0, 1]⟩,
    ⟨4, ![0, 2, 0, 0, 2]⟩,
    ⟨38, ![0, 2, 0, 1, 0]⟩,
    ⟨42, ![0, 2, 0, 1, 1]⟩,
    ⟨4, ![0, 2, 0, 1, 2]⟩,
    ⟨188, ![0, 2, 1, 0, 0]⟩,
    ⟨22, ![0, 2, 1, 0, 1]⟩,
    ⟨76, ![0, 2, 1, 1, 0]⟩,
    ⟨80, ![0, 2, 2, 0, 0]⟩,
    ⟨38, ![0, 2, 2, 1, 0]⟩,
    ⟨2, ![0, 2, 2, 1, 1]⟩,
    ⟨40, ![0, 3, 0, 0, 0]⟩,
    ⟨6, ![0, 3, 0, 0, 1]⟩,
    ⟨2, ![0, 3, 0, 1, 0]⟩,
    ⟨80, ![0, 3, 1, 0, 0]⟩,
    ⟨8, ![0, 3, 1, 0, 1]⟩,
    ⟨40, ![0, 3, 2, 0, 0]⟩,
    ⟨2, ![0, 3, 2, 0, 1]⟩,
    ⟨2, ![0, 3, 2, 1, 0]⟩,
    ⟨2, ![0, 4, 0, 0, 0]⟩,
    ⟨4, ![0, 4, 1, 0, 0]⟩,
    ⟨2, ![0, 4, 2, 0, 0]⟩,
    ⟨34, ![1, 0, 0, 0, 0]⟩,
    ⟨38, ![1, 0, 0, 0, 1]⟩,
    ⟨4, ![1, 0, 0, 0, 2]⟩,
    ⟨34, ![1, 0, 0, 1, 0]⟩,
    ⟨34, ![1, 0, 0, 1, 1]⟩,
    ⟨68, ![1, 0, 1, 0, 0]⟩,
    ⟨42, ![1, 0, 1, 0, 1]⟩,
    ⟨4, ![1, 0, 1, 0, 2]⟩,
    ⟨68, ![1, 0, 1, 1, 0]⟩,
    ⟨38, ![1, 0, 1, 1, 1]⟩,
    ⟨1, ![1, 0, 1, 1, 2]⟩,
    ⟨34, ![1, 0, 2, 0, 0]⟩,
    ⟨4, ![1, 0, 2, 0, 1]⟩,
    ⟨34, ![1, 0, 2, 1, 0]⟩,
    ⟨4, ![1, 0, 2, 1, 1]⟩,
    ⟨70, ![1, 1, 0, 0, 0]⟩,
    ⟨44, ![1, 1, 0, 0, 1]⟩,
    ⟨4, ![1, 1, 0, 0, 2]⟩,
    ⟨70, ![1, 1, 0, 1, 0]⟩,
    ⟨40, ![1, 1, 0, 1, 1]⟩,
    ⟨4, ![1, 1, 0, 1, 2]⟩,
    ⟨140, ![1, 1, 1, 0, 0]⟩,
    ⟨52, ![1, 1, 1, 0, 1]⟩,
    ⟨4, ![1, 1, 1, 0, 2]⟩,
    ⟨106, ![1, 1, 1, 1, 0]⟩,
    ⟨70, ![1, 1, 2, 0, 0]⟩,
    ⟨8, ![1, 1, 2, 0, 1]⟩,
    ⟨36, ![1, 1, 2, 1, 0]⟩,
    ⟨4, ![1, 1, 2, 1, 1]⟩,
    ⟨38, ![1, 2, 0, 0, 0]⟩,
    ⟨6, ![1, 2, 0, 0, 1]⟩,
    ⟨38, ![1, 2, 0, 1, 0]⟩,
    ⟨2, ![1, 2, 0, 1, 1]⟩,
    ⟨76, ![1, 2, 1, 0, 0]⟩,
    ⟨10, ![1, 2, 1, 0, 1]⟩,
    ⟨29, ![1, 2, 1, 1, 0]⟩,
    ⟨2, ![1, 2, 1, 1, 1]⟩,
    ⟨38, ![1, 2, 2, 0, 0]⟩,
    ⟨4, ![1, 2, 2, 0, 1]⟩,
    ⟨2, ![1, 2, 2, 1, 0]⟩,
    ⟨2, ![1, 3, 0, 0, 0]⟩,
    ⟨2, ![1, 3, 0, 1, 0]⟩,
    ⟨4, ![1, 3, 1, 0, 0]⟩,
    ⟨2, ![1, 3, 1, 1, 0]⟩,
    ⟨2, ![1, 3, 2, 0, 0]⟩,
    ⟨34, ![2, 0, 0, 1, 0]⟩,
    ⟨38, ![2, 0, 0, 1, 1]⟩,
    ⟨4, ![2, 0, 0, 1, 2]⟩,
    ⟨34, ![2, 0, 1, 1, 0]⟩,
    ⟨4, ![2, 0, 1, 1, 1]⟩,
    ⟨36, ![2, 1, 0, 1, 0]⟩,
    ⟨4, ![2, 1, 0, 1, 1]⟩,
    ⟨32, ![2, 1, 1, 1, 0]⟩,
    ⟨4, ![2, 1, 1, 1, 1]⟩,
    ⟨2, ![2, 2, 0, 1, 0]⟩,
    ⟨2, ![2, 2, 1, 1, 0]⟩],
   [⟨⟨2, ![0, 0, 1, 0, 0]⟩, 1⟩,
    ⟨⟨4, ![0, 0, 1, 0, 1]⟩, 1⟩,
    ⟨⟨4, ![0, 0, 1, 1, 0]⟩, 1⟩,
    ⟨⟨4, ![0, 0, 1, 1, 1]⟩, 1⟩,
    ⟨⟨4, ![0, 1, 1, 0, 1]⟩, 1⟩,
    ⟨⟨4, ![1, 0, 0, 1, 1]⟩, 1⟩,
    ⟨⟨28, ![0, 0, 1, 0, 0]⟩, 2⟩,
    ⟨⟨2, ![0, 1, 0, 1, 1]⟩, 3⟩,
    ⟨⟨4, ![0, 1, 1, 1, 0]⟩, 4⟩,
    ⟨⟨3, ![1, 0, 1, 1, 0]⟩, 5⟩,
    ⟨⟨6, ![0, 0, 1, 0, 1]⟩, 0⟩]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem row44_0 (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes 44 i)) < -expectation (weight U) exceptional)
    (horder : x 1 ≤ x 0) : 0 < SectionBudget.evaluate x (polynomial (terms 44)) := by
  have h9 : 0 ≤ (generator44_9).value x :=
    dcf_nonneg U (axes 44) 0 costMap44_9 (by decide +kernel) x hx hc
  have h104 : 0 < (generator44_104).value x :=
    ccf_pos U (axes 44) 2 costMap44_104 (by decide +kernel) x hx hc
  have h105 : 0 < (generator44_105).value x :=
    lift_pos U 3 (FourSectionData.axes 37) (axes 44) faceMap44_105
      (by decide +kernel) (by decide +kernel) divisor105 divisor105_pos x hx hc
  have h106 : 0 ≤ (generator44_106).value x :=
    differenceSquare_nonneg x 0 2 (1) (1)
  have h107 : 0 ≤ (generator44_107).value x :=
    differenceSquare_nonneg x 0 4 (1) (1)
  have h108 : 0 ≤ (generator44_108).value x :=
    differenceSquare_nonneg x 1 4 (1) (1)
  have hg (i : Fin 6) : 0 ≤ (generators44_0 i).value x := by
    fin_cases i
    · exact h9
    · exact h104.le
    · exact h105.le
    · exact h106
    · exact h107
    · exact h108
  have hs (i : Fin 6) (hi : strict44_0 i = true) : 0 < (generators44_0 i).value x := by
    fin_cases i
    · change false = true at hi
      cases hi
    · exact h104
    · exact h105
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact ordered_product_pos 0 1 (by decide) 4 generators44_0 strict44_0 _ certificate44_0
    (by decide +kernel) (by decide +kernel) x hx horder hg hs

private def generators44_1 : Fin 3 → Expr 5 := ![generator44_9, generator44_104, generator44_105]
private def strict44_1 : Fin 3 → Bool := ![false, true, true]
private def certificate44_1 : List (Certificate 5 3) := [
  ⟨[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 0]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 1, 0, 0]⟩],
   []⟩,
  ⟨[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 1]⟩,
    ⟨2, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 1]⟩,
    ⟨2, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0, 0]⟩,
    ⟨1, ![0, 0, 2, 1, 0]⟩,
    ⟨2, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 1]⟩,
    ⟨1, ![0, 1, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 1, 1]⟩,
    ⟨4, ![0, 1, 1, 0, 0]⟩,
    ⟨2, ![0, 1, 1, 1, 0]⟩,
    ⟨2, ![0, 1, 2, 0, 0]⟩,
    ⟨-1, ![0, 1, 2, 0, 1]⟩,
    ⟨1, ![0, 1, 2, 1, 0]⟩,
    ⟨-1, ![0, 1, 2, 1, 1]⟩,
    ⟨1, ![0, 2, 0, 0, 0]⟩,
    ⟨1, ![0, 2, 0, 1, 1]⟩,
    ⟨2, ![0, 2, 1, 0, 0]⟩,
    ⟨-1, ![0, 2, 1, 0, 1]⟩,
    ⟨1, ![0, 2, 1, 1, 1]⟩,
    ⟨1, ![0, 2, 2, 0, 0]⟩,
    ⟨-1, ![0, 2, 2, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 0, 1, 1]⟩,
    ⟨2, ![1, 0, 1, 0, 0]⟩,
    ⟨1, ![1, 0, 1, 0, 1]⟩,
    ⟨2, ![1, 0, 1, 1, 0]⟩,
    ⟨1, ![1, 0, 1, 1, 1]⟩,
    ⟨1, ![1, 0, 2, 0, 0]⟩,
    ⟨1, ![1, 0, 2, 1, 0]⟩,
    ⟨2, ![1, 1, 0, 0, 0]⟩,
    ⟨1, ![1, 1, 0, 0, 1]⟩,
    ⟨-1, ![1, 1, 0, 1, 1]⟩,
    ⟨4, ![1, 1, 1, 0, 0]⟩,
    ⟨1, ![1, 1, 1, 0, 1]⟩,
    ⟨1, ![1, 1, 1, 1, 0]⟩,
    ⟨-1, ![1, 1, 1, 1, 1]⟩,
    ⟨2, ![1, 1, 2, 0, 0]⟩,
    ⟨1, ![1, 1, 2, 1, 0]⟩,
    ⟨1, ![1, 2, 0, 0, 0]⟩,
    ⟨-1, ![1, 2, 0, 1, 0]⟩,
    ⟨2, ![1, 2, 1, 0, 0]⟩,
    ⟨-1, ![1, 2, 1, 1, 0]⟩,
    ⟨1, ![1, 2, 2, 0, 0]⟩,
    ⟨1, ![2, 0, 0, 1, 0]⟩,
    ⟨1, ![2, 0, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 1, 1, 0]⟩,
    ⟨1, ![2, 1, 0, 1, 0]⟩,
    ⟨1, ![2, 1, 1, 1, 0]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩],
   [⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨1, ![0, 0, 0, 2, 1]⟩,
    ⟨1, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 2, 0]⟩,
    ⟨2, ![0, 1, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 1, 1]⟩,
    ⟨1, ![0, 1, 0, 2, 1]⟩,
    ⟨2, ![0, 1, 1, 1, 0]⟩,
    ⟨1, ![0, 2, 0, 2, 1]⟩,
    ⟨1, ![0, 2, 1, 2, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 1]⟩,
    ⟨4, ![1, 0, 0, 1, 0]⟩,
    ⟨3, ![1, 0, 0, 1, 1]⟩,
    ⟨2, ![1, 0, 0, 2, 0]⟩,
    ⟨2, ![1, 0, 0, 2, 1]⟩,
    ⟨2, ![1, 0, 1, 0, 0]⟩,
    ⟨1, ![1, 0, 1, 0, 1]⟩,
    ⟨6, ![1, 0, 1, 1, 0]⟩,
    ⟨2, ![1, 0, 1, 1, 1]⟩,
    ⟨3, ![1, 0, 1, 2, 0]⟩,
    ⟨1, ![1, 0, 1, 2, 1]⟩,
    ⟨1, ![1, 0, 2, 0, 0]⟩,
    ⟨2, ![1, 0, 2, 1, 0]⟩,
    ⟨1, ![1, 0, 2, 2, 0]⟩,
    ⟨2, ![1, 1, 0, 0, 0]⟩,
    ⟨1, ![1, 1, 0, 0, 1]⟩,
    ⟨3, ![1, 1, 0, 1, 0]⟩,
    ⟨1, ![1, 1, 0, 2, 1]⟩,
    ⟨4, ![1, 1, 1, 0, 0]⟩,
    ⟨1, ![1, 1, 1, 0, 1]⟩,
    ⟨6, ![1, 1, 1, 1, 0]⟩,
    ⟨1, ![1, 1, 1, 2, 0]⟩,
    ⟨1, ![1, 1, 1, 2, 1]⟩,
    ⟨2, ![1, 1, 2, 0, 0]⟩,
    ⟨3, ![1, 1, 2, 1, 0]⟩,
    ⟨1, ![1, 1, 2, 2, 0]⟩,
    ⟨1, ![1, 2, 0, 0, 0]⟩,
    ⟨2, ![1, 2, 1, 0, 0]⟩,
    ⟨1, ![1, 2, 1, 1, 0]⟩,
    ⟨1, ![1, 2, 2, 0, 0]⟩,
    ⟨1, ![1, 2, 2, 1, 0]⟩,
    ⟨2, ![2, 0, 0, 0, 0]⟩,
    ⟨1, ![2, 0, 0, 0, 1]⟩,
    ⟨4, ![2, 0, 0, 1, 0]⟩,
    ⟨1, ![2, 0, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 2, 0]⟩,
    ⟨1, ![2, 0, 0, 2, 1]⟩,
    ⟨4, ![2, 0, 1, 0, 0]⟩,
    ⟨1, ![2, 0, 1, 0, 1]⟩,
    ⟨7, ![2, 0, 1, 1, 0]⟩,
    ⟨2, ![2, 0, 1, 2, 0]⟩,
    ⟨2, ![2, 0, 2, 0, 0]⟩,
    ⟨3, ![2, 0, 2, 1, 0]⟩,
    ⟨1, ![2, 0, 2, 2, 0]⟩,
    ⟨2, ![2, 1, 0, 0, 0]⟩,
    ⟨1, ![2, 1, 0, 1, 0]⟩,
    ⟨4, ![2, 1, 1, 0, 0]⟩,
    ⟨3, ![2, 1, 1, 1, 0]⟩,
    ⟨2, ![2, 1, 2, 0, 0]⟩,
    ⟨2, ![2, 1, 2, 1, 0]⟩,
    ⟨1, ![3, 0, 0, 0, 0]⟩,
    ⟨1, ![3, 0, 0, 1, 0]⟩,
    ⟨2, ![3, 0, 1, 0, 0]⟩,
    ⟨2, ![3, 0, 1, 1, 0]⟩,
    ⟨1, ![3, 0, 2, 0, 0]⟩,
    ⟨1, ![3, 0, 2, 1, 0]⟩],
   [⟨⟨1, ![0, 0, 1, 0, 0]⟩, 1⟩,
    ⟨⟨2, ![0, 0, 1, 1, 0]⟩, 1⟩,
    ⟨⟨1, ![0, 0, 1, 2, 0]⟩, 1⟩,
    ⟨⟨1, ![0, 1, 1, 0, 0]⟩, 1⟩,
    ⟨⟨1, ![0, 1, 1, 1, 0]⟩, 1⟩,
    ⟨⟨1, ![1, 0, 1, 0, 0]⟩, 1⟩,
    ⟨⟨1, ![1, 0, 1, 1, 0]⟩, 1⟩,
    ⟨⟨1, ![0, 0, 0, 0, 0]⟩, 2⟩,
    ⟨⟨1, ![0, 1, 0, 1, 0]⟩, 0⟩,
    ⟨⟨1, ![0, 1, 1, 1, 0]⟩, 0⟩]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem row44_1 (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes 44 i)) < -expectation (weight U) exceptional)
    (horder : x 0 ≤ x 1) : 0 < SectionBudget.evaluate x (polynomial (terms 44)) := by
  have h9 : 0 ≤ (generator44_9).value x :=
    dcf_nonneg U (axes 44) 0 costMap44_9 (by decide +kernel) x hx hc
  have h104 : 0 < (generator44_104).value x :=
    ccf_pos U (axes 44) 2 costMap44_104 (by decide +kernel) x hx hc
  have h105 : 0 < (generator44_105).value x :=
    lift_pos U 3 (FourSectionData.axes 37) (axes 44) faceMap44_105
      (by decide +kernel) (by decide +kernel) divisor105 divisor105_pos x hx hc
  have hg (i : Fin 3) : 0 ≤ (generators44_1 i).value x := by
    fin_cases i
    · exact h9
    · exact h104.le
    · exact h105.le
  have hs (i : Fin 3) (hi : strict44_1 i = true) : 0 < (generators44_1 i).value x := by
    fin_cases i
    · change false = true at hi
      cases hi
    · exact h104
    · exact h105
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact ordered_product_pos 1 0 (by decide) 3 generators44_1 strict44_1 _ certificate44_1
    (by decide +kernel) (by decide +kernel) x hx horder hg hs

private theorem row44_pos : PositiveOnBudget (axes 44) (terms 44) := by
  intro U x hx hc
  rcases le_total (x 1) (x 0) with h | h
  · exact row44_0 U x hx hc h
  · exact row44_1 U x hx hc h

/-- These rows are covered by two complementary weak orders. -/
def cases : Finset (Fin 73) := {19, 43, 44}

theorem evaluate_pos (j : Fin 73) (hj : j ∈ cases) : PositiveOnBudget (axes j) (terms j) := by
  simp only [cases, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · exact row19_pos
  · exact row43_pos
  · exact row44_pos

end OMA.MDO4.FiveChamberOrder
