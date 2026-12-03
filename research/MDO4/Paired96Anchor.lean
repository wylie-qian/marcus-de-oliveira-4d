import MDO4.Paired96Polynomial

/-! The strict constant in the three crossed coefficients of the paired comparison. -/
namespace OMA.MDO4.Paired96Anchor

open Matrix SectionExpression
open SectionPolynomial (Term value)
open FiveChamberCertificate (constant coordinate constant_value coordinate_value)
open FiveChamberCoordinates (power power_value)
open Paired96Polynomial (marginTerms margin_value)

private def removeCrossed : List (Term 6) → List (Term 3) :=
  List.filterMap fun t =>
    if t.powers 3 = 0 ∧ t.powers 4 = 0 ∧ t.powers 5 = 0 then
      some ⟨t.coefficient,t.powers ∘ Fin.castAdd 3⟩
    else none

private theorem value_remove (a b c : ℝ) (l : List (Term 6)) :
    value ![a,b,c] (removeCrossed l) = value ![a,b,c,0,0,0] l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    by_cases h₃ : t.powers 3 = 0 <;> by_cases h₄ : t.powers 4 = 0 <;> by_cases h₅ : t.powers 5 = 0 <;>
      simp [removeCrossed,SectionPolynomial.value,← ih,Fin.prod_univ_three,Fin.prod_univ_six,h₃,h₄,h₅]

private def anchorExpression : Expr 3 := power
  (.mul (.mul (.add (constant 1) (coordinate 0)) (.add (constant 1) (coordinate 1)))
    (.add (constant 1) (coordinate 2))) 3

set_option maxRecDepth 65000 in
set_option maxHeartbeats 52000000 in
private theorem anchor_checked : checkMixedSlices ![3,3,3] 12
    (.table (removeCrossed (SixSectionData.terms 96))) anchorExpression = true := by decide +kernel

private theorem anchor (a b c : ℝ) : value ![a,b,c,0,0,0] (SixSectionData.terms 96) =
    ((1+a)*(1+b)*(1+c))^3 := by
  have h := value_eq_of_checkMixedSlices _ _ _ _ anchor_checked (![a,b,c] : Fin 3 → ℝ)
  change value ![a,b,c] (removeCrossed _) = _ at h
  rw [value_remove] at h
  simpa [anchorExpression,constant_value,coordinate_value,Expr.value,power_value] using h

/-- Clearing the chart can retain a strict anchor on each of its boundaries. -/
theorem margin_at_zero (a b c : ℝ) : value ![a,b,c,0,0,0] marginTerms =
    4*((1+a)*(1+b)*(1+c))^3 := by
  rw [margin_value]
  simp only [Matrix.cons_val,anchor,Paired96Matching.delta,Paired96Matching.K,Paired96Matching.P]
  ring

end OMA.MDO4.Paired96Anchor
