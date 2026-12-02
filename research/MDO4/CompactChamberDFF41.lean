import MDO4.CompactChamberDFF41Low
import MDO4.SixDoubleCapHigh

/-! The low cone check and high analytic estimate cover six-axis row 41. -/

namespace OMA.MDO4.CompactChamberDFF41

open scoped BigOperators
open SixSectionData (axes terms)
open SectionFactorBudget (PositiveOnBudget)
open SectionPolynomial (Term value)
open SectionEmbedding (liftTable)
open DoubleDCFHighParameters (retained)

private theorem value_filter_of_zero (x : Fin 6 → ℝ) (hx : x 5 = 0) (p : List (Term 6)) :
    value x p = value x (p.filter (fun t => t.powers 5 == 0)) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    by_cases hz : t.powers 5 = 0
    · simp only [List.filter_cons, beq_iff_eq, hz, if_true, value, ih]
    · have hp : (∏ i, x i ^ t.powers i) = 0 := Finset.prod_eq_zero (Finset.mem_univ 5) (by
        rw [hx, zero_pow hz])
      simp only [List.filter_cons, beq_iff_eq, hz, if_false, value, hp, mul_zero, zero_add, ih]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 220000000 in
private theorem evaluate_pos_of_zero
    (lower18 : PositiveOnBudget (FiveSectionData.axes 18) (FiveSectionData.terms 18))
    {U : SpectralOrbit.Unitary4} (x : Fin 6 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : DoubleDCFHighParameters.Budget U x) (hzero : x 5 = 0) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (terms 41)) := by
  have hd := SectionEmbedding.restrict_budget U 0 (FiveSectionData.axes 18) (axes 41) retained
    (by decide +kernel) x hx hc
  have hpos := lower18 (BudgetSymmetry.stabilizerUnitary 0 U)
    (x ∘ retained) (fun _ => hx _) hd
  have he := SectionExpression.value_eq_of_check 3 (.table ((terms 41).filter (fun t => t.powers 5 == 0)))
    (.table (liftTable retained (FiveSectionData.terms 18))) (by decide +kernel) x
  simp only [SectionExpression.Expr.value] at he
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] at hpos ⊢
  rw [value_filter_of_zero x hzero, he, SectionEmbedding.value_lift retained retained.injective]
  exact hpos

/-- The three chambers include the zero boundary of the spectator coefficient. -/
theorem evaluate_pos_of_lower
    (lower18 : PositiveOnBudget (FiveSectionData.axes 18) (FiveSectionData.terms 18)) :
    PositiveOnBudget (axes 41) (terms 41) := by
  intro U x hx hc
  rcases (hx 5).eq_or_lt with hzero | hpos
  · exact evaluate_pos_of_zero lower18 x hx hc hzero.symm
  rcases le_or_gt (x 1 * x 2) (1 - x 0 * x 1) with hlow | hhigh
  · exact CompactChamberDFF41Low.evaluate_pos_of_cap_and_lower lower18 U x hx hc hlow
  · exact SixDoubleCapHigh.evaluate_pos_of_high U x hx hc hpos hhigh

theorem evaluate_pos : PositiveOnBudget (axes 41) (terms 41) :=
  evaluate_pos_of_lower (FiveCompleteSigns.evaluate_pos 18)

end OMA.MDO4.CompactChamberDFF41
