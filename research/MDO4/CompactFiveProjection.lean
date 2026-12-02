import MDO4.SectionDominance
import MDO4.SectionEmbedding
import MDO4.SectionExpression

/-! Pass a verified strict section sign to a zero-coordinate face. -/

namespace OMA.MDO4.CompactFiveProjection

open scoped BigOperators
open SectionPolynomial (Term value)
open SectionFactorBudget (PositiveOnBudget)
open SectionDominance (keep)
open SectionEmbedding (liftTable)
open BudgetSymmetry (stabilizerUnitary ordinaryCost_stabilizer exceptional_stabilizer)
open BlockGapCoordinates (ordinaryCost expectation exceptional)

variable {s : ℕ}

private theorem value_filter_of_zero (x : Fin (s+1) → ℝ) (i : Fin (s+1)) (hx : x i = 0)
    (p : List (Term (s+1))) : value x p = value x (p.filter (fun t => t.powers i == 0)) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    by_cases hz : t.powers i = 0
    · simp only [List.filter_cons, beq_iff_eq, hz, if_true, value, ih]
    · have hp : (∏ k, x k ^ t.powers k) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [hx, zero_pow hz])
      simp only [List.filter_cons, beq_iff_eq, hz, if_false, value, hp, mul_zero, zero_add, ih]

/-- A checked zero-coordinate identity transfers positivity to the smaller genuine budget. -/
theorem positive_face (d : ℕ) (removed : Fin (s+1)) (order : Equiv.Perm (Fin s)) (r : Fin 24)
    (upper : Fin (s+1) ↪ Fin 13) (lower : Fin s ↪ Fin 13)
    (haxes : ∀ i, ContactOrbitData.axis r (upper (keep removed order i)) = lower i)
    (q : List (Term (s+1))) (p : List (Term s))
    (he : SectionExpression.check d (.table (q.filter (fun t => t.powers removed == 0)))
      (.table (liftTable (keep removed order) p)) = true)
    (hq : PositiveOnBudget upper q) : PositiveOnBudget lower p := by
  intro U x hx hc
  let y := Fin.insertNth (α := fun _ : Fin (s+1) => ℝ) removed 0 (x ∘ order.symm)
  have hz : y removed = 0 := by simp [y]
  have hy (j : Fin (s+1)) : 0 ≤ y j := by
    refine Fin.succAboveCases removed hz.ge (fun i => ?_) j
    simpa only [y, Fin.insertNth_apply_succAbove, Function.comp_apply] using hx (order.symm i)
  have ha : ∀ i, ContactOrbitData.axis r (upper (removed.succAbove (order i))) = lower i := haxes
  have hcost : (∑ j, y j * ordinaryCost (weight (stabilizerUnitary r U)) (upper j)) <
      -expectation (weight (stabilizerUnitary r U)) exceptional := by
    rw [Fin.sum_univ_succAbove _ removed, hz, zero_mul, zero_add, exceptional_stabilizer]
    simp only [y, Fin.insertNth_apply_succAbove, Function.comp_apply, ordinaryCost_stabilizer]
    rw [← Equiv.sum_comp order (fun i => x (order.symm i) *
      ordinaryCost (weight U) (ContactOrbitData.axis r (upper (removed.succAbove i))))]
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, ha] using hc
  have hp := hq (stabilizerUnitary r U) y hy hcost
  have hkeep : Function.Injective (keep removed order) := Fin.succAbove_right_injective.comp order.injective
  have heq : y ∘ keep removed order = x := by
    ext i
    simp [y, keep, Function.comp_def]
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] at hp ⊢
  rw [value_filter_of_zero y removed hz] at hp
  have hv := SectionExpression.value_eq_of_check d _ _ he y
  simp only [SectionExpression.Expr.value] at hv
  rwa [hv, SectionEmbedding.value_lift _ hkeep, heq] at hp

end OMA.MDO4.CompactFiveProjection
