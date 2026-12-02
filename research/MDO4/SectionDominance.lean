import MDO4.PrincipalSectionPositivity

/-! Exact positivity certificates obtained by deleting one ordinary axis. -/

namespace OMA.MDO4.SectionDominance

open scoped BigOperators
open SectionPolynomial (Term value value_nonneg polynomial)
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open BudgetSymmetry (stabilizerUnitary ordinaryCost_stabilizer exceptional_stabilizer)
open PrincipalSectionPositivity (mergeTerms value_mergeTerms)

variable {s : ℕ}

private abbrev termValue (x : Fin s → ℝ) (t : Term s) : ℝ :=
  (t.coefficient : ℝ) * ∏ i, x i ^ t.powers i

private theorem value_eq_sum (x : Fin s → ℝ) (l : List (Term s)) :
    value x l = (l.map (termValue x)).sum := by
  induction l with
  | nil => rfl
  | cons t l ih => simp only [value, List.map_cons, List.sum_cons, ih]

private theorem value_append (x : Fin s → ℝ) (l r : List (Term s)) :
    value x (l ++ r) = value x l + value x r := by
  simp only [value_eq_sum, List.map_append, List.sum_append]

/-- The inclusion of the lower-dimensional coordinates after an axis deletion
and a possible reordering. -/
def keep (removed : Fin (s+1)) (order : Equiv.Perm (Fin s)) (i : Fin s) : Fin (s+1) :=
  removed.succAbove (order i)

private def liftTerm (removed : Fin (s+1)) (order : Equiv.Perm (Fin s))
    (degree : ℕ) (scale : ℤ) (t : Term s) : Term (s+1) :=
  ⟨scale * t.coefficient, removed.insertNth degree (t.powers ∘ order.symm)⟩

private theorem termValue_liftTerm (x : Fin (s+1) → ℝ) (removed : Fin (s+1))
    (order : Equiv.Perm (Fin s)) (degree : ℕ) (scale : ℤ) (t : Term s) :
    termValue x (liftTerm removed order degree scale t) =
      (scale : ℝ) * x removed ^ degree * termValue (x ∘ keep removed order) t := by
  simp only [termValue, liftTerm, Int.cast_mul]
  rw [Fin.prod_univ_succAbove _ removed]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Function.comp_apply, keep]
  have hprod := (Equiv.prod_comp order (fun i =>
    x (removed.succAbove i) ^ t.powers (order.symm i))).symm
  simp only [Equiv.symm_apply_apply] at hprod
  rw [hprod]
  ring

private theorem value_liftTerms (x : Fin (s+1) → ℝ) (removed : Fin (s+1))
    (order : Equiv.Perm (Fin s)) (degree : ℕ) (scale : ℤ) (l : List (Term s)) :
    value x (l.map (liftTerm removed order degree scale)) =
      (scale : ℝ) * x removed ^ degree * value (x ∘ keep removed order) l := by
  induction l with
  | nil => simp [value]
  | cons t l ih =>
    rw [List.map_cons]
    change termValue x (liftTerm removed order degree scale t) +
      value x (l.map (liftTerm removed order degree scale)) = _
    rw [termValue_liftTerm, ih]
    simp only [value, mul_add]

private def weightValue (u : ℝ) (weights : List (ℕ × ℕ)) : ℝ :=
  (weights.map fun w => (w.2 : ℝ) * u ^ w.1).sum

private theorem weightValue_nonneg (u : ℝ) (hu : 0 ≤ u) (weights : List (ℕ × ℕ)) :
    0 ≤ weightValue u weights := by
  induction weights with
  | nil => exact le_rfl
  | cons w weights ih =>
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu _)) ih

private def subtractSlices (removed : Fin (s+1)) (order : Equiv.Perm (Fin s))
    (lower : List (Term s)) (weights : List (ℕ × ℕ)) : List (Term (s+1)) :=
  weights.flatMap fun w => lower.map (liftTerm removed order w.1 (-(w.2 : ℤ)))

private theorem value_subtractSlices (x : Fin (s+1) → ℝ) (removed : Fin (s+1))
    (order : Equiv.Perm (Fin s)) (lower : List (Term s)) (weights : List (ℕ × ℕ)) :
    value x (subtractSlices removed order lower weights) =
      -weightValue (x removed) weights * value (x ∘ keep removed order) lower := by
  induction weights with
  | nil => simp [subtractSlices, weightValue, value]
  | cons w weights ih =>
    simp only [subtractSlices, List.flatMap_cons, value_append, value_liftTerms, Int.cast_neg,
      Int.cast_natCast, weightValue, List.map_cons, List.sum_cons] at *
    rw [ih]
    ring

private def scaleTerm (a : ℕ) (t : Term s) : Term s :=
  ⟨(a : ℤ) * t.coefficient, t.powers⟩

private theorem value_scale (x : Fin s → ℝ) (a : ℕ) (l : List (Term s)) :
    value x (l.map (scaleTerm a)) = (a : ℝ) * value x l := by
  induction l with
  | nil => simp [value]
  | cons t l ih =>
    simp only [List.map_cons, value, scaleTerm, Int.cast_mul, Int.cast_natCast, ih, mul_add, mul_assoc]

private def residual (removed : Fin (s+1)) (order : Equiv.Perm (Fin s)) (a : ℕ)
    (weights : List (ℕ × ℕ)) (upper : List (Term (s+1))) (lower : List (Term s)) :
    List (Term (s+1)) :=
  upper.map (scaleTerm a) ++ subtractSlices removed order lower ((0,a) :: weights)

/-- Check that the cleared upper polynomial dominates the lower polynomial
times a multiplier with constant at least the denominator. The pairs in
`weights` give the degree and nonnegative integer coefficient of each
additional multiplier term. -/
def check (removed : Fin (s+1)) (order : Equiv.Perm (Fin s)) (a : ℕ)
    (weights : List (ℕ × ℕ)) (upper : List (Term (s+1))) (lower : List (Term s)) : Bool :=
  (mergeTerms (residual removed order a weights upper lower)).all (fun t => decide (0 ≤ t.coefficient))

/-- A successful dominance test carries strict positivity of the lower
section to the upper one on the nonnegative orthant. -/
theorem value_pos_of_check (removed : Fin (s+1)) (order : Equiv.Perm (Fin s)) (a : ℕ) (ha : 0 < a)
    (weights : List (ℕ × ℕ)) (upper : List (Term (s+1))) (lower : List (Term s))
    (hc : check removed order a weights upper lower = true) (x : Fin (s+1) → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hlower : 0 < value (x ∘ keep removed order) lower) : 0 < value x upper := by
  have hn := value_nonneg x hx (mergeTerms (residual removed order a weights upper lower))
    (by simpa only [check, List.all_eq_true, decide_eq_true_eq] using hc)
  rw [value_mergeTerms, residual, value_append, value_scale, value_subtractSlices] at hn
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hw : 0 < weightValue (x removed) ((0, a) :: weights) := by
    change 0 < (a : ℝ) * x removed ^ 0 + weightValue (x removed) weights
    simpa only [pow_zero, mul_one] using add_pos_of_pos_of_nonneg ha' (weightValue_nonneg _ (hx removed) _)
  exact (mul_pos_iff_of_pos_left ha').1
    (by linarith only [hn, mul_pos hw hlower])

/-- Dropping a nonnegative axis cost and relabeling the remaining coordinates
preserve the strict budget. -/
theorem restricted_budget (U : Unitary4) (removed : Fin (s+1)) (order : Equiv.Perm (Fin s))
    (r : Fin 24) (aUpper : Fin (s+1) ↪ Fin 13) (aLower : Fin s ↪ Fin 13)
    (haxes : ∀ i, ContactOrbitData.axis r (aLower i) = aUpper (keep removed order i))
    (x : Fin (s+1) → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i * ordinaryCost (weight U) (aUpper i)) <
      -expectation (weight U) exceptional) :
    (∑ i, (x ∘ keep removed order) i * ordinaryCost (weight (stabilizerUnitary r U)) (aLower i)) <
      -expectation (weight (stabilizerUnitary r U)) exceptional := by
  rw [exceptional_stabilizer]
  simp only [Function.comp_apply, ordinaryCost_stabilizer, haxes, keep]
  rw [Equiv.sum_comp order (fun i => x (removed.succAbove i) *
    ordinaryCost (weight U) (aUpper (removed.succAbove i)))]
  rw [Fin.sum_univ_succAbove _ removed] at hcost
  linarith only [hcost, mul_nonneg (hx removed) (ordinaryCost_nonneg U (aUpper removed))]

/-- Transfer strict budget positivity from a lower section by an exact
dominance check and a canonical stabilizer witness. -/
theorem evaluate_pos_of_check (U : Unitary4) (removed : Fin (s+1)) (order : Equiv.Perm (Fin s))
    (r : Fin 24) (aUpper : Fin (s+1) ↪ Fin 13) (aLower : Fin s ↪ Fin 13)
    (haxes : ∀ i, ContactOrbitData.axis r (aLower i) = aUpper (keep removed order i))
    (a : ℕ) (ha : 0 < a) (weights : List (ℕ × ℕ)) (upper : List (Term (s+1))) (lower : List (Term s))
    (hc : check removed order a weights upper lower = true)
    (hLower : ∀ (V : Unitary4) (y : Fin s → ℝ), (∀ i, 0 ≤ y i) →
      (∑ i, y i * ordinaryCost (weight V) (aLower i)) < -expectation (weight V) exceptional →
      0 < SectionBudget.evaluate y (polynomial lower))
    (x : Fin (s+1) → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i * ordinaryCost (weight U) (aUpper i)) <
      -expectation (weight U) exceptional) :
    0 < SectionBudget.evaluate x (polynomial upper) := by
  have hy := hLower (stabilizerUnitary r U) (x ∘ keep removed order) (fun i => hx (keep removed order i))
    (restricted_budget U removed order r aUpper aLower haxes x hx hcost)
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] at hy ⊢
  exact value_pos_of_check removed order a ha weights upper lower hc x hx hy

end OMA.MDO4.SectionDominance
