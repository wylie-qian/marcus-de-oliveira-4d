import MDO4.CompactChamberCertificate

/-! A checked cone certificate on the shared section with a computed remainder. -/

namespace OMA.MDO4.CompactChamberTable

open SectionExpression (Expr)
open SectionPolynomial (Term value value_nonneg)
open SectionSupportTable (positiveCoefficients positive_of_coefficients)

variable {s n : ℕ}

/-- Reuse this table for a constant multiplier. -/
def constTable (a : ℤ) : List (Term s) := [⟨a, fun _ => 0⟩]

structure Certificate (s n : ℕ) where
  sectionTable : List (Term s)
  multiplier : List (Term s)
  weights : Fin n → List (Term s)
  commonFactors : List (List (Term s))
  anchor : ℤ
  degrees : Fin s → ℕ
  bits : ℕ

private def weightedFactors (weight : List (Term s)) (factors : List (List (Term s))) : Expr s :=
  factors.foldr (fun f rest => .mul (.table f) rest) (.table weight)

private theorem weightedFactors_value (weight : List (Term s)) (factors : List (List (Term s)))
    (x : Fin s → ℝ) : (weightedFactors weight factors).value x =
      (factors.map (value x)).prod * value x weight := by
  induction factors with
  | nil => simp [weightedFactors, Expr.value]
  | cons f factors ih =>
    change value x f * (weightedFactors weight factors).value x = _
    rw [ih, List.map_cons, List.prod_cons, mul_assoc]

private def checkedRemainder (p : Expr s) (g : Fin n → Expr s) (c : Certificate s n) : Bool :=
  SectionExpression.checkNonnegativeAt c.degrees c.bits
    (CompactChamberCertificate.remainder p (.table c.multiplier)
      (fun i => weightedFactors (c.weights i) c.commonFactors) g c.anchor)

/-- Check the multiplier, the weights, a strict anchor and the computed residual. -/
def checkExpression (p : Expr s) (g : Fin n → Expr s) (strict : Fin n → Bool) (c : Certificate s n) : Bool :=
  positiveCoefficients c.multiplier &&
    (c.commonFactors.all positiveCoefficients &&
      (decide (∀ i, (c.weights i).all (fun t => decide (0 ≤ t.coefficient)) = true) &&
        (decide (0 ≤ c.anchor) &&
          ((decide (0 < c.anchor) || decide (∃ i, strict i = true ∧ positiveCoefficients (c.weights i) = true)) &&
            checkedRemainder p g c))))

def check (g : Fin n → Expr s) (strict : Fin n → Bool) (c : Certificate s n) : Bool :=
  checkExpression (.table c.sectionTable) g strict c

private theorem value_pos (l : List (Term s)) (h : positiveCoefficients l = true)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 < value x l := by
  simpa only [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] using
    positive_of_coefficients l h x hx

/-- The sign test on the residual proves positivity of the section expression. -/
theorem expression_pos (p : Expr s) (g : Fin n → Expr s) (strict : Fin n → Bool) (c : Certificate s n)
    (h : checkExpression p g strict c = true) (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ i, 0 ≤ (g i).value x) (hs : ∀ i, strict i = true → 0 < (g i).value x) :
    0 < p.value x := by
  simp only [checkExpression, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hm, hf, hw, ha, hstrict, hr⟩ := h
  have hp : 0 < (c.commonFactors.map (value x)).prod := by
    apply List.prod_pos
    intro v hv
    obtain ⟨f, hmem, rfl⟩ := List.mem_map.mp hv
    exact value_pos f (List.all_eq_true.mp hf f hmem) x hx
  refine CompactChamberCertificate.factor_pos c.degrees c.bits p
    (.table c.multiplier) (fun i => weightedFactors (c.weights i) c.commonFactors) g c.anchor
    hr x hx (value_pos _ hm x hx) ?_ hg ha ?_
  · intro i
    rw [weightedFactors_value]
    exact mul_nonneg hp.le (value_nonneg x hx _ (by
      simpa only [List.all_eq_true, decide_eq_true_eq] using hw i))
  · rcases hstrict with h | ⟨i, hstrict, hweight⟩
    · exact Or.inl h
    · refine Or.inr ⟨i, ?_, hs i hstrict⟩
      rw [weightedFactors_value]
      exact mul_pos hp (value_pos _ hweight x hx)

/-- The sign test on the residual proves positivity of the original section table. -/
theorem section_pos (g : Fin n → Expr s) (strict : Fin n → Bool) (c : Certificate s n)
    (h : check g strict c = true) (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ i, 0 ≤ (g i).value x) (hs : ∀ i, strict i = true → 0 < (g i).value x) :
    0 < value x c.sectionTable :=
  expression_pos (.table c.sectionTable) g strict c h x hx hg hs

end OMA.MDO4.CompactChamberTable
