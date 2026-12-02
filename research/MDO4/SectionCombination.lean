import MDO4.SectionExpression
import MDO4.SectionFactorBudget

/-! Positivity from a nonnegative monomial combination with an unshifted positive term. -/
namespace OMA.MDO4.SectionCombination

open SectionExpression (Expr)
open SectionPolynomial (Term value polynomial)
open SectionFactorBudget (PositiveOnBudget)
variable {s k : ℕ}

def constant (n : ℕ) : Expr s := .table [⟨(n:ℤ),fun _ => 0⟩]

private theorem value_constant (n : ℕ) (x : Fin s → ℝ) : (constant n).value x = (n:ℝ) := by
  simp [constant, Expr.value, value]

private def weighted (g : Fin k → List (Term s)) (r : List (Term s)) :
    List (Term s × Fin k) → Expr s
  | [] => .table r
  | (t,j) :: rest => .add (.mul (.table [t]) (.table (g j))) (weighted g r rest)

private def rightSide (g : Fin k → List (Term s)) (anchor : Fin k) (b : ℕ)
    (r : List (Term s)) (ls : List (Term s × Fin k)) : Expr s :=
  .add (.mul (constant b) (.table (g anchor))) (weighted g r ls)

/-- All weights and residual coefficients are nonnegative; the anchor has a positive weight. -/
def check (d a b : ℕ) (q : List (Term s)) (g : Fin k → List (Term s)) (anchor : Fin k)
    (r : List (Term s)) (ls : List (Term s × Fin k)) : Bool :=
  decide (0 < a ∧ 0 < b) && r.all (fun t => decide (0 ≤ t.coefficient)) &&
    ls.all (fun p => decide (0 ≤ p.1.coefficient)) &&
    SectionExpression.check d (.mul (constant a) (.table q)) (rightSide g anchor b r ls)

private theorem weighted_nonneg (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (g : Fin k → List (Term s)) (r : List (Term s)) (hr : ∀ t ∈ r, 0 ≤ t.coefficient)
    (ls : List (Term s × Fin k)) (hl : ∀ p ∈ ls, 0 ≤ p.1.coefficient)
    (hg : ∀ p ∈ ls, 0 ≤ value x (g p.2)) : 0 ≤ (weighted g r ls).value x := by
  induction ls with
  | nil => exact SectionPolynomial.value_nonneg x hx r hr
  | cons p ls ih =>
    obtain ⟨t,j⟩ := p
    apply add_nonneg _ (ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
      (fun u hu => hg u (List.mem_cons_of_mem _ hu)))
    apply mul_nonneg _ (hg _ List.mem_cons_self)
    exact SectionPolynomial.value_nonneg x hx [t] (fun v hv =>
      (List.mem_singleton.mp hv).symm ▸ hl _ List.mem_cons_self)

/-- An anchored monomial combination is positive, including at vanishing coordinates. -/
theorem value_pos_of_check (d a b : ℕ) (q : List (Term s))
    (g : Fin k → List (Term s)) (anchor : Fin k) (r : List (Term s)) (ls : List (Term s × Fin k))
    (hc : check d a b q g anchor r ls = true) (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hanchor : 0 < value x (g anchor)) (hpieces : ∀ p ∈ ls, 0 ≤ value x (g p.2)) :
    0 < value x q := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨ha,hb⟩,hr⟩,hl⟩,hid⟩ := hc
  have hw := weighted_nonneg x hx g r hr ls hl hpieces
  have he := SectionExpression.value_eq_of_check d _ _ hid x
  change (constant a).value x * value x q = (constant b).value x * value x (g anchor) +
    (weighted g r ls).value x at he
  rw [value_constant, value_constant] at he
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  exact (mul_pos_iff_of_pos_left ha').1 (he ▸ add_pos_of_pos_of_nonneg (mul_pos hb' hanchor) hw)

/-- Use the positivity of the supplied unitary generators throughout their actual budget. -/
theorem positive_of_check (axes : Fin s ↪ Fin 13) (d a b : ℕ) (q : List (Term s))
    (g : Fin k → List (Term s)) (anchor : Fin k) (r : List (Term s)) (ls : List (Term s × Fin k))
    (hc : check d a b q g anchor r ls = true) (hanchor : PositiveOnBudget axes (g anchor))
    (hpieces : ∀ p ∈ ls, PositiveOnBudget axes (g p.2)) : PositiveOnBudget axes q := by
  intro U x hx hcost
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  apply value_pos_of_check d a b q g anchor r ls hc x hx
  · simpa only [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] using hanchor U x hx hcost
  · intro u hu
    simpa only [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] using (hpieces u hu U x hx hcost).le

end OMA.MDO4.SectionCombination
