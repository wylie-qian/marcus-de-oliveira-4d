import MDO4.SectionExpression

/-! Compute sparse terms directly from a small arithmetic expression. -/

namespace OMA.MDO4.CompactCoefficientExpressions

open scoped BigOperators
open SectionPolynomial (Term value)
open SectionExpression (Expr)

variable {s : ℕ}

private def mulTerm (a b : Term s) : Term s :=
  ⟨a.coefficient * b.coefficient, fun i => a.powers i + b.powers i⟩

private def mul (a b : List (Term s)) : List (Term s) :=
  a.flatMap fun t => b.map (mulTerm t)

private def negTerm (a : Term s) : Term s := ⟨-a.coefficient, a.powers⟩

/-- Expand additions, products and signs into a sparse list. Repeated monomials add on evaluation. -/
def terms : Expr s → List (Term s)
  | .table l => l
  | .add a b => terms a ++ terms b
  | .mul a b => mul (terms a) (terms b)
  | .neg a => (terms a).map negTerm

section
variable {R : Type*} [CommRing R]

private def termValue (x : Fin s → R) (t : Term s) : R :=
  (t.coefficient : R) * ∏ i, x i ^ t.powers i

private theorem value_append (x : Fin s → R) (a b : List (Term s)) :
    value x (a ++ b) = value x a + value x b := by
  induction a with
  | nil => simp [value]
  | cons t a ih => simp only [List.cons_append, value, ih, add_assoc]

private theorem term_mul (x : Fin s → R) (a b : Term s) :
    termValue x (mulTerm a b) = termValue x a * termValue x b := by
  simp only [termValue, mulTerm, Int.cast_mul, pow_add, Finset.prod_mul_distrib]
  ring

private theorem value_row (x : Fin s → R) (a : Term s) (b : List (Term s)) :
    value x (b.map (mulTerm a)) = termValue x a * value x b := by
  induction b with
  | nil => simp [value]
  | cons t b ih =>
    change termValue x (mulTerm a t) + value x (b.map (mulTerm a)) =
      termValue x a * (termValue x t + value x b)
    rw [term_mul, ih, mul_add]

private theorem value_mul (x : Fin s → R) (a b : List (Term s)) :
    value x (mul a b) = value x a * value x b := by
  induction a with
  | nil => simp [mul, value]
  | cons t a ih =>
    change value x (b.map (mulTerm t) ++ mul a b) = (termValue x t + value x a) * value x b
    rw [value_append, value_row, ih, add_mul]

private theorem value_neg (x : Fin s → R) (l : List (Term s)) :
    value x (l.map negTerm) = -value x l := by
  induction l with
  | nil => simp [value]
  | cons t l ih =>
    change termValue x (negTerm t) + value x (l.map negTerm) = -(termValue x t + value x l)
    simp [termValue, negTerm, ih, add_comm]

@[simp] theorem value_terms (e : Expr s) (x : Fin s → R) : value x (terms e) = e.value x := by
  induction e <;> simp [terms, Expr.value, value_append, value_mul, value_neg, *]

end
end OMA.MDO4.CompactCoefficientExpressions
