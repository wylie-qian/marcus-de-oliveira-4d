import MDO4.SixRow96PackedReuse

/-! Compute metadata for a cleared chart directly from the factor metadata. -/
namespace OMA.MDO4.CompactTail96Metrics

open scoped BigOperators
open SectionExpression (Expr)
open SectionPolynomial (Term)
open FiveChamberCertificate (constant)
open FiveChamberCoordinates (power)
open LaurentSection (Chart factors cleared)

private theorem bound_power {n : ℕ} (a : Expr n) (k : ℕ) :
    (power a k).coefficientBound = a.coefficientBound^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change (power a k).coefficientBound*a.coefficientBound = _
      rw [ih,pow_succ]

private theorem degree_power {n : ℕ} (a : Expr n) (i : Fin n) (k : ℕ) :
    (power a k).coordinateDegree i = a.coordinateDegree i*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change (power a k).coordinateDegree i+a.coordinateDegree i = _
      rw [ih,Nat.mul_succ]

private theorem bound_factors {s n m : ℕ} (c : Chart s n m) (e : Fin m → ℕ) :
    (factors c e).coefficientBound = ∏ j, (c.factor j).coefficientBound^(e j) := by
  rw [← List.prod_ofFn]
  have he : (List.ofFn fun j => power (c.factor j) (e j)).map Expr.coefficientBound =
      List.ofFn (fun j => (c.factor j).coefficientBound^(e j)) := by
    rw [List.map_ofFn]
    congr 1
    funext j
    exact bound_power _ _
  rw [← he]
  unfold factors
  generalize (List.ofFn fun j => power (c.factor j) (e j)) = l
  induction l with
  | nil => rfl
  | cons a l ih =>
      change a.coefficientBound * _ = a.coefficientBound * (l.map Expr.coefficientBound).prod
      exact congrArg (a.coefficientBound * ·) ih

private theorem degree_factors {s n m : ℕ} (c : Chart s n m) (e : Fin m → ℕ) (i : Fin n) :
    (factors c e).coordinateDegree i = ∑ j, (c.factor j).coordinateDegree i*(e j) := by
  rw [← List.sum_ofFn]
  have he : (List.ofFn fun j => power (c.factor j) (e j)).map (fun a => a.coordinateDegree i) =
      List.ofFn (fun j => (c.factor j).coordinateDegree i*(e j)) := by
    rw [List.map_ofFn]
    congr 1
    funext j
    exact degree_power _ _ _
  rw [← he]
  unfold factors
  generalize (List.ofFn fun j => power (c.factor j) (e j)) = l
  induction l with
  | nil => rfl
  | cons a l ih =>
      change a.coordinateDegree i + _ = a.coordinateDegree i + (l.map fun p => p.coordinateDegree i).sum
      exact congrArg (a.coordinateDegree i + ·) ih

/-- Exponents of the named factors after clearing one monomial. -/
def powers {s n m : ℕ} (c : Chart s n m) (D : Fin m → ℕ) (t : Term s) (j : Fin m) : ℕ :=
  D j+(∑ i, c.numerator i j*t.powers i)-(∑ i, c.denominator i j*t.powers i)

/-- Sum of the separate monomial bounds in the cleared expression. -/
theorem bound_cleared {s n m : ℕ} (c : Chart s n m) (D : Fin m → ℕ) (l : List (Term s)) :
    (cleared c D l).coefficientBound = (l.map fun t =>
      t.coefficient.natAbs*(∏ j, (c.factor j).coefficientBound^(powers c D t j))).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
      change t.coefficient.natAbs*(factors c (powers c D t)).coefficientBound +
        (cleared c D l).coefficientBound = _
      rw [bound_factors,ih]
      rfl

/-- Any common bound for the separate monomial degrees bounds the cleared expression. -/
theorem degree_cleared_le {s n m : ℕ} (c : Chart s n m) (D : Fin m → ℕ) (l : List (Term s))
    (i : Fin n) (d : ℕ) (h : ∀ t ∈ l, (∑ j, (c.factor j).coordinateDegree i*powers c D t j) ≤ d) :
    (cleared c D l).coordinateDegree i ≤ d := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons t l ih =>
      change max (0+(factors c (powers c D t)).coordinateDegree i) ((cleared c D l).coordinateDegree i) ≤ d
      rw [zero_add,degree_factors]
      exact max_le (h _ List.mem_cons_self) (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

end OMA.MDO4.CompactTail96Metrics
