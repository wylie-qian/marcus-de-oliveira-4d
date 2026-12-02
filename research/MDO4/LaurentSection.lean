import MDO4.FiveChamberCoordinates

/-! Exact denominator clearing for products of named factors in rational charts. -/
namespace OMA.MDO4.LaurentSection

open scoped BigOperators
open SectionExpression (Expr)
open SectionPolynomial (Term value value_nonneg)
open FiveChamberCertificate (constant constant_value)
open FiveChamberCoordinates (power power_value)

variable {s n m : ℕ}

structure Chart (s n m : ℕ) where
  factor : Fin m → Expr n
  numerator : Fin s → Fin m → ℕ
  denominator : Fin s → Fin m → ℕ

def scalarProduct (c : Chart s n m) (z : Fin n → ℝ) (e : Fin m → ℕ) : ℝ :=
  ∏ j, (c.factor j).value z^e j

structure Represents (c : Chart s n m) (x : Fin s → ℝ) (z : Fin n → ℝ) : Prop where
  positive : ∀ i, 0 < scalarProduct c z (c.denominator i)
  coordinate : ∀ i, x i * scalarProduct c z (c.denominator i) = scalarProduct c z (c.numerator i)

private def productExpr : List (Expr n) → Expr n
  | [] => constant 1
  | e :: l => .mul e (productExpr l)

private theorem productExpr_value (z : Fin n → ℝ) (l : List (Expr n)) :
    (productExpr l).value z = (l.map (fun e => e.value z)).prod := by
  induction l with
  | nil => simp [productExpr]
  | cons e l ih => simp only [productExpr,Expr.value,List.map_cons,List.prod_cons,ih]

def factors (c : Chart s n m) (e : Fin m → ℕ) : Expr n :=
  productExpr (List.ofFn fun j => power (c.factor j) (e j))

@[simp] theorem factors_value (c : Chart s n m) (e : Fin m → ℕ) (z : Fin n → ℝ) :
    (factors c e).value z = scalarProduct c z e := by
  simp only [factors,productExpr_value,List.map_ofFn,Function.comp_def,power_value,List.prod_ofFn,scalarProduct]

private def exponent (w : Fin s → Fin m → ℕ) (t : Term s) (j : Fin m) : ℕ :=
  ∑ i, w i j * t.powers i

private theorem scalarProduct_add (c : Chart s n m) (z : Fin n → ℝ) (e f : Fin m → ℕ) :
    scalarProduct c z (fun j => e j+f j) = scalarProduct c z e * scalarProduct c z f := by
  simp only [scalarProduct,pow_add,Finset.prod_mul_distrib]

private theorem scalarProduct_exponent (c : Chart s n m) (z : Fin n → ℝ)
    (w : Fin s → Fin m → ℕ) (t : Term s) :
    (∏ i, scalarProduct c z (w i)^t.powers i) = scalarProduct c z (exponent w t) := by
  unfold scalarProduct exponent
  simp_rw [← Finset.prod_pow, ← pow_mul]
  rw [Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum]

def termBound (c : Chart s n m) (D : Fin m → ℕ) (t : Term s) : Prop :=
  ∀ j, exponent c.denominator t j ≤ D j+exponent c.numerator t j

instance (c : Chart s n m) (D : Fin m → ℕ) (t : Term s) : Decidable (termBound c D t) :=
  inferInstanceAs (Decidable (∀ j : Fin m, exponent c.denominator t j ≤ D j+exponent c.numerator t j))

private def termExpr (c : Chart s n m) (D : Fin m → ℕ) (t : Term s) : Expr n :=
  .mul (constant t.coefficient) (factors c (fun j => D j+exponent c.numerator t j-exponent c.denominator t j))

def cleared (c : Chart s n m) (D : Fin m → ℕ) : List (Term s) → Expr n
  | [] => constant 0
  | t :: l => .add (termExpr c D t) (cleared c D l)

private theorem term_identity (c : Chart s n m) (D : Fin m → ℕ)
    (x : Fin s → ℝ) (z : Fin n → ℝ) (h : Represents c x z) (t : Term s) (ht : termBound c D t) :
    (termExpr c D t).value z = scalarProduct c z D * ((t.coefficient : ℝ)*∏ i, x i^t.powers i) := by
  let down := exponent c.denominator t
  let up := exponent c.numerator t
  have hd : 0 < scalarProduct c z down := by
    rw [← scalarProduct_exponent]
    exact Finset.prod_pos (fun i _ => pow_pos (h.positive i) _)
  have hx : (∏ i, x i^t.powers i) * scalarProduct c z down = scalarProduct c z up := by
    rw [← scalarProduct_exponent, ← scalarProduct_exponent, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← mul_pow, h.coordinate i]
  simp only [termExpr,Expr.value,factors_value,constant_value]
  change (t.coefficient : ℝ)*scalarProduct c z (fun j => D j+up j-down j) = _
  apply mul_right_cancel₀ hd.ne'
  calc
    _ = (t.coefficient : ℝ)*scalarProduct c z (fun j => D j+up j) := by
      rw [mul_assoc, ← scalarProduct_add]
      exact congrArg ((t.coefficient : ℝ) * ·) (congrArg (scalarProduct c z)
        (funext fun j => Nat.sub_add_cancel (ht j)))
    _ = _ := by rw [scalarProduct_add, ← hx]; ring

/-- Clearing a list term by term multiplies its value by the specified product. -/
theorem cleared_value (c : Chart s n m) (D : Fin m → ℕ) (l : List (Term s))
    (x : Fin s → ℝ) (z : Fin n → ℝ) (h : Represents c x z) (hl : ∀ t ∈ l, termBound c D t) :
    (cleared c D l).value z = scalarProduct c z D * value x l := by
  induction l with
  | nil => simp [cleared,value]
  | cons t l ih =>
    simp only [cleared,Expr.value,term_identity c D x z h t (hl _ List.mem_cons_self),
      ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)), value, mul_add]

def check (d : ℕ) (c : Chart s n m) (D : Fin m → ℕ) (p : List (Term s)) (q : Expr n) : Bool :=
  p.all (fun t => decide (termBound c D t)) && SectionExpression.check d (cleared c D p) q

/-- A single exact integer identity checks a supplied expression for the cleared polynomial. -/
theorem value_eq_of_check (d : ℕ) (c : Chart s n m) (D : Fin m → ℕ) (p : List (Term s)) (q : Expr n)
    (hc : check d c D p q = true) (x : Fin s → ℝ) (z : Fin n → ℝ) (h : Represents c x z) :
    scalarProduct c z D * value x p = q.value z := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  rw [← cleared_value c D p x z h hc.1]
  exact SectionExpression.value_eq_of_check d _ _ hc.2 z

def scaledCheck (d : ℕ) (k : ℤ) (c : Chart s (n+1) m) (D : Fin m → ℕ) (p : List (Term s)) (q : Expr (n+1)) : Bool :=
  p.all (fun t => decide (termBound c D t)) &&
    SectionExpression.checkSlices d (.mul (constant k) (cleared c D p)) q

/-- A common integer multiplier allows a rational decomposition to be replayed with integer coefficients. -/
theorem scaled_value_eq_of_check (d : ℕ) (k : ℤ) (c : Chart s (n+1) m) (D : Fin m → ℕ)
    (p : List (Term s)) (q : Expr (n+1)) (hc : scaledCheck d k c D p q = true)
    (x : Fin s → ℝ) (z : Fin (n+1) → ℝ) (h : Represents c x z) :
    (k : ℝ) * (scalarProduct c z D * value x p) = q.value z := by
  simp only [scaledCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  have he := SectionExpression.value_eq_of_checkSlices d _ _ hc.2 z
  simpa only [Expr.value,constant_value,cleared_value c D p x z h hc.1] using he

end OMA.MDO4.LaurentSection
