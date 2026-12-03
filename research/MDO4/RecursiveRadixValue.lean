import MDO4.SectionExpression

/-! Evaluate a signed remainder directly at its mixed-radix integer point. -/
namespace OMA.MDO4.RecursiveRadixValue

open scoped BigOperators
open SectionPolynomial (Term)
open SectionExpression (Expr)
open PackedSignCertificate (place)

variable {s : ℕ}

private def atInteger {α : Type*} (x : ℤ) (f : ℤ → α) : α :=
  match x with
  | .ofNat n => f (.ofNat n)
  | .negSucc n => f (.negSucc n)

@[simp] private theorem atInteger_eq {α : Type*} (x : ℤ) (f : ℤ → α) :
    atInteger x f = f x := by cases x <;> rfl

private def point (d : Fin s → ℕ) (w : ℕ) (i : Fin s) : ℤ :=
  (((1 : ℕ) <<< ((w+1)*place d i) : ℕ) : ℤ)

private def termValue (d : Fin s → ℕ) (w : ℕ) (t : Term s) : ℤ :=
  let exponent := (List.finRange s).foldl (fun a i => a + place d i * t.powers i) 0
  t.coefficient * (↑((1 : ℕ) <<< ((w+1)*exponent)) : ℤ)

private theorem fold_add (f : Fin s → ℕ) (l : List (Fin s)) (a : ℕ) :
    l.foldl (fun v i => v+f i) a = a+(l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]

private theorem termValue_eq (d : Fin s → ℕ) (w : ℕ) (t : Term s) :
    termValue d w t = t.coefficient * ∏ i, (point d w i) ^ t.powers i := by
  unfold termValue point
  rw [fold_add, zero_add, ← List.ofFn_id, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, id_eq, Nat.shiftLeft_eq, one_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← pow_mul, Finset.prod_pow_eq_pow_sum, Finset.mul_sum, Nat.mul_assoc]

private def terms (d : Fin s → ℕ) (w : ℕ) : List (Term s) → ℤ → ℤ
  | [], a => a
  | t :: l, a => atInteger (a + termValue d w t) (terms d w l)

private theorem terms_eq (d : Fin s → ℕ) (w : ℕ) (l : List (Term s)) (a : ℤ) :
    terms d w l a = a + SectionPolynomial.value (point d w) l := by
  induction l generalizing a with
  | nil => simp [terms, SectionPolynomial.value]
  | cons t l ih =>
    simp only [terms, atInteger_eq, ih, termValue_eq, SectionPolynomial.value, Int.cast_id, add_assoc]

/-- Direct integer shifts evaluate each monomial at the radix point. -/
def value (d : Fin s → ℕ) (w : ℕ) : Expr s → ℤ
  | .table l => terms d w l 0
  | .add a b => atInteger (value d w a) fun x => atInteger (value d w b) fun y => x+y
  | .mul a b => atInteger (value d w a) fun x => atInteger (value d w b) fun y => x*y
  | .neg a => -(value d w a)

private theorem value_eq (d : Fin s → ℕ) (w : ℕ) (e : Expr s) :
    value d w e = e.value (point d w) := by
  induction e <;> simp [value, Expr.value, terms_eq, *]

def check (d : Fin s → ℕ) (w : ℕ) (e : Expr s) : Bool :=
  SectionExpression.checkBounds d w e && PackedSignCertificate.checkBox d w (fun _ => value d w e)

theorem check_eq (d : Fin s → ℕ) (w : ℕ) (e : Expr s) :
    check d w e = SectionExpression.checkNonnegativeAt d w e := by
  simp only [check, SectionExpression.checkBounds, SectionExpression.checkNonnegativeAt,
    PackedSignCertificate.checkBox, value_eq, Bool.and_assoc]
  rfl

end OMA.MDO4.RecursiveRadixValue
