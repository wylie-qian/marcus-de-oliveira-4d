import MDO4.TripleKroneckerValue

/-! Evaluate each sparse monomial with a single power at a power-of-two base. -/
namespace OMA.MDO4.CompactSectionValue

open scoped BigOperators
open SectionPolynomial (Term value)

/-- The exponent of the power of two for one monomial. -/
def address {s : ℕ} (d : ℕ) (t : Term s) : ℕ := ∑ i, (d+1)^i.val * t.powers i

/-- Positional point, with its integer exponent computed first. -/
def point {s : ℕ} (d w : ℕ) (i : Fin s) : ℤ :=
  2^(w*(d+1)^i.val)

theorem point_eq {s : ℕ} (d w : ℕ) (i : Fin s) :
    point d w i = TripleKroneckerValue.point d (2^w) i := by
  simp only [point,TripleKroneckerValue.point,pow_mul]

private def term {s : ℕ} (d w : ℕ) (t : Term s) : ℤ :=
  t.coefficient * 2^(w*address d t)

private theorem term_eq {s : ℕ} (d w : ℕ) (t : Term s) :
    term d w t = t.coefficient * ∏ i, point d w i ^ t.powers i := by
  simp only [term,point,← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum,address,Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun i _ => (Nat.mul_assoc _ _ _).symm

private def collect {s : ℕ} (d w : ℕ) : List (Term s) → ℤ → ℤ
  | [], a => a
  | t::l, a =>
    match a+term d w t with
    | .ofNat n => collect d w l (.ofNat n)
    | .negSucc n => collect d w l (.negSucc n)

private theorem collect_eq {s : ℕ} (d w : ℕ) (l : List (Term s)) (a : ℤ) :
    collect d w l a = a+value (point d w) l := by
  induction l generalizing a with
  | nil => simp [collect,value]
  | cons t l ih =>
    rw [collect,term_eq]
    generalize hu : a+t.coefficient*(∏ i, point d w i ^ t.powers i) = u
    cases u <;> simp only [] <;> rw [ih,← hu] <;> simp only [value,Int.cast_id,add_assoc]

/-- Evaluate the sparse factor with one integer power per original monomial. -/
def evaluate {s : ℕ} (d w : ℕ) (l : List (Term s)) : ℤ := collect d w l 0

theorem evaluate_eq {s : ℕ} (d w : ℕ) (l : List (Term s)) :
    evaluate d w l = value (TripleKroneckerValue.point d (2^w)) l := by
  rw [evaluate,collect_eq,zero_add]
  exact congrArg (fun x => value x l) (funext (point_eq d w))

end OMA.MDO4.CompactSectionValue
