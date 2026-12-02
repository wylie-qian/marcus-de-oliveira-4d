import MDO4.LaurentSection

/-! Factoring consecutive Laurent monomials before checking their coefficient signs. -/
namespace OMA.MDO4.LaurentHorner

open SectionExpression (Expr)
open SectionPolynomial (Term value)
open LaurentSection (Chart factors cleared scalarProduct)
open FiveChamberCertificate (constant)
open FiveChamberCoordinates (power)

variable {s n m : ℕ}

inductive Tree (m : ℕ)
  | leaf (c : ℤ)
  | add (left right : Tree m)
  | factor (j : Fin m) (degree : ℕ) (child : Tree m)

def Tree.expression (c : Chart s n m) : Tree m → Expr n
  | .leaf a => constant a
  | .add l r => .add (l.expression c) (r.expression c)
  | .factor j k t => .mul (power (c.factor j) k) (t.expression c)

def Tree.integerValue (v : Fin m → ℤ) : Tree m → ℤ
  | .leaf a => a
  | .add l r => l.integerValue v + r.integerValue v
  | .factor j k t => v j^k*t.integerValue v

theorem Tree.integerValue_eq (c : Chart s n m) (z : Fin n → ℤ) (t : Tree m) :
    t.integerValue (fun j => (c.factor j).value z) = (t.expression c).value z := by
  induction t with
  | leaf a => simp [Tree.integerValue,Tree.expression]
  | add l r hl hr => simp only [Tree.integerValue,Tree.expression,Expr.value,hl,hr]
  | factor j k t ih =>
    simp only [Tree.integerValue,Tree.expression,Expr.value,FiveChamberCoordinates.power_value,ih]

private def grow (e : Fin m → ℕ) (j : Fin m) (k : ℕ) : Fin m → ℕ :=
  fun i => if i = j then e i+k else e i

private def Tree.flatten : Tree m → (Fin m → ℕ) → List (Term m)
  | .leaf a, e => [⟨a,e⟩]
  | .add l r, e => l.flatten e ++ r.flatten e
  | .factor j k t, e => t.flatten (grow e j k)

private theorem value_append (v : Fin m → ℝ) (l r : List (Term m)) :
    value v (l++r) = value v l+value v r := by
  induction l with
  | nil => simp [value]
  | cons a l ih => simp only [List.cons_append,value,ih,add_assoc]

private theorem prod_grow (v : Fin m → ℝ) (e : Fin m → ℕ) (j : Fin m) (k : ℕ) :
    (∏ i, v i^grow e j k i) = (∏ i, v i^e i)*v j^k := by
  have hz (i : Fin m) : v i^grow e j k i = v i^e i*(if i=j then v j^k else 1) := by
    by_cases hi : i=j <;> simp [grow,hi,pow_add]
  simp only [hz,Finset.prod_mul_distrib]
  simp

private theorem flatten_value (c : Chart s n m) (z : Fin n → ℝ) (t : Tree m) (e : Fin m → ℕ) :
    value (fun j => (c.factor j).value z) (t.flatten e) = scalarProduct c z e*(t.expression c).value z := by
  induction t generalizing e with
  | leaf a => simp [Tree.flatten,Tree.expression,value,scalarProduct,mul_comm]
  | add l r hl hr => simp only [Tree.flatten,value_append,hl,hr,Tree.expression,Expr.value,mul_add]
  | factor j k t ih =>
    simp only [Tree.flatten,ih,Tree.expression,Expr.value,FiveChamberCoordinates.power_value,
      scalarProduct,prod_grow,mul_assoc]

private def mono (c : Chart s n m) (d : Fin m → ℕ) (a : Term s) : Term m :=
  ⟨a.coefficient,fun j => d j+(∑ i, c.numerator i j*a.powers i)-(∑ i, c.denominator i j*a.powers i)⟩

private theorem value_monomials (c : Chart s n m) (d : Fin m → ℕ) (q : List (Term s)) (z : Fin n → ℝ) :
    value (fun j => (c.factor j).value z) (q.map (mono c d)) = (cleared c d q).value z := by
  induction q with
  | nil => simp [value,cleared]
  | cons a l ih =>
    let e := (mono c d a).powers
    change (a.coefficient : ℝ)*(∏ j, (c.factor j).value z^e j)+_ =
      (constant a.coefficient : Expr n).value z*(factors c e).value z+_
    rw [FiveChamberCertificate.constant_value,LaurentSection.factors_value,ih]
    rfl

private def same : List (Term m) → List (Term m) → Bool
  | [], [] => true
  | a::l, b::r => decide (a.coefficient=b.coefficient) &&
      (decide (∀ j, a.powers j=b.powers j) && same l r)
  | _, _ => false

private theorem equal_of_same (l r : List (Term m)) (h : same l r = true) : l=r := by
  induction l generalizing r with
  | nil => cases r <;> simp_all [same]
  | cons a l ih =>
    cases r with
    | nil => simp [same] at h
    | cons b r =>
      simp only [same,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨hc,he,hr⟩ := h
      have ht : a=b := by
        cases a
        cases b
        congr 1
        exact funext he
      rw [ht,ih r hr]

def checkTree (c : Chart s n m) (d : Fin m → ℕ) (q : List (Term s)) (t : Tree m) : Bool :=
  same (t.flatten (fun _ => 0)) (q.map (mono c d))

/-- Checking the original list of exponents proves the complete Horner factorization. -/
theorem equality (c : Chart s n m) (d : Fin m → ℕ) (q : List (Term s)) (t : Tree m)
    (h : checkTree c d q t = true) (z : Fin n → ℝ) : (t.expression c).value z = (cleared c d q).value z := by
  have he := congrArg (value (fun j => (c.factor j).value z)) (equal_of_same _ _ h)
  simpa only [flatten_value,value_monomials,scalarProduct,pow_zero,Finset.prod_const_one,one_mul] using he

private def wrap (ds : List ℕ) (t : Tree m) : Tree m :=
  ((List.finRange m).zip ds).foldl (fun v p => if p.2=0 then v else .factor p.1 p.2 v) t

private abbrev Node (m : ℕ) := List ℕ × Tree m

private def join (l r : Node m) : Node m :=
  let common := List.zipWith min l.1 r.1
  (common,.add (wrap (List.zipWith (·-·) l.1 common) l.2)
    (wrap (List.zipWith (·-·) r.1 common) r.2))

private def assemble (c : Chart s n m) (d : Fin m → ℕ) :
    ℕ → ℕ → List (Term s) → List (Node m) → Tree m
  | 0, _, _, [node] => wrap node.1 node.2
  | fuel+1, code, terms, stack =>
    if code%2=0 then
      match terms with
      | [] => .leaf 0
      | t::ts => assemble c d fuel (code/2) ts
          ((List.ofFn (mono c d t).powers,.leaf t.coefficient)::stack)
    else
      match stack with
      | r::l::rest => assemble c d fuel (code/2) terms (join l r::rest)
      | _ => .leaf 0
  | _, _, _, _ => .leaf 0

/-- A bit per node gives a binary parenthesization of the original terms, in order.
At each merge, take the coordinatewise minimum of the two Laurent exponent vectors. -/
def build (c : Chart s n m) (d : Fin m → ℕ) (q : List (Term s)) (shape : ℕ) : Tree m :=
  assemble c d (2*q.length-1) shape q []

def checkSign (c : Chart s n m) (d : Fin m → ℕ) (q : List (Term s)) (t : Tree m)
    (box : Fin n → ℕ) (width : ℕ) : Bool :=
  q.all (fun a => decide (LaurentSection.termBound c d a)) && (checkTree c d q t &&
    SectionExpression.checkNonnegativeAtWith box width (t.expression c)
      (fun z => t.integerValue fun j => (c.factor j).value z))

/-- All four comparisons use the original chart, its denominator and its ordered terms. -/
theorem nonneg (c : Chart s n m) (d : Fin m → ℕ) (q : List (Term s)) (t : Tree m)
    (box : Fin n → ℕ) (width : ℕ) (h : checkSign c d q t box width = true)
    {v : Fin s → ℝ} {z : Fin n → ℝ} (hz : ∀ i, 0 ≤ z i)
    (hf : ∀ j, 0 < (c.factor j).value z) (hr : LaurentSection.Represents c v z) : 0 ≤ value v q := by
  simp only [checkSign,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have hp := SectionExpression.nonneg_of_checkNonnegativeAtWith box width _ _
    (fun w => t.integerValue_eq c w) h.2.2 z hz
  rw [equality c d q t h.2.1, LaurentSection.cleared_value c d q v z hr h.1] at hp
  exact nonneg_of_mul_nonneg_right hp (Finset.prod_pos fun j _ => pow_pos (hf j) (d j))

end OMA.MDO4.LaurentHorner
