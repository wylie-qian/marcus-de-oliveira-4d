import MDO4.LaurentSection

/-! Cached integer evaluation of a factored Laurent numerator. -/

namespace OMA.MDO4.LaurentFastValue

open scoped BigOperators
open LaurentSection (Chart cleared factors)
open SectionPolynomial (Term)
open SectionExpression (Expr)
open FiveChamberCertificate (constant constant_value)

variable {s n m : ℕ}

private def forceInteger {α : Type*} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | .ofNat a => k (.ofNat a)
  | .negSucc a => k (.negSucc a)

@[simp] private theorem forceInteger_eq {α : Type*} (x : ℤ) (k : ℤ → α) :
    forceInteger x k = k x := by cases x <;> rfl

private def forceList {α β : Type*} (f : List α) (k : List α → β) : β :=
  match f with
  | [] => k []
  | a :: l => k (a :: l)

@[simp] private theorem forceList_eq {α β : Type*} (f : List α) (k : List α → β) :
    forceList f k = k f := by cases f <;> rfl

private def powers (x : ℤ) : ℕ → ℤ → List ℤ → List ℤ
  | 0, _, acc => acc.reverse
  | n+1, t, acc => forceInteger t (fun u => powers x n (u*x) (u::acc))

private theorem powers_eq (x : ℤ) (n : ℕ) (t : ℤ) (acc : List ℤ) :
    powers x n t acc = acc.reverse ++ List.ofFn (fun i : Fin n => t*x^i.val) := by
  induction n generalizing t acc with
  | zero => simp [powers]
  | succ n ih =>
    rw [powers,forceInteger_eq,ih,List.ofFn_succ,List.reverse_cons]
    simp only [Fin.val_zero,pow_zero,mul_one,List.append_assoc,List.singleton_append,Fin.val_succ]
    congr 2
    apply congrArg List.ofFn
    funext i
    simp only [pow_succ]
    ring

private def rows : List (ℤ × ℕ) → List (List ℤ) → List (List ℤ)
  | [], acc => acc.reverse
  | (x,d)::l, acc => forceList (powers x (d+1) 1 []) (fun r => rows l (r::acc))

private theorem rows_eq (l : List (ℤ × ℕ)) (acc : List (List ℤ)) :
    rows l acc = acc.reverse ++ l.map (fun r => List.ofFn (fun i : Fin (r.2+1) => r.1^i.val)) := by
  induction l generalizing acc with
  | nil => simp [rows]
  | cons r l ih =>
    obtain ⟨x,d⟩ := r
    rw [rows,forceList_eq,ih,List.reverse_cons,powers_eq]
    simp only [List.reverse_nil,List.nil_append,one_mul,List.append_assoc,List.singleton_append,List.map_cons]

private def exponent (c : Chart s n m) (D : Fin m → ℕ) (t : Term s) (j : Fin m) : ℕ :=
  D j+(∑ i, c.numerator i j*t.powers i)-(∑ i, c.denominator i j*t.powers i)

private def cap (c : Chart s n m) (D : Fin m → ℕ) (l : List (Term s)) (j : Fin m) : ℕ :=
  l.foldl (fun b t => max b (exponent c D t j)) 0

private def cache (x : Fin m → ℤ) (d : Fin m → ℕ) : List (List ℤ) :=
  rows (List.ofFn fun j => (x j,d j)) []

private theorem cache_eq (x : Fin m → ℤ) (d : Fin m → ℕ) :
    cache x d = List.ofFn (fun j : Fin m => List.ofFn (fun i : Fin (d j+1) => (x j)^i.val)) := by
  rw [cache,rows_eq]
  simp only [List.reverse_nil,List.nil_append,List.map_ofFn]
  rfl

private def lookup (table : List (List ℤ)) (x : Fin m → ℤ) (j : Fin m) (i : ℕ) : ℤ :=
  if i = 0 then 1 else ((table.getD j.val []).getD i ((x j)^i))

private theorem lookup_cache (x : Fin m → ℤ) (d : Fin m → ℕ) (j : Fin m) (i : ℕ) :
    lookup (cache x d) x j i = (x j)^i := by
  by_cases hi : i = 0
  · simp [lookup,hi]
  · simp only [lookup,if_neg hi,cache_eq,List.getD_eq_getElem?_getD,List.getElem?_ofFn,
      dif_pos j.isLt,Option.getD_some]
    split <;> rfl

private def termValue (c : Chart s n m) (D : Fin m → ℕ) (t : Term s)
    (x : Fin m → ℤ) (table : List (List ℤ)) : ℤ :=
  (List.finRange m).foldl (fun a j => a*lookup table x j (exponent c D t j)) t.coefficient

private theorem fold_mul (f : Fin m → ℤ) (l : List (Fin m)) (a : ℤ) :
    l.foldl (fun v j => v*f j) a = a*(l.map f).prod := by
  induction l generalizing a with
  | nil => simp
  | cons j l ih => simp [ih,mul_assoc]

private theorem termValue_eq (c : Chart s n m) (D : Fin m → ℕ) (t : Term s)
    (x : Fin m → ℤ) (d : Fin m → ℕ) :
    termValue c D t x (cache x d) = t.coefficient*(∏ j, (x j)^exponent c D t j) := by
  rw [termValue,fold_mul,← List.ofFn_id,List.map_ofFn,List.prod_ofFn]
  simp only [Function.comp_apply,id_eq,lookup_cache]

private def accumulate (c : Chart s n m) (D : Fin m → ℕ) (x : Fin m → ℤ) (table : List (List ℤ)) :
    List (Term s) → ℤ → ℤ
  | [], a => a
  | t :: l, a => forceInteger (a+termValue c D t x table) (accumulate c D x table l)

/-- The integer numerator can be evaluated with caller-supplied cache capacities.
Powers outside a capacity use the same exact integer operations on demand. -/
def evaluateWithCaps (c : Chart s n m) (D : Fin m → ℕ) (l : List (Term s))
    (d : Fin m → ℕ) (z : Fin n → ℤ) : ℤ :=
  let x := fun j => (c.factor j).value z
  forceList (cache x d) (fun table => accumulate c D x table l 0)

theorem factors_value_at {R : Type*} [CommRing R] (c : Chart s n m) (e : Fin m → ℕ) (z : Fin n → R) :
    (factors c e).value z = ∏ j, (c.factor j).value z^e j := by
  have h : (∏ j, (c.factor j).value z^e j) =
      ((List.ofFn fun j : Fin m => FiveChamberCoordinates.power (c.factor j) (e j)).map
        (fun a => a.value z)).prod := by
    simp only [List.map_ofFn,Function.comp_def,FiveChamberCoordinates.power_value,List.prod_ofFn]
  rw [h]
  clear h
  unfold factors
  generalize (List.ofFn fun j : Fin m => FiveChamberCoordinates.power (c.factor j) (e j)) = l
  induction l with
  | nil => change (constant 1 : Expr n).value z = _; simp
  | cons a l ih =>
    change a.value z * _ = _
    rw [ih]
    rfl

private theorem accumulate_eq (c : Chart s n m) (D : Fin m → ℕ) (l : List (Term s))
    (d : Fin m → ℕ) (z : Fin n → ℤ) (a : ℤ) :
    let x := fun j => (c.factor j).value z
    accumulate c D x (cache x d) l a = a+(cleared c D l).value z := by
  dsimp only
  induction l generalizing a with
  | nil => simp [accumulate, cleared]
  | cons t l ih =>
    rw [accumulate,forceInteger_eq,ih,termValue_eq]
    change a+t.coefficient*(∏ j, (c.factor j).value z^exponent c D t j)+(cleared c D l).value z =
      a+((constant t.coefficient : Expr n).value z*(factors c (exponent c D t)).value z+(cleared c D l).value z)
    rw [constant_value,factors_value_at]
    simp [add_assoc]

/-- The cached integer evaluator has exactly the same value as the Laurent expression. -/
theorem evaluateWithCaps_eq (c : Chart s n m) (D : Fin m → ℕ) (l : List (Term s))
    (d : Fin m → ℕ) (z : Fin n → ℤ) : evaluateWithCaps c D l d z = (cleared c D l).value z := by
  simp only [evaluateWithCaps,forceList_eq,accumulate_eq,zero_add]

/-- Cache all powers used by the original integer table and evaluate its cleared numerator. -/
def evaluate (c : Chart s n m) (D : Fin m → ℕ) (l : List (Term s)) (z : Fin n → ℤ) : ℤ :=
  evaluateWithCaps c D l (cap c D l) z

theorem evaluate_eq (c : Chart s n m) (D : Fin m → ℕ) (l : List (Term s)) (z : Fin n → ℤ) :
    evaluate c D l z = (cleared c D l).value z := evaluateWithCaps_eq c D l _ z

end OMA.MDO4.LaurentFastValue
