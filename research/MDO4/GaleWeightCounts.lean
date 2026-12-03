import MDO4.GaleWeightCheck

/-! Count homogeneous exponent projections with two bit sets, without storing monomial lists. -/
namespace OMA.MDO4.GaleWeightCounts

open GalePackedHomogeneous

variable {ι A : Type*} [AddCommMonoid A]

/-- A monomial of degree `d` in the allowed variables, together with its additive key. -/
private inductive Trace (w : ι → A) : List ι → ℕ → A → Multiset ι → Prop
  | zero (xs) : Trace w xs 0 0 0
  | skip {a xs d k s} : Trace w xs (d+1) k s → Trace w (a::xs) (d+1) k s
  | take {a xs d k s} : Trace w (a::xs) d k s → Trace w (a::xs) (d+1) (w a+k) (a ::ₘ s)

private theorem singleton_trace (w : ι → A) (a : ι) (xs : List ι) (ha : a ∈ xs) :
    Trace w xs 1 (w a) {a} := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · simpa using (Trace.take (a := a) (Trace.zero (w := w) (a::xs)))
    · exact .skip (ih h)

private theorem insert_trace {w : ι → A} {xs : List ι} {d : ℕ} {k : A} {s : Multiset ι}
    (p : Trace w xs d k s) (b : ι) (hb : b ∈ xs) :
    Trace w xs (d+1) (w b+k) (b ::ₘ s) := by
  induction p with
  | zero xs => simpa using singleton_trace w b xs hb
  | skip p ih =>
    rcases List.mem_cons.mp hb with rfl | h
    · exact .take (.skip p)
    · exact .skip (ih h)
  | take p ih =>
    simpa only [add_left_comm, Multiset.cons_swap] using Trace.take (ih hb)

private theorem trace_list (w : ι → A) (xs l : List ι) (h : ∀ a ∈ l, a ∈ xs) :
    Trace w xs l.length (l.map w).sum (l : Multiset ι) := by
  induction l with
  | nil => exact .zero _
  | cons a l ih =>
    exact insert_trace (ih (fun b hb => h b (List.mem_cons_of_mem _ hb))) a (h a List.mem_cons_self)

private structure Bits where
  hit : ℕ
  many : ℕ

private def one : Bits := ⟨1,0⟩
private def empty : Bits := ⟨0,0⟩
private def shift (v : ℕ) (s : Bits) : Bits := ⟨s.hit <<< v, s.many <<< v⟩
private def join (p q : Bits) : Bits := ⟨p.hit ||| q.hit, (p.many ||| q.many) ||| (p.hit &&& q.hit)⟩

private def row (v : ℕ) (smaller : ℕ → Bits) : ℕ → Bits
  | 0 => one
  | d+1 => join (smaller (d+1)) (shift v (row v smaller d))

private def census (w : ι → ℕ) : List ι → ℕ → Bits
  | [], 0 => one
  | [], _+1 => empty
  | a::xs, d => row (w a) (census w xs) d

private theorem census_zero (w : ι → ℕ) (xs : List ι) : census w xs 0 = one := by
  cases xs <;> rfl

private theorem census_succ (w : ι → ℕ) (a : ι) (xs : List ι) (d : ℕ) :
    census w (a::xs) (d+1) = join (census w xs (d+1)) (shift (w a) (census w (a::xs) d)) := rfl

private theorem bit_shift (b n k : ℕ) : (b <<< n).testBit (n+k) = b.testBit k := by simp

private theorem seen {w : ι → ℕ} {xs d k s} (p : Trace w xs d k s) :
    (census w xs d).hit.testBit k = true := by
  induction p with
  | zero xs => simp [census_zero, one]
  | skip p ih => simp only [census_succ, join, Nat.testBit_lor, ih, Bool.true_or]
  | take p ih => simp only [census_succ, join, shift, Nat.testBit_lor, bit_shift, ih, Bool.or_true]

private theorem join_clear {p q : Bits} {k : ℕ} (h : (join p q).many.testBit k = false) :
    p.many.testBit k = false ∧ q.many.testBit k = false ∧
      (p.hit.testBit k = true → q.hit.testBit k = true → False) := by
  simp only [join, Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_false_iff] at h
  exact ⟨h.1.1,h.1.2, fun hp hq => by simp [hp,hq] at h⟩

private theorem unique_trace {w : ι → ℕ} {xs d k s} (p : Trace w xs d k s)
    {l t} (q : Trace w xs d l t) (he : k = l) (hc : (census w xs d).many.testBit k = false) :
    s = t := by
  induction p generalizing l t with
  | zero xs => cases q; rfl
  | @skip a xs d k s p ih =>
    have h := join_clear (census_succ w a xs d ▸ hc)
    cases q with
    | skip q => exact ih q he h.1
    | take q =>
      exfalso
      apply h.2.2 (seen p)
      rw [he]
      simpa only [shift, bit_shift] using seen q
  | @take a xs d k s p ih =>
    have h := join_clear (census_succ w a xs d ▸ hc)
    cases q with
    | skip q =>
      exfalso
      apply h.2.2 (he ▸ seen q)
      simpa only [shift, bit_shift] using seen p
    | take q =>
      exact congrArg (a ::ₘ ·) (ih q (Nat.add_left_cancel he) (by
        simpa only [shift, bit_shift] using h.2.1))

/-- The set bits include every exponent shared by two distinct degree-`d` monomials. -/
def repeated {n : ℕ} (w : Fin n → ℕ) (d : ℕ) : ℕ := (census w (List.finRange n) d).many

private def visitRow (ok : A → Bool) (v : A) (smaller : ℕ → A → Bool) : ℕ → A → Bool
  | 0, base => ok base
  | d+1, base => smaller (d+1) base && visitRow ok v smaller d (base+v)

private def visit (w : ι → A) (ok : A → Bool) : List ι → ℕ → A → Bool
  | [], 0, base => ok base
  | [], _+1, _ => true
  | a::xs, d, base => visitRow ok (w a) (visit w ok xs) d base

private theorem visit_zero (w : ι → A) (ok : A → Bool) (xs : List ι) (base : A) :
    visit w ok xs 0 base = ok base := by cases xs <;> rfl

private theorem visit_succ (w : ι → A) (ok : A → Bool) (a : ι) (xs : List ι) (d : ℕ) (base : A) :
    visit w ok (a::xs) (d+1) base =
      (visit w ok xs (d+1) base && visit w ok (a::xs) d (base+w a)) := rfl

private theorem visit_trace {w : ι → A} {xs d k s} (p : Trace w xs d k s) (ok : A → Bool)
    (base : A) (h : visit w ok xs d base = true) : ok (base+k) = true := by
  induction p generalizing base with
  | zero xs => simpa only [add_zero, visit_zero] using h
  | skip p ih => rw [visit_succ, Bool.and_eq_true] at h; exact ih _ h.1
  | take p ih =>
    rw [visit_succ, Bool.and_eq_true] at h
    simpa only [add_assoc] using ih _ h.2

private def good {m : ℕ} (masks v : Fin m → ℕ) : Bool :=
  (List.finRange m).any fun j => !(masks j).testBit (v j)

/-- Visit every degree-`d` choice, accumulating the projected exponents while descending. -/
def covers {m n : ℕ} (w : Fin m → Fin n → ℕ) (d : ℕ) (masks : Fin m → ℕ) : Bool :=
  visit (fun i j => w j i) (good masks) (List.finRange n) d 0

private theorem sum_key {m n : ℕ} (w : Fin m → Fin n → ℕ) (l : List (Fin n)) (j : Fin m) :
    ((l.map (fun i k => w k i)).sum : Fin m → ℕ) j = wordIndex (w j) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [wordIndex, Pi.add_apply] at ih ⊢; exact ih

/-- Soundness of the degree-by-degree bit calculation and the coverage traversal. -/
theorem isolates_of_counts {m n : ℕ} (w : Fin m → Fin n → ℕ) (d : ℕ) (masks : Fin m → ℕ)
    (hm : ∀ j, masks j = repeated (w j) d) (hc : covers w d masks = true) :
    IsolatingFamily w d := by
  intro p hp
  have ph := trace_list (fun i j => w j i) (List.finRange n) p (fun a _ => List.mem_finRange a)
  have h := visit_trace ph (good masks) 0 (hp ▸ hc)
  rw [zero_add] at h
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp h
  have hbit : (census (w j) (List.finRange n) p.length).many.testBit (wordIndex (w j) p) = false := by
    simpa only [Bool.not_eq_true', hm, repeated, hp, sum_key] using hj
  refine ⟨j,?_⟩
  intro u hu he
  have up := trace_list (w j) (List.finRange n) u (fun a _ => List.mem_finRange a)
  have pp := trace_list (w j) (List.finRange n) p (fun a _ => List.mem_finRange a)
  rw [hu, ← hp] at up
  exact Multiset.coe_eq_coe.mp (unique_trace pp up he.symm hbit).symm

end OMA.MDO4.GaleWeightCounts
