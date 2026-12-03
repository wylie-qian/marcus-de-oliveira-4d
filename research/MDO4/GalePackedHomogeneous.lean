import MDO4.KroneckerCertificate

/-! A packed integer verifies an identity between homogeneous arithmetic expressions. -/
namespace OMA.MDO4.GalePackedHomogeneous

open scoped BigOperators Polynomial

variable {n d : ℕ} {R : Type*} [CommRing R]

/-- The degree is part of the expression type. -/
inductive Expr (n : ℕ) : ℕ → Type
  | zero (d : ℕ) : Expr n d
  | constant : ℤ → Expr n 0
  | var : Fin n → Expr n 1
  | add {k : ℕ} : Expr n k → Expr n k → Expr n k
  | scale {k : ℕ} : ℤ → Expr n k → Expr n k
  | mul {k l : ℕ} : Expr n k → Expr n l → Expr n (k+l)

namespace Expr

instance : Add (Expr n d) := ⟨.add⟩
instance : Zero (Expr n d) := ⟨.zero d⟩
instance : Sub (Expr n d) := ⟨fun a b => .add a (.scale (-1) b)⟩

/-- An explicit scalar multiplication keeps the homogeneous degree. -/
instance : SMul ℤ (Expr n d) := ⟨.scale⟩

def eval (x : Fin n → R) : {k : ℕ} → Expr n k → R
  | _, .zero _ => 0
  | _, .constant c => c
  | _, .var i => x i
  | _, .add a b => a.eval x+b.eval x
  | _, .scale c a => (c : R)*a.eval x
  | _, .mul a b => a.eval x*b.eval x

@[simp] theorem eval_zero (x : Fin n → R) : (0 : Expr n d).eval x = 0 := rfl
@[simp] theorem eval_constant (x : Fin n → R) (c : ℤ) :
    (Expr.constant (n := n) c).eval x = (c : R) := rfl
@[simp] theorem eval_var (x : Fin n → R) (i : Fin n) : (Expr.var i).eval x = x i := rfl
@[simp] theorem eval_add (x : Fin n → R) (a b : Expr n d) :
    (a+b).eval x = a.eval x+b.eval x := rfl
@[simp] theorem eval_sub (x : Fin n → R) (a b : Expr n d) :
    (a-b).eval x = a.eval x-b.eval x := by
  change a.eval x + ((-1:ℤ) : R)*b.eval x = _
  simp [sub_eq_add_neg]
@[simp] theorem eval_scale (x : Fin n → R) (c : ℤ) (a : Expr n d) :
    (c • a).eval x = (c : R)*a.eval x := rfl
@[simp] theorem eval_mul (x : Fin n → R) (a : Expr n d) (b : Expr n e) :
    (a.mul b).eval x = a.eval x*b.eval x := rfl

@[simp] theorem eval_listSum (x : Fin n → R) (p : List (Expr n d)) :
    p.sum.eval x = (p.map (eval x)).sum := by
  induction p with
  | nil => exact eval_zero x
  | cons a p ih => simp only [List.sum_cons, List.map_cons, eval_add, ih]

def mass : {k : ℕ} → Expr n k → ℕ
  | _, .zero _ => 0
  | _, .constant c => c.natAbs
  | _, .var _ => 1
  | _, .add a b => a.mass+b.mass
  | _, .scale c a => c.natAbs*a.mass
  | _, .mul a b => a.mass*b.mass

end Expr

private structure Term (n : ℕ) where
  coefficient : ℤ
  word : List (Fin n)

private def Term.scale (c : ℤ) (t : Term n) : Term n := ⟨c*t.coefficient,t.word⟩
private def Term.mul (a b : Term n) : Term n :=
  ⟨a.coefficient*b.coefficient,a.word++b.word⟩

private def terms : {k : ℕ} → Expr n k → List (Term n)
  | _, .zero _ => []
  | _, .constant c => [⟨c,[]⟩]
  | _, .var i => [⟨1,[i]⟩]
  | _, .add a b => terms a ++ terms b
  | _, .scale c a => (terms a).map (Term.scale c)
  | _, .mul a b => (terms a).flatMap fun t => (terms b).map (Term.mul t)

private theorem word_length (e : Expr n d) (t : Term n) (ht : t ∈ terms e) :
    t.word.length = d := by
  induction e generalizing t with
  | zero => simp [terms] at ht
  | constant =>
    have h := List.mem_singleton.mp ht
    rw [h]
    rfl
  | var =>
    have h := List.mem_singleton.mp ht
    rw [h]
    rfl
  | add a b ha hb =>
    rcases List.mem_append.mp ht with h | h
    · exact ha _ h
    · exact hb _ h
  | scale c a ha =>
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact ha s hs
  | mul a b ha hb =>
    obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    simp only [Term.mul, List.length_append, ha _ hp, hb _ hq]

private def sumTerms {A : Type*} [AddMonoid A] (f : Term n → A) (l : List (Term n)) : A :=
  (l.map f).sum

private theorem sumTerms_map_mul {A : Type*} [Semiring A] (f : Term n → A)
    (hf : ∀ a b, f (a.mul b) = f a*f b) (a : Term n) (l : List (Term n)) :
    sumTerms f (l.map (a.mul ·)) = f a*sumTerms f l := by
  induction l with
  | nil => simp [sumTerms]
  | cons b l ih =>
    change f (a.mul b)+sumTerms f (l.map (a.mul ·)) = f a*(f b+sumTerms f l)
    rw [hf, ih, mul_add]

private theorem sumTerms_append {A : Type*} [AddMonoid A] (f : Term n → A)
    (p q : List (Term n)) :
    sumTerms f (p++q) = sumTerms f p + sumTerms f q := by
  simp [sumTerms]

private theorem sumTerms_mul {A : Type*} [Semiring A] (f : Term n → A)
    (hf : ∀ a b, f (a.mul b) = f a*f b) (p q : List (Term n)) :
    sumTerms f (p.flatMap fun a => q.map (a.mul ·)) = sumTerms f p*sumTerms f q := by
  induction p with
  | nil => simp [sumTerms]
  | cons a p ih =>
    rw [List.flatMap_cons, sumTerms_append, sumTerms_map_mul f hf, ih]
    simp [sumTerms, add_mul]

private theorem sumTerms_scale {A : Type*} [Semiring A] (f : Term n → A) (c : ℤ) (y : A)
    (hf : ∀ a, f (a.scale c) = y*f a) (p : List (Term n)) :
    sumTerms f (p.map (Term.scale c)) = y*sumTerms f p := by
  induction p with
  | nil => simp [sumTerms]
  | cons a p ih =>
    change f (a.scale c)+sumTerms f (p.map (Term.scale c)) = y*(f a+sumTerms f p)
    rw [hf, ih, mul_add]

private def termValue (x : Fin n → R) (t : Term n) : R :=
  (t.coefficient : R)*(t.word.map x).prod

private theorem eval_terms (e : Expr n d) (x : Fin n → R) :
    sumTerms (termValue x) (terms e) = e.eval x := by
  induction e with
  | zero => rfl
  | constant | var => simp [terms, sumTerms, termValue, Expr.eval]
  | add a b ha hb => rw [terms, sumTerms_append, ha, hb, Expr.eval]
  | scale c a ha =>
    rw [terms, sumTerms_scale (termValue x) c (c : R), ha, Expr.eval]
    intro t
    simp only [termValue, Term.scale, Int.cast_mul, mul_assoc]
  | mul a b ha hb =>
    rw [terms, sumTerms_mul, ha, hb, Expr.eval]
    intro r s
    simp only [termValue, Term.mul, Int.cast_mul, List.map_append, List.prod_append]
    ring

private def termMass (t : Term n) : ℕ := t.coefficient.natAbs

private theorem mass_terms (e : Expr n d) : sumTerms termMass (terms e) = e.mass := by
  induction e with
  | zero => rfl
  | constant | var => simp [terms, sumTerms, termMass, Expr.mass]
  | add a b ha hb => rw [terms, sumTerms_append, ha, hb, Expr.mass]
  | scale c a ha =>
    rw [terms, sumTerms_scale termMass c c.natAbs, ha, Expr.mass]
    intro t
    exact Int.natAbs_mul _ _
  | mul a b ha hb =>
    rw [terms, sumTerms_mul, ha, hb, Expr.mass]
    intro a b
    exact Int.natAbs_mul _ _

/-- A monomial uses the sum of the weights of its variables. -/
def wordIndex (w : Fin n → ℕ) (l : List (Fin n)) : ℕ := (l.map w).sum

/-- Equal encoded exponents identify the variables of two monomials up to order. -/
def Separates (w : Fin n → ℕ) (d : ℕ) : Prop :=
  ∀ p q : List (Fin n), p.length=d → q.length=d → wordIndex w p=wordIndex w q → p.Perm q

private noncomputable def poly (w : Fin n → ℕ) (e : Expr n d) : ℤ[X] :=
  sumTerms (fun t => Polynomial.monomial (wordIndex w t.word) t.coefficient) (terms e)

private theorem product_packed (w : Fin n → ℕ) (b : ℤ) (l : List (Fin n)) :
    (l.map (fun i => b^w i)).prod = b^wordIndex w l := by
  induction l with
  | nil => simp [wordIndex]
  | cons i l ih =>
    simp only [wordIndex, List.map_cons, List.sum_cons, List.prod_cons, pow_add] at ih ⊢
    rw [ih]

private theorem eval_poly (w : Fin n → ℕ) (b : ℤ) (e : Expr n d) :
    (poly w e).eval b = e.eval (fun i => b^w i) := by
  rw [← eval_terms]
  simp only [poly, sumTerms, Polynomial.eval_listSum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  change (Polynomial.monomial (wordIndex w t.word) t.coefficient).eval b =
    t.coefficient*(t.word.map (fun i => b^w i)).prod
  rw [Polynomial.eval_monomial, product_packed]

private theorem coeff_poly (w : Fin n → ℕ) (e : Expr n d) (k : ℕ) :
    (poly w e).coeff k =
      sumTerms (fun t => if wordIndex w t.word=k then t.coefficient else 0) (terms e) := by
  rw [← Polynomial.lcoeff_apply k (poly w e)]
  simp only [poly, sumTerms, map_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  change Polynomial.lcoeff ℤ k (Polynomial.monomial (wordIndex w t.word) t.coefficient) = _
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]

private theorem mass_bound (w : Fin n → ℕ) (e : Expr n d) (k : ℕ) :
    |(poly w e).coeff k| ≤ (e.mass : ℤ) := by
  rw [coeff_poly, ← mass_terms e]
  generalize terms e = l
  induction l with
  | nil => simp [sumTerms]
  | cons a p ih =>
    change |(if wordIndex w a.word = k then a.coefficient else 0) +
        sumTerms (fun t => if wordIndex w t.word=k then t.coefficient else 0) p| ≤
      ((termMass a+sumTerms termMass p : ℕ) : ℤ)
    rw [Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    by_cases h : wordIndex w a.word=k
    · rw [if_pos h, termMass, Int.abs_eq_natAbs]
    · simp [h, termMass]

private noncomputable def decoded (w : Fin n → ℕ) (x : Fin n → R) (d k : ℕ) : R :=
  open Classical in
  if h : ∃ p : List (Fin n), p.length=d ∧ wordIndex w p=k then (h.choose.map x).prod else 0

private theorem decoded_index (hs : Separates w d) (x : Fin n → R) (l : List (Fin n))
    (hl : l.length=d) : decoded w x d (wordIndex w l) = (l.map x).prod := by
  classical
  have h : ∃ p : List (Fin n), p.length=d ∧ wordIndex w p=wordIndex w l := ⟨l,hl,rfl⟩
  rw [decoded, dif_pos h]
  exact ((hs h.choose l h.choose_spec.1 hl h.choose_spec.2).map x).prod_eq

private noncomputable def decodeHom (w : Fin n → ℕ) (x : Fin n → R) (d : ℕ)
    (s : Finset ℕ) : ℤ[X] →+ R where
  toFun p := ∑ k ∈ s, (p.coeff k : R)*decoded w x d k
  map_zero' := by simp
  map_add' a b := by simp [Polynomial.coeff_add, Int.cast_add, add_mul, Finset.sum_add_distrib]

private theorem decode_poly (hs : Separates w d) (x : Fin n → R) (e : Expr n d)
    (s : Finset ℕ) (hc : ∀ t ∈ terms e, wordIndex w t.word ∈ s) :
    decodeHom w x d s (poly w e) = e.eval x := by
  rw [← eval_terms]
  simp only [poly, sumTerms, map_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  change (∑ k ∈ s, (((Polynomial.monomial (wordIndex w t.word)) t.coefficient).coeff k : R)*
    decoded w x d k) = termValue x t
  simp [Polynomial.coeff_monomial, apply_ite Int.cast, ite_mul, hc t ht,
    termValue, decoded_index hs x t.word (word_length e t ht)]

/-- Check a coefficient mass bound and the equality at one encoded integer point. -/
def check (w : Fin n → ℕ) (b : ℤ) (p q : Expr n d) : Bool :=
  decide (0 < b) && decide ((p.mass : ℤ)+(q.mass : ℤ) < b) &&
    decide (p.eval (fun i => b^w i) = q.eval (fun i => b^w i))

private theorem poly_eq_of_check (w : Fin n → ℕ) (b : ℤ) (p q : Expr n d)
    (h : check w b p q = true) : poly w p = poly w q := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hb, hm⟩, hv⟩ := h
  apply sub_eq_zero.mp
  exact KroneckerCertificate.polynomial_eq_zero_of_eval_zero _ hb
      (fun k => by
        rw [Polynomial.coeff_sub]
        exact ((abs_sub _ _).trans (add_le_add (mass_bound w p k) (mass_bound w q k))).trans_lt hm)
      (by simpa only [Polynomial.eval_sub, eval_poly] using sub_eq_zero.mpr hv)

/-- A checked comparison proves the identity over every commutative ring. -/
theorem eval_eq_of_check (hs : Separates w d) (b : ℤ) (p q : Expr n d)
    (h : check w b p q = true) (x : Fin n → R) : p.eval x = q.eval x := by
  let s := ((terms p ++ terms q).map fun t => wordIndex w t.word).toFinset
  have hs₀ (t : Term n) (ht : t ∈ terms p) : wordIndex w t.word ∈ s :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,List.mem_append_left _ ht,rfl⟩)
  have hs₁ (t : Term n) (ht : t ∈ terms q) : wordIndex w t.word ∈ s :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,List.mem_append_right _ ht,rfl⟩)
  rw [← decode_poly hs x p s hs₀, ← decode_poly hs x q s hs₁, poly_eq_of_check w b p q h]

/-- Each monomial is alone at its encoded exponent for at least one weight vector. -/
def IsolatingFamily {m : ℕ} (w : Fin m → Fin n → ℕ) (d : ℕ) : Prop :=
  ∀ l : List (Fin n), l.length = d → ∃ j : Fin m, ∀ u : List (Fin n), u.length = d →
    wordIndex (w j) u = wordIndex (w j) l → u.Perm l

private def bucket (l : Multiset (Fin n)) (ts : List (Term n)) : ℤ :=
  sumTerms (fun t => if (t.word : Multiset (Fin n)) = l then t.coefficient else 0) ts

private theorem eval_buckets (x : Fin n → R) (s : Finset (Multiset (Fin n))) (ts : List (Term n))
    (hs : ∀ t ∈ ts, (t.word : Multiset (Fin n)) ∈ s) :
    sumTerms (termValue x) ts = ∑ l ∈ s, (bucket l ts : R)*(l.map x).prod := by
  classical
  induction ts with
  | nil => simp [bucket, sumTerms]
  | cons t ts ih =>
    have ht := hs t List.mem_cons_self
    have hrest := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    simp only [bucket, sumTerms, List.map_cons, List.sum_cons, Int.cast_add, add_mul,
      Finset.sum_add_distrib] at hrest ⊢
    rw [← hrest]
    simp [apply_ite Int.cast, ite_mul, ht, termValue]

private theorem coeff_isolated (w : Fin n → ℕ) (l : List (Fin n)) (e : Expr n d)
    (hi : ∀ u : List (Fin n), u.length=d → wordIndex w u = wordIndex w l → u.Perm l) :
    (poly w e).coeff (wordIndex w l) = bucket l (terms e) := by
  rw [coeff_poly]
  unfold bucket sumTerms
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have iff : wordIndex w t.word = wordIndex w l ↔
      (t.word : Multiset (Fin n)) = (l : Multiset (Fin n)) := by
    rw [Multiset.coe_eq_coe]
    exact ⟨hi t.word (word_length e t ht), fun hp => (hp.map w).sum_eq⟩
  simp only [iff]

/-- Several shorter integer computations suffice when each coefficient is isolated
in at least one of their exponent projections. -/
theorem eval_eq_of_isolating_checks {m : ℕ} {w : Fin m → Fin n → ℕ}
    (hs : IsolatingFamily w d) (b : ℤ) (p q : Expr n d)
    (h : ∀ j, check (w j) b p q = true) (x : Fin n → R) : p.eval x = q.eval x := by
  classical
  let s := ((terms p ++ terms q).map fun t => (t.word : Multiset (Fin n))).toFinset
  have hp (t : Term n) (ht : t ∈ terms p) : (t.word : Multiset (Fin n)) ∈ s :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,List.mem_append_left _ ht,rfl⟩)
  have hq (t : Term n) (ht : t ∈ terms q) : (t.word : Multiset (Fin n)) ∈ s :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,List.mem_append_right _ ht,rfl⟩)
  rw [← eval_terms, ← eval_terms, eval_buckets x s _ hp, eval_buckets x s _ hq]
  apply Finset.sum_congr rfl
  intro l hl
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
  have hd : t.word.length=d := (List.mem_append.mp ht).elim (word_length p t) (word_length q t)
  obtain ⟨j,hj⟩ := hs t.word hd
  rw [← coeff_isolated (w j) t.word p hj, ← coeff_isolated (w j) t.word q hj,
    poly_eq_of_check _ b _ _ (h j)]

/-- Equal projected exponents give singleton buckets on every nonempty monomial subset. -/
def SeparatesSubsets {m : ℕ} (w : Fin m → Fin n → ℕ) (d : ℕ) : Prop :=
  ∀ S : Finset (Multiset (Fin n)), (∀ l ∈ S, l.card=d) → S.Nonempty →
    ∃ l ∈ S, ∃ j, ∀ u ∈ S, (u.map (w j)).sum = (l.map (w j)).sum → u=l

private theorem weighted_buckets (f : Multiset (Fin n) → ℤ) (s : Finset (Multiset (Fin n)))
    (ts : List (Term n)) (hs : ∀ t ∈ ts, (t.word : Multiset (Fin n)) ∈ s) :
    sumTerms (fun t => t.coefficient*f t.word) ts = ∑ l ∈ s, bucket l ts*f l := by
  classical
  induction ts with
  | nil => simp [bucket, sumTerms]
  | cons t ts ih =>
    have ht := hs t List.mem_cons_self
    have hrest := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    simp only [bucket, sumTerms, List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib] at hrest ⊢
    rw [← hrest]
    simp [ite_mul, ht]

private theorem coeff_buckets (w : Fin n → ℕ) (e : Expr n d) (k : ℕ) (s : Finset (Multiset (Fin n)))
    (hs : ∀ t ∈ terms e, (t.word : Multiset (Fin n)) ∈ s) :
    (poly w e).coeff k =
      ∑ l ∈ s, bucket l (terms e)*(if (l.map w).sum=k then 1 else 0) := by
  rw [coeff_poly, ← weighted_buckets _ s _ hs]
  apply congrArg (fun f : Term n → ℤ => sumTerms f (terms e))
  funext t
  change (if wordIndex w t.word=k then t.coefficient else 0) =
    t.coefficient*(if wordIndex w t.word=k then 1 else 0)
  by_cases hk : wordIndex w t.word=k <;> simp [hk]

/-- Comparisons at projected powers also suffice when collisions disappear successively. -/
theorem eval_eq_of_subset_checks {m : ℕ} {w : Fin m → Fin n → ℕ}
    (hs : SeparatesSubsets w d) (b : ℤ) (p q : Expr n d)
    (h : ∀ j, check (w j) b p q = true) (x : Fin n → R) : p.eval x = q.eval x := by
  classical
  let s := ((terms p ++ terms q).map fun t => (t.word : Multiset (Fin n))).toFinset
  have hp (t : Term n) (ht : t ∈ terms p) : (t.word : Multiset (Fin n)) ∈ s :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,List.mem_append_left _ ht,rfl⟩)
  have hq (t : Term n) (ht : t ∈ terms q) : (t.word : Multiset (Fin n)) ∈ s :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,List.mem_append_right _ ht,rfl⟩)
  let diff (l : Multiset (Fin n)) := bucket l (terms p)-bucket l (terms q)
  have cz (j : Fin m) (k : ℕ) :
      (∑ l ∈ s, diff l*(if (l.map (w j)).sum=k then 1 else 0)) = 0 := by
    simp only [diff, sub_mul, Finset.sum_sub_distrib, ← coeff_buckets _ _ _ s hp,
      ← coeff_buckets _ _ _ s hq, poly_eq_of_check _ b _ _ (h j), sub_self]
  have eq (l : Multiset (Fin n)) (hl : l ∈ s) : diff l = 0 := by
    by_contra ne
    let bad := s.filter fun u => diff u ≠ 0
    have hd (u : Multiset (Fin n)) (hu : u ∈ bad) : u.card=d := by
      have hm := (Finset.mem_filter.mp hu).1
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact (List.mem_append.mp ht).elim (word_length p t) (word_length q t)
    obtain ⟨v,hv,j,hiso⟩ := hs bad hd ⟨l,Finset.mem_filter.mpr ⟨hl,ne⟩⟩
    have hv' := Finset.mem_filter.mp hv
    have z := cz j (v.map (w j)).sum
    rw [Finset.sum_eq_single v] at z
    · exact hv'.2 (by simpa only [if_true, mul_one] using z)
    · intro u hu hne
      by_cases hb : diff u = 0
      · simp [hb]
      · have hk : (u.map (w j)).sum ≠ (v.map (w j)).sum :=
          fun hkey => hne (hiso u (Finset.mem_filter.mpr ⟨hu,hb⟩) hkey)
        simp [hk]
    · exact fun hn => False.elim (hn hv'.1)
  rw [← eval_terms, ← eval_terms, eval_buckets x s _ hp, eval_buckets x s _ hq]
  apply Finset.sum_congr rfl
  intro l hl
  rw [show bucket l (terms p) = bucket l (terms q) from sub_eq_zero.mp (eq l hl)]


end OMA.MDO4.GalePackedHomogeneous
