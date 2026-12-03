import MDO4.GalePackedHomogeneous
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Bitwise

/-! Certify that encoded exponents distinguish homogeneous monomials. -/
namespace OMA.MDO4.GalePackedHomogeneous

private def sortedWords (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | d+1 =>
    let tail := sortedWords n d
    (List.finRange n).flatMap fun a =>
      (tail.filter fun t => t.all fun i => decide (a ≤ i)).map (a :: ·)

private theorem mem_sortedWords {n d : ℕ} (l : List (Fin n)) (hl : l.length = d)
    (hs : l.Pairwise (· ≤ ·)) : l ∈ sortedWords n d := by
  induction d generalizing l with
  | zero =>
    have hl' := List.length_eq_zero_iff.mp hl
    simp [hl', sortedWords]
  | succ d ih =>
    cases l with
    | nil => simp at hl
    | cons a t =>
      obtain ⟨h₀,h₁⟩ := List.pairwise_cons.mp hs
      have ht := ih t (Nat.succ.inj hl) h₁
      have htest : (t.all fun i => decide (a ≤ i)) = true :=
        List.all_eq_true.mpr fun i hi => decide_eq_true (h₀ i hi)
      exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
        List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht,htest⟩,rfl⟩⟩

private def noCollisions (used : ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks => !used.testBit k && noCollisions (used ||| 2^k) ks

private theorem noCollisions_spec (used : ℕ) (keys : List ℕ)
    (h : noCollisions used keys = true) :
    keys.Nodup ∧ ∀ k ∈ keys, used.testBit k = false := by
  induction keys generalizing used with
  | nil => simp
  | cons k ks ih =>
    have hk : (!used.testBit k) = true ∧ noCollisions (used ||| 2^k) ks = true := by
      simpa only [noCollisions, Bool.and_eq_true] using h
    have hfalse : used.testBit k = false := Bool.eq_false_of_not_eq_true' hk.1
    obtain ⟨hs, hm⟩ := ih _ hk.2
    refine ⟨List.nodup_cons.mpr ⟨?_,hs⟩,?_⟩
    · intro hmem
      have hbit := hm k hmem
      simp only [Nat.testBit_lor, Nat.testBit_two_pow_self, Bool.or_true] at hbit
      contradiction
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hmem
      · exact hfalse
      · have hbit := hm j hmem
        rw [Nat.testBit_lor, Bool.or_eq_false_iff] at hbit
        exact hbit.1

/-- Enumerate only sorted words before checking their encoded exponents. -/
def separatesCheck {n : ℕ} (w : Fin n → ℕ) (d : ℕ) : Bool :=
  noCollisions 0 ((sortedWords n d).map (wordIndex w))

theorem separates_of_check {n : ℕ} (w : Fin n → ℕ) (d : ℕ)
    (h : separatesCheck w d = true) : Separates w d := by
  intro p q hp hq he
  let p' := p.mergeSort (fun a b => decide (a≤b))
  let q' := q.mergeSort (fun a b => decide (a≤b))
  have hp' : p'.Perm p := List.mergeSort_perm p _
  have hq' : q'.Perm q := List.mergeSort_perm q _
  have hmp : p' ∈ sortedWords n d :=
    mem_sortedWords p' (hp'.length_eq.trans hp) (List.pairwise_mergeSort' (·≤·) p)
  have hmq : q' ∈ sortedWords n d :=
    mem_sortedWords q' (hq'.length_eq.trans hq) (List.pairwise_mergeSort' (·≤·) q)
  have he' : wordIndex w p' = wordIndex w q' :=
    (hp'.map w).sum_eq.trans (he.trans (hq'.map w).sum_eq.symm)
  have hkeys := (noCollisions_spec 0 _ h).1
  have h' : p' = q' := List.inj_on_of_nodup_map hkeys hmp hmq he'
  exact hp'.symm.trans (by simpa only [h'] using hq')

/-- A four-element multiset of the thirteen Fourier coordinates has a unique
encoded exponent. The explicit map was obtained by a finite greedy search. -/
def fourierQuarticWeight : Fin 13 → ℕ :=
  open scoped Matrix in
  ![0,1,5,21,55,153,368,856,1424,2603,4967,8194,13663]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem fourierQuarticWeight_separates : Separates fourierQuarticWeight 4 :=
  separates_of_check _ _ (by decide +kernel)

/-- A power-of-two comparison uses bit shifts to construct the encoded coordinates. -/
def checkShifted {n d : ℕ} (w : Fin n → ℕ) (bits : ℕ) (p q : Expr n d) : Bool :=
  let point : Fin n → ℤ := fun i => Nat.shiftLeft 1 (bits*w i)
  decide (p.mass+q.mass < 2^bits) && decide (p.eval point = q.eval point)

private theorem check_of_shifted {n d : ℕ} (w : Fin n → ℕ) (bits : ℕ) (p q : Expr n d)
    (h : checkShifted w bits p q = true) : check w ((2 : ℤ)^bits) p q = true := by
  simp only [checkShifted, Bool.and_eq_true, decide_eq_true_eq] at h
  have hpoint : (fun i => (((2 : ℤ)^bits)^w i)) =
      (fun i => ((Nat.shiftLeft 1 (bits*w i) : ℕ) : ℤ)) := by
    funext i
    change ((2 : ℤ)^bits)^w i = ((1 <<< (bits*w i) : ℕ) : ℤ)
    rw [Nat.shiftLeft_eq, one_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, hpoint]
  exact ⟨⟨pow_pos (by decide) _, by exact_mod_cast h.1⟩, h.2⟩

theorem eval_eq_of_shifted_check {n d : ℕ} {R : Type*} [CommRing R]
    {w : Fin n → ℕ} (hs : Separates w d) (bits : ℕ) (p q : Expr n d)
    (h : checkShifted w bits p q = true) (x : Fin n → R) : p.eval x = q.eval x :=
  eval_eq_of_check hs _ _ _ (check_of_shifted _ _ _ _ h) x

theorem eval_eq_of_shifted_family {m n d : ℕ} {R : Type*} [CommRing R]
    {w : Fin m → Fin n → ℕ} (hs : IsolatingFamily w d) (bits : ℕ) (p q : Expr n d)
    (h : ∀ j, checkShifted (w j) bits p q = true) (x : Fin n → R) : p.eval x = q.eval x :=
  eval_eq_of_isolating_checks hs _ _ _ (fun j => check_of_shifted _ _ _ _ (h j)) x

theorem eval_eq_of_shifted_subset_checks {m n d : ℕ} {R : Type*} [CommRing R]
    {w : Fin m → Fin n → ℕ} (hs : SeparatesSubsets w d) (bits : ℕ) (p q : Expr n d)
    (h : ∀ j, checkShifted (w j) bits p q = true) (x : Fin n → R) : p.eval x = q.eval x :=
  eval_eq_of_subset_checks hs _ _ _ (fun j => check_of_shifted _ _ _ _ (h j)) x

private def repeatedKeys (seen repeated : ℕ) : List ℕ → ℕ
  | [] => repeated
  | k :: ks => repeatedKeys (seen ||| (1 <<< k))
      (if seen.testBit k then repeated ||| (1 <<< k) else repeated) ks

private theorem clear_key (keys : List ℕ) (seen repeated k : ℕ)
    (h : (repeatedKeys seen repeated keys).testBit k = false) :
    repeated.testBit k = false ∧ keys.count k + (if seen.testBit k then 1 else 0) ≤ 1 := by
  induction keys generalizing seen repeated with
  | nil => cases hs : seen.testBit k <;> simp_all [repeatedKeys]
  | cons a l ih =>
    unfold repeatedKeys at h
    obtain ⟨hb,hn⟩ := ih _ _ h
    by_cases ha : a = k
    · subst a
      cases hs : seen.testBit k <;> simp_all [Nat.shiftLeft_eq]
    · have hz : (1 <<< a : ℕ).testBit k = false := by simp [Nat.shiftLeft_eq, ha]
      cases hs : seen.testBit a <;> simp_all

private theorem unique_preimage {α : Type*} (f : α → ℕ) (l : List α) (a c : α)
    (ha : a ∈ l) (hc : c ∈ l) (he : f c = f a) (hn : (l.map f).count (f a) ≤ 1) : c = a := by
  classical
  by_contra h
  obtain ⟨left,right,rfl⟩ := List.append_of_mem ha
  have hc' : c ∈ left ∨ c ∈ right := by simpa [h] using hc
  simp only [List.map_append, List.map_cons, List.count_append, List.count_cons_self] at hn
  rcases hc' with hm | hm
  · have hp := List.count_pos_iff.mpr (List.mem_map.mpr ⟨c,hm,he⟩ : f a ∈ left.map f)
    omega
  · have hp := List.count_pos_iff.mpr (List.mem_map.mpr ⟨c,hm,he⟩ : f a ∈ right.map f)
    omega

def repeatedAt {n : ℕ} (w : Fin n → ℕ) (d : ℕ) : ℕ :=
  repeatedKeys 0 0 ((sortedWords n d).map (wordIndex w))

/-- The set bits mark keys that occur at least twice in the given list. -/
def listRepeated (xs : List ℕ) : ℕ := repeatedKeys 0 0 xs

theorem listRepeated_of_collision {α : Type*} (key : α → ℕ) (xs : List α) {a b : α}
    (ha : a ∈ xs) (hb : b ∈ xs) (hne : b ≠ a) (he : key b = key a) :
    (listRepeated (xs.map key)).testBit (key a) = true := by
  cases hbit : (listRepeated (xs.map key)).testBit (key a) with
  | true => rfl
  | false =>
    have hc := (clear_key _ _ _ _ hbit).2
    exact False.elim (hne (unique_preimage key xs a b ha hb he (by simpa using hc)))

/-- Each sorted monomial has an isolated key under one of the supplied projections. -/
def coversWith {m n : ℕ} (w : Fin m → Fin n → ℕ) (d : ℕ) (masks : Fin m → ℕ) : Bool :=
  (sortedWords n d).all fun l => (List.finRange m).any fun j => !(masks j).testBit (wordIndex (w j) l)

theorem isolating_of_masks {m n : ℕ} (w : Fin m → Fin n → ℕ) (d : ℕ) (masks : Fin m → ℕ)
    (hm : ∀ j, masks j = repeatedAt (w j) d) (hc : coversWith w d masks = true) :
    IsolatingFamily w d := by
  intro p hp
  let sorted (l : List (Fin n)) := l.mergeSort fun a b => decide (a≤b)
  have ordered (l : List (Fin n)) (hl : l.length=d) : sorted l ∈ sortedWords n d :=
    mem_sortedWords _ ((List.mergeSort_perm _ _).length_eq.trans hl)
      (List.pairwise_mergeSort' (·≤·) l)
  have hwidx (j : Fin m) (l : List (Fin n)) : wordIndex (w j) (sorted l) = wordIndex (w j) l :=
    ((List.mergeSort_perm _ _).map (w j)).sum_eq
  have h := List.all_eq_true.mp hc (sorted p) (ordered p hp)
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp h
  refine ⟨j,?_⟩
  intro u hu he
  have hz : (repeatedAt (w j) d).testBit (wordIndex (w j) (sorted p)) = false := by
    simpa only [Bool.not_eq_true', hm] using hj
  have hn := (clear_key _ _ _ _ hz).2
  have he' : wordIndex (w j) (sorted u) = wordIndex (w j) (sorted p) := by
    rw [hwidx,hwidx,he]
  have eq := unique_preimage _ _ _ _ (ordered p hp) (ordered u hu) he' (by simpa using hn)
  have same : (sorted u).Perm p := by rw [eq]; exact List.mergeSort_perm p _
  exact (List.mergeSort_perm _ _).symm.trans same

end OMA.MDO4.GalePackedHomogeneous
