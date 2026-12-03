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

theorem eval_eq_of_shifted_check {n d : ℕ} {R : Type*} [CommRing R]
    {w : Fin n → ℕ} (hs : Separates w d) (bits : ℕ) (p q : Expr n d)
    (h : checkShifted w bits p q = true) (x : Fin n → R) : p.eval x = q.eval x := by
  apply eval_eq_of_check hs ((2 : ℤ)^bits) p q _ x
  simp only [checkShifted, Bool.and_eq_true, decide_eq_true_eq] at h
  have hpoint : (fun i => (((2 : ℤ)^bits)^w i)) =
      (fun i => ((Nat.shiftLeft 1 (bits*w i) : ℕ) : ℤ)) := by
    funext i
    change ((2 : ℤ)^bits)^w i = ((1 <<< (bits*w i) : ℕ) : ℤ)
    rw [Nat.shiftLeft_eq, one_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, hpoint]
  exact ⟨⟨pow_pos (by decide) _, by exact_mod_cast h.1⟩, h.2⟩

end OMA.MDO4.GalePackedHomogeneous
