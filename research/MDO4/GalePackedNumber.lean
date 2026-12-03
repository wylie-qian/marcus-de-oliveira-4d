import MDO4.GaleSectionValue

/-! A signed integer and its ordered exponent addresses certify a complete sparse section. -/
namespace OMA.MDO4.GalePackedNumber

open SectionPolynomial (Term)
open GaleSectionValue (digits exponents)

def address {s : ℕ} (t : Term s) : ℕ := (List.ofFn t.powers).foldl (fun n e => 4*n+e) 0

/-- Summing shifted signed coefficients avoids inspecting every omitted radix digit. -/
def pack {s : ℕ} (l : List (Term s)) : ℤ :=
  l.foldl (fun total t => total + t.coefficient * (↑((1 : ℕ) <<< (8*address t)) : ℤ)) 0

/-- All coefficients are nonzero balanced digits at strictly increasing, recoverable addresses. -/
def wellFormed {s : ℕ} (start limit : ℕ) : List (Term s) → Bool
  | [] => true
  | t::ts =>
    decide (start ≤ address t ∧ address t < limit ∧ -128 ≤ t.coefficient ∧ t.coefficient < 128 ∧
      t.coefficient ≠ 0 ∧ ∀ i, exponents s (address t) i = t.powers i) &&
      wellFormed (address t+1) limit ts

private def relative {s : ℕ} (start : ℕ) : List (Term s) → ℤ
  | [] => 0
  | t::ts => t.coefficient * 256^(address t-start) + relative start ts

private theorem pack_eq {s : ℕ} (l : List (Term s)) : pack l = relative 0 l := by
  have place (n : ℕ) : (↑((1 : ℕ) <<< (8*n)) : ℤ) = 256^n := by
    rw [Nat.shiftLeft_eq, one_mul, pow_mul]
    norm_num
  have aux (acc : ℤ) : l.foldl (fun total t => total +
      t.coefficient * (↑((1 : ℕ) <<< (8*address t)) : ℤ)) acc = acc + relative 0 l := by
    induction l generalizing acc with
    | nil => simp [relative]
    | cons t ts ih =>
      rw [List.foldl_cons, ih]
      simp [place, relative, add_assoc]
  simpa [pack] using aux 0

private theorem lower {s a b : ℕ} {l : List (Term s)} (h : wellFormed a b l = true) :
    ∀ t ∈ l, a ≤ address t := by
  induction l generalizing a with
  | nil => simp
  | cons t ts ih =>
    simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
    intro u hu
    rcases List.mem_cons.mp hu with rfl | ht
    · exact h.1.1
    · exact h.1.1.trans ((Nat.le_succ _).trans (ih h.2 _ ht))

private theorem shift_relative {s a b : ℕ} (l : List (Term s)) (hab : a ≤ b)
    (hmin : ∀ t ∈ l, b ≤ address t) : relative a l = 256^(b-a)*relative b l := by
  induction l with
  | nil => simp [relative]
  | cons t ts ih =>
    have ht := hmin t List.mem_cons_self
    have he : address t-a = (b-a)+(address t-b) := by omega
    rw [relative, relative, he, pow_add, ih (fun u hu => hmin u (List.mem_cons_of_mem _ hu))]
    ring

private theorem digits_zero {s : ℕ} (fuel a : ℕ) (acc : List (Term s)) :
    digits fuel a 0 acc = acc.reverse := by cases fuel <;> simp [digits]

private theorem leading_zero {s : ℕ} (fuel a : ℕ) (z : ℤ) (acc : List (Term s)) :
    digits (fuel+1) a (256*z) acc = digits fuel (a+1) z acc := by
  by_cases h : z = 0
  · simp [h, digits_zero]
  · have hn : 256*z ≠ 0 := by omega
    rw [digits]
    simp [hn]

private theorem skip {s : ℕ} (n fuel a : ℕ) (z : ℤ) (acc : List (Term s)) :
    digits (n+fuel) a (256^n*z) acc = digits fuel (a+n) z acc := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, show (256:ℤ)^(n+1)*z = 256*(256^n*z) by rw [pow_succ]; ring, leading_zero, ih]
    congr 1
    omega

private theorem read_term {s : ℕ} (fuel a : ℕ) (z : ℤ) (t : Term s) (acc : List (Term s))
    (hl : -128 ≤ t.coefficient) (hh : t.coefficient < 128) (hn : t.coefficient ≠ 0)
    (he : ∀ i, exponents s a i = t.powers i) :
    digits (fuel+1) a (t.coefficient+256*z) acc = digits fuel (a+1) z (t::acc) := by
  have hz : t.coefficient+256*z ≠ 0 := by omega
  have hd : (t.coefficient+256*z+128)%256-128 = t.coefficient := by omega
  have term : (⟨t.coefficient, exponents s a⟩ : Term s) = t := by
    cases t
    congr 1
    exact funext he
  rw [digits]
  simp [hz, hd, hn, term]

private theorem recover {s : ℕ} (l : List (Term s)) (a b : ℕ) (acc : List (Term s))
    (h : wellFormed a b l = true) :
    digits (b-a) a (relative a l) acc = acc.reverse ++ l := by
  induction l generalizing a acc with
  | nil => simp [relative, digits_zero]
  | cons t ts ih =>
    simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha,hb,hl,hh,hn,he⟩,ht⟩ := h
    have hs := shift_relative (a := a) ts (Nat.le_succ_of_le ha) (lower ht)
    have hz : relative a (t::ts) = 256^(address t-a)*
        (t.coefficient+256*relative (address t+1) ts) := by
      rw [relative, hs, show address t+1-a = (address t-a)+1 by omega, pow_succ]
      ring
    have hf : b-a = (address t-a) + ((b-(address t+1))+1) := by omega
    rw [hz, hf, skip, show a+(address t-a) = address t by omega,
      read_term _ _ _ _ _ hl hh hn he, ih _ _ ht]
    simp

/-- One integer comparison and the finite digit bounds identify the entire stored table. -/
theorem table_of_pack {s : ℕ} (axes : Fin s → Fin 13) (l : List (Term s))
    (h : wellFormed 0 (4^s) l = true)
    (hv : GaleSectionValue.signedValue axes (GaleSectionValue.point s) = pack l) :
    GaleSectionValue.table axes = l := by
  rw [GaleSectionValue.table, hv, pack_eq]
  simpa using recover l 0 (4^s) [] h

/-- A cross-multiplied quartic value with nonzero denominator certifies exact division. -/
theorem table_of_scaled {s : ℕ} (axes : Fin s → Fin 13) (l : List (Term s))
    (h : wellFormed 0 (4^s) l = true)
    (hd : (GaleSectionValue.scaledEvaluation axes (GaleSectionValue.point s)).2 ≠ 0)
    (hv : (GaleSectionValue.scaledEvaluation axes (GaleSectionValue.point s)).1 =
      (GaleSectionValue.scaledEvaluation axes (GaleSectionValue.point s)).2 * pack l) :
    GaleSectionValue.table axes = l := by
  apply table_of_pack axes l h
  rw [GaleSectionValue.signedValue, hv, Int.mul_ediv_cancel_left _ hd]

end OMA.MDO4.GalePackedNumber
