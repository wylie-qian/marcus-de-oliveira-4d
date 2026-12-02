import MDO4.FiveChamberCoordinates

/-! Exact sparse certificates after clearing the principal compression denominator. -/
namespace OMA.MDO4.PrincipalNumerator

open scoped BigOperators Matrix
open SectionExpression (Expr)
open SectionPolynomial (Term value value_nonneg)
open FiveChamberCertificate (constant coordinate constant_value coordinate_value)
open FiveChamberCoordinates (power power_value)

def denominator : Expr 5 := .add (constant 1) (.mul (coordinate 0) (coordinate 1))

@[simp] theorem denominator_value (z : Fin 5 → ℝ) : denominator.value z = 1+z 0*z 1 := by
  simp only [denominator,Expr.value,constant_value,coordinate_value,Int.cast_one]

structure Coordinates (x z : Fin 5 → ℝ) (u : ℝ) : Prop where
  slack_pos : 0 < u
  first : x 0 = z 0
  scaled : ∀ i : Fin 5, i ≠ 0 → x i = u*z i
  inverse : u*(1+z 0*z 1) = 1

def freeDegree (t : Term 5) : ℕ := t.powers 1+t.powers 2+t.powers 3+t.powers 4

private def cleared (D : ℕ) : List (Term 5) → Expr 5
  | [] => constant 0
  | t :: l => .add (.mul (.table [t]) (power denominator (D-freeDegree t))) (cleared D l)

private theorem term_identity (x z : Fin 5 → ℝ) (u : ℝ) (h : Coordinates x z u)
    (D : ℕ) (t : Term 5) (ht : freeDegree t ≤ D) :
    value x [t] = u^D*(value z [t]*(denominator.value z)^(D-freeDegree t)) := by
  have hscale : value x [t] = u^(freeDegree t)*value z [t] := by
    simp only [freeDegree,value,add_zero,Fin.prod_univ_five,h.first,h.scaled 1 (by decide),
      h.scaled 2 (by decide),h.scaled 3 (by decide),h.scaled 4 (by decide),pow_add,mul_pow]
    ring
  have hden : u*denominator.value z = 1 := by simpa only [denominator_value] using h.inverse
  let e := D-freeDegree t
  have hD : u^D = u^(freeDegree t)*u^e := by
    rw [← pow_add,show freeDegree t+e = D from Nat.add_sub_of_le ht]
  calc
    _ = u^(freeDegree t)*value z [t] := hscale
    _ = u^(freeDegree t)*value z [t]*(u^e*(denominator.value z)^e) := by
      rw [← mul_pow,hden,one_pow,mul_one]
    _ = _ := by rw [hD]; ring

private theorem cleared_value (x z : Fin 5 → ℝ) (u : ℝ) (h : Coordinates x z u)
    (D : ℕ) (l : List (Term 5)) (hD : ∀ t ∈ l, freeDegree t ≤ D) :
    value x l = u^D*(cleared D l).value z := by
  induction l with
  | nil => simp [cleared,value]
  | cons t l ih =>
    have h₁ := term_identity x z u h D t (hD _ List.mem_cons_self)
    have h₂ := ih (fun t ht => hD t (List.mem_cons_of_mem _ ht))
    simp only [value,add_zero] at h₁
    simp only [cleared,Expr.value,power_value,value,add_zero, ← h₂, mul_add]
    rw [← h₁]

variable {k : ℕ}

private def weighted (g : Fin k → Expr 5) : List (Term 5 × Fin k) → Expr 5
  | [] => constant 0
  | (t,i) :: l => .add (.mul (.table [t]) (g i)) (weighted g l)

private theorem weighted_nonneg (g : Fin k → Expr 5) (z : Fin 5 → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hg : ∀ i, 0 ≤ (g i).value z) (l : List (Term 5 × Fin k))
    (hl : ∀ t ∈ l, 0 ≤ t.1.coefficient) : 0 ≤ (weighted g l).value z := by
  induction l with
  | nil => simp [weighted]
  | cons t l ih =>
    obtain ⟨t,i⟩ := t
    have ht : 0 ≤ value z [t] := value_nonneg z hz [t] (fun p hp =>
      (List.mem_singleton.mp hp).symm ▸ hl _ List.mem_cons_self)
    exact add_nonneg (mul_nonneg ht (hg i)) (ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)))

/-- Check the denominator degrees and a conic identity for the entire numerator. -/
def check (d D q : ℕ) (p r : List (Term 5)) (g : Fin k → Expr 5) (l : List (Term 5 × Fin k)) : Bool :=
  decide (0 < q) && p.all (fun t => decide (freeDegree t ≤ D)) &&
    r.all (fun t => decide (0 ≤ t.coefficient)) && l.all (fun t => decide (0 ≤ t.1.coefficient)) &&
    SectionExpression.check d (.mul (constant (q : ℤ)) (cleared D p)) (.add (.table r) (weighted g l))

/-- A checked nonnegative combination gives a weak sign throughout the projected budget. -/
theorem nonneg_of_check (d D q : ℕ) (p r : List (Term 5)) (g : Fin k → Expr 5) (l : List (Term 5 × Fin k))
    (hc : check d D q p r g l = true) (x z : Fin 5 → ℝ) (u : ℝ) (h : Coordinates x z u)
    (hz : ∀ i, 0 ≤ z i) (hg : ∀ i, 0 ≤ (g i).value z) : 0 ≤ value x p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨hq,hD⟩,hr⟩,hl⟩,he⟩ := hc
  have hid := SectionExpression.value_eq_of_check d _ _ he z
  simp only [Expr.value,constant_value,Int.cast_natCast] at hid
  have hR : 0 ≤ (q:ℝ)*(cleared D p).value z := hid ▸ add_nonneg (value_nonneg z hz r hr)
    (weighted_nonneg g z hz hg l hl)
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  rw [cleared_value x z u h D p hD]
  exact mul_nonneg (pow_nonneg h.slack_pos.le _) ((mul_nonneg_iff_of_pos_left hq').mp hR)

end OMA.MDO4.PrincipalNumerator
