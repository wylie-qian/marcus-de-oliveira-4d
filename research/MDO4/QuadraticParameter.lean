import MDO4.SectionPolynomial

/-! The three coefficient tables for one free or fractional quadratic parameter. -/
namespace OMA.MDO4.QuadraticParameter

open SectionPolynomial (Term value)
open scoped BigOperators

variable {n : ℕ}

def scale (bounded : Bool) (t : ℝ) : ℝ := if bounded then 1+t else 1

def weight (bounded : Bool) (m : ℕ) (i : Fin 3) : ℕ :=
  if bounded then
    if m ≤ i.val then (2-m).choose (i.val-m) else 0
  else if m = i.val then 1 else 0

private theorem quadratic (bounded : Bool) (m : ℕ) (hm : m ≤ 2) (x v t : ℝ)
    (h : x*scale bounded t = v*t) :
    scale bounded t^2*x^m = v^m * ∑ i : Fin 3, (weight bounded m i : ℝ)*t^i.val := by
  have h₂ := congrArg (fun q : ℝ => q^2) h
  interval_cases m <;> cases bounded <;>
    norm_num [weight,scale,Fin.sum_univ_three,Nat.choose] at h h₂ ⊢
  all_goals nlinarith only [h,h₂,congrArg (fun q : ℝ => t*q) h]

def part (bounded : Bool) (j : Fin n) (i : Fin 3) : List (Term n) → List (Term n)
  | [] => []
  | u :: l =>
    let w := weight bounded (u.powers j) i
    if w = 0 then part bounded j i l
    else ⟨u.coefficient*(w : ℤ),u.powers⟩ :: part bounded j i l

private theorem part_cons (bounded : Bool) (j : Fin n) (i : Fin 3) (u : Term n)
    (l : List (Term n)) (v : Fin n → ℝ) :
    value v (part bounded j i (u::l)) =
      (u.coefficient : ℝ)*(weight bounded (u.powers j) i : ℝ)*(∏ k, v k^u.powers k) +
      value v (part bounded j i l) := by
  by_cases h : weight bounded (u.powers j) i = 0 <;> simp [part,h,value]

private theorem monomial (bounded : Bool) (j : Fin n) (x v : Fin n → ℝ) (t : ℝ)
    (h : x j * scale bounded t = v j*t) (ho : ∀ k, k ≠ j → x k = v k)
    (e : Fin n → ℕ) (he : e j ≤ 2) :
    scale bounded t^2*(∏ k, x k^e k) =
      (∏ k, v k^e k)*(∑ i : Fin 3, (weight bounded (e j) i : ℝ)*t^i.val) := by
  have ht : (∏ k ∈ Finset.univ.erase j, x k^e k) = (∏ k ∈ Finset.univ.erase j, v k^e k) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [ho k (Finset.mem_erase.mp hk).1]
  rw [← Finset.mul_prod_erase Finset.univ (fun k => x k^e k) (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun k => v k^e k) (Finset.mem_univ j),ht]
  linear_combination (∏ k ∈ Finset.univ.erase j, v k^e k) * quadratic bounded (e j) he (x j) (v j) t h

/-- With a common denominator of degree two, the coefficient of each power is a sparse table. -/
theorem expand (bounded : Bool) (j : Fin n) (x v : Fin n → ℝ) (t : ℝ)
    (h : x j * scale bounded t = v j*t) (ho : ∀ k, k ≠ j → x k = v k)
    (l : List (Term n)) (hl : ∀ u ∈ l, u.powers j ≤ 2) :
    scale bounded t^2*value x l = ∑ i : Fin 3, value v (part bounded j i l)*t^i.val := by
  induction l with
  | nil => simp [part,value]
  | cons u l ih =>
    have h₁ := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    have h₂ := monomial bounded j x v t h ho u.powers (hl u List.mem_cons_self)
    simp only [value,part_cons,add_mul,Finset.sum_add_distrib]
    rw [← h₁, mul_add]
    congr 1
    calc
      _ = (u.coefficient : ℝ)*(scale bounded t^2*(∏ k, x k^u.powers k)) := by ring
      _ = _ := by
        rw [h₂,← mul_assoc,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring

end OMA.MDO4.QuadraticParameter
