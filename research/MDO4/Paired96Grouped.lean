import MDO4.Paired96Bounds
import MDO4.LaurentFastValue

/-! Group the cleared numerator by its three crossed exponents before multiplying packed integers. -/
namespace OMA.MDO4.Paired96Grouped

open Matrix SectionPolynomial
open scoped BigOperators
open Paired96ChartData (up down chart clearing box bits)
open Paired96Polynomial (marginTerms degrees fits)

private def key (t : Term 6) : ℕ := t.powers 3+3*t.powers 4+9*t.powers 5
private def digit (r : ℕ) (i : Fin 3) : ℕ := (r/(3^i.val))%3

private theorem digits (d e f : Fin 3) (i : Fin 3) :
    digit (d.val+3*e.val+9*f.val) i = (![d.val,e.val,f.val] : Fin 3 → ℕ) i := by
  revert d e f i
  decide +kernel

private theorem key_lt (t : Term 6) (ht : t ∈ marginTerms) : key t < 27 := by
  have h₃ := fits t ht 3
  have h₄ := fits t ht 4
  have h₅ := fits t ht 5
  change t.powers 3 ≤ 2 at h₃
  change t.powers 4 ≤ 2 at h₄
  change t.powers 5 ≤ 2 at h₅
  unfold key
  omega

private theorem digit_key (t : Term 6) (ht : t ∈ marginTerms) (i : Fin 3) :
    digit (key t) i = t.powers (Fin.natAdd 3 i) := by
  let d : Fin 3 := ⟨t.powers 3,Nat.lt_succ_of_le (fits t ht 3)⟩
  let e : Fin 3 := ⟨t.powers 4,Nat.lt_succ_of_le (fits t ht 4)⟩
  let f : Fin 3 := ⟨t.powers 5,Nat.lt_succ_of_le (fits t ht 5)⟩
  have h := digits d e f i
  fin_cases i <;> exact h

private def withInt {α : Type*} (v : ℤ) (f : ℤ → α) : α :=
  match v with
  | .ofNat n => f (.ofNat n)
  | .negSucc n => f (.negSucc n)

private theorem withInt_eq {α : Type*} (v : ℤ) (f : ℤ → α) : withInt v f = f v := by cases v <;> rfl

private def collect {α : Type*} (f : α → ℤ) : List α → ℤ → ℤ
  | [], v => v
  | a::l, v => withInt (v+f a) (collect f l)

private theorem collect_eq {α : Type*} (f : α → ℤ) (l : List α) (v : ℤ) :
    collect f l v = v+(l.map f).sum := by
  induction l generalizing v with
  | nil => simp [collect]
  | cons a l ih => simp only [collect,withInt_eq,ih,List.map_cons,List.sum_cons,add_assoc]

private def word (u v : Fin 6 → ℤ) (i : Fin 6) (p : ℕ) : ℤ := u i^p*v i^(degrees i-p)

private def left (u v : Fin 6 → ℤ) (t : Term 6) : ℤ :=
  t.coefficient*word u v 0 (t.powers 0)*word u v 1 (t.powers 1)*word u v 2 (t.powers 2)

private def right (u v : Fin 6 → ℤ) (r : ℕ) : ℤ :=
  word u v 3 (digit r 0)*word u v 4 (digit r 1)*word u v 5 (digit r 2)

private def grouped (u v : Fin 6 → ℤ) (l : List (Term 6)) : ℤ :=
  collect (fun r : Fin 27 =>
    collect (fun t => if key t = r.val then left u v t else 0) l 0*right u v r.val)
    (List.finRange 27) 0

private theorem word_product (u v : Fin 6 → ℤ) (t : Term 6) (ht : t ∈ marginTerms) :
    left u v t*right u v (key t) = t.coefficient*∏ i, word u v i (t.powers i) := by
  have h₀ : digit (key t) 0 = t.powers 3 := digit_key t ht 0
  have h₁ : digit (key t) 1 = t.powers 4 := digit_key t ht 1
  have h₂ : digit (key t) 2 = t.powers 5 := digit_key t ht 2
  simp only [left,right,h₀,h₁,h₂,Fin.prod_univ_six]
  ring

private theorem grouped_eq (u v : Fin 6 → ℤ) (l : List (Term 6)) (hl : ∀ t ∈ l, t ∈ marginTerms) :
    grouped u v l = (l.map (fun t => t.coefficient*∏ i, word u v i (t.powers i))).sum := by
  simp only [grouped,collect_eq,zero_add,← List.ofFn_id,List.map_ofFn,Function.comp_apply,id_eq,List.sum_ofFn]
  induction l with
  | nil => simp
  | cons t l ih =>
    have ht := hl t List.mem_cons_self
    have ih' := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
    simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib,ih']
    congr 1
    let r₀ : Fin 27 := ⟨key t,key_lt t ht⟩
    rw [Finset.sum_eq_single r₀]
    · simp only [r₀,if_true]
      exact word_product u v t ht
    · intro r _ hr
      have hnr : key t ≠ r.val := fun h => hr (Fin.ext h.symm)
      simp [hnr]
    · simp

private def forceVec {α : Type*} (g : Fin 6 → ℤ) (f : (Fin 6 → ℤ) → α) : α :=
  withInt (g 0) fun a => withInt (g 1) fun b => withInt (g 2) fun c =>
  withInt (g 3) fun d => withInt (g 4) fun e => withInt (g 5) fun f₅ =>
    f ![a,b,c,d,e,f₅]

private theorem forceVec_eq {α : Type*} (g : Fin 6 → ℤ) (f : (Fin 6 → ℤ) → α) : forceVec g f = f g := by
  simp only [forceVec,withInt_eq]
  congr 1
  funext i
  fin_cases i <;> rfl

def evaluate (c : Fin 4) (z : Fin 6 → ℤ) : ℤ :=
  forceVec (fun i => (up c i).value z) fun u =>
  forceVec (fun i => (down c i).value z) fun v => grouped u v marginTerms

theorem evaluate_eq (c : Fin 4) (z : Fin 6 → ℤ) :
    evaluate c z = (LaurentSection.cleared (chart c) clearing marginTerms).value z := by
  rw [evaluate,forceVec_eq,forceVec_eq,grouped_eq _ _ _ (fun _ h => h)]
  generalize marginTerms = l
  induction l with
  | nil => simp [LaurentSection.cleared,FiveChamberCertificate.constant_value]
  | cons t l ih =>
    change t.coefficient*(∏ i, word _ _ i (t.powers i))+(l.map _).sum =
      (FiveChamberCertificate.constant t.coefficient : SectionExpression.Expr 6).value z*
        (LaurentSection.factors (chart c) (CompactTail96Metrics.powers (chart c) clearing t)).value z+
        (LaurentSection.cleared (chart c) clearing l).value z
    rw [ih,FiveChamberCertificate.constant_value,Int.cast_id]
    congr 1
    rw [LaurentFastValue.factors_value_at,Paired96Bounds.powers_eq,Fin.prod_univ_add (a := 6) (b := 6),
      ← Finset.prod_mul_distrib]
    simp only [word,Fin.append_left,Fin.append_right,chart,Fin.addCases_left,Fin.addCases_right]

end OMA.MDO4.Paired96Grouped
