import MDO4.SixPrincipalSingletonCcfValues
import MDO4.LaurentFastValue

/-! Split the crossed chart parameter before testing packed coefficient signs. -/

namespace OMA.MDO4.SixPrincipalSingletonCcfSlices

open scoped BigOperators
open SectionExpression (Expr)
open SectionPolynomial (Term)
open SixPrincipalSingletonCcfData (chart chartOf principal clearing degree numerator width crossed_degree_le_two)
open LaurentSection (scalarProduct cleared factors factors_value)
open FiveChamberCertificate (constant scale)

def flat (p : Fin 4) (q : Fin 3) : LaurentSection.Chart 6 6 14 :=
  { chart p q with factor := fun j => if j = 9 ∨ j = 10 then constant 1 else (chart p q).factor j }

def exponent (c : LaurentSection.Chart 6 6 14) (D : Fin 14 → ℕ) (t : Term 6) (j : Fin 14) : ℕ :=
  D j+(∑ i : Fin 6, c.numerator i j*t.powers i)-(∑ i : Fin 6, c.denominator i j*t.powers i)

private theorem cleared_cons (c : LaurentSection.Chart 6 6 14) (D : Fin 14 → ℕ) (t : Term 6)
    (l : List (Term 6)) (z : Fin 6 → ℝ) :
    (cleared c D (t::l)).value z = (t.coefficient : ℝ)*scalarProduct c z (exponent c D t)+(cleared c D l).value z := by
  change (constant t.coefficient : Expr 6).value z*(factors c (exponent c D t)).value z+_ = _
  rw [FiveChamberCertificate.constant_value,factors_value]

private theorem sum_six (g : Fin 6 → ℕ) : (∑ i, g i) = g 0+(g 1+g 2+g 3+g 4+g 5) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_five]
  rfl

private theorem vector_six {T : Type*} (a b c d e f : T) :
    let v : Fin 6 → T := ![a,b,c,d,e,f]
    v 0 = a ∧ v 1 = b ∧ v 2 = c ∧ v 3 = d ∧ v 4 = e ∧ v 5 = f :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem exponent_crossed (p : Fin 4) (q : Fin 3) (t : Term 6) :
    exponent (chart p q) (clearing q) t 9 = t.powers 5 ∧
      exponent (chart p q) (clearing q) t 10 = (if q = 0 then 0 else 2-t.powers 5) := by
  fin_cases q <;> norm_num [exponent,chart,chartOf,clearing,sum_six,vector_six,List.count_cons,Fin.ext_iff]
  all_goals exact ⟨rfl,rfl⟩

private theorem crossed_values (p : Fin 4) (q : Fin 3) (z : Fin 6 → ℝ) :
    ((chart p q).factor 9).value z = z 5 ∧ ((chart p q).factor 10).value z = 1+z 5 := by
  fin_cases q <;> simp [chart,chartOf]

private def other : Finset (Fin 14) := (Finset.univ.erase 9).erase 10

private theorem peel (f : Fin 14 → ℝ) : (∏ j, f j) = f 9*(f 10*∏ j ∈ other, f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ 9),
    ← Finset.mul_prod_erase (Finset.univ.erase 9) f (by simp : (10 : Fin 14) ∈ Finset.univ.erase 9)]
  rfl

private theorem split_product (p : Fin 4) (q : Fin 3) (z : Fin 6 → ℝ) (t : Term 6) :
    scalarProduct (chart p q) z (exponent (chart p q) (clearing q) t) =
      z 5^t.powers 5*(1+z 5)^(if q = 0 then 0 else 2-t.powers 5)*
        scalarProduct (flat p q) z (exponent (flat p q) (clearing q) t) := by
  let e := exponent (chart p q) (clearing q) t
  let f (i : Fin 14) := ((chart p q).factor i).value z^e i
  let g (i : Fin 14) := ((flat p q).factor i).value z^e i
  change (∏ j, f j) = z 5^t.powers 5*(1+z 5)^(if q = 0 then 0 else 2-t.powers 5)*(∏ j, g j)
  obtain ⟨h₁,h₂⟩ := crossed_values p q z
  obtain ⟨h₃,h₄⟩ := exponent_crossed p q t
  have hg₁ : g 9 = 1 := by simp [g,flat]
  have hg₂ : g 10 = 1 := by simp [g,flat]
  have h : (∏ j ∈ other, f j) = (∏ j ∈ other, g j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have h₁ : j ≠ 10 := (Finset.mem_erase.mp hj).1
    have h₂ : j ≠ 9 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp [f,g,flat,h₁,h₂]
  rw [peel f,peel g,hg₁,hg₂,one_mul,one_mul,h]
  dsimp only [f,e]
  rw [h₁,h₂,h₃,h₄]
  ring

def group (p : Fin 4) (q : Fin 3) (l : List (Term 6)) (k : ℕ) : Expr 6 :=
  cleared (flat p q) (clearing q) (l.filter (fun t => decide (t.powers 5 = k)))

private def powerAt (q : Fin 3) (z : Fin 6 → ℝ) (k : ℕ) : ℝ :=
  z 5^k*(1+z 5)^(if q = 0 then 0 else 2-k)

private theorem grouped (p : Fin 4) (q : Fin 3) (l : List (Term 6)) (z : Fin 6 → ℝ)
    (hl : ∀ t ∈ l, t.powers 5 ≤ 2) :
    (cleared (chart p q) (clearing q) l).value z =
      powerAt q z 0*(group p q l 0).value z+powerAt q z 1*(group p q l 1).value z+
        powerAt q z 2*(group p q l 2).value z := by
  induction l with
  | nil => simp [cleared,group]
  | cons t l ih =>
    have hf := hl t List.mem_cons_self
    have ht := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    have h := split_product p q z t
    have hor : t.powers 5 = 0 ∨ t.powers 5 = 1 ∨ t.powers 5 = 2 := by omega
    have hterm (k : ℕ) (hk : t.powers 5 = k) :
        scalarProduct (chart p q) z (exponent (chart p q) (clearing q) t) = powerAt q z k*
          scalarProduct (flat p q) z (exponent (flat p q) (clearing q) t) := by
      simpa only [powerAt,hk] using h
    rw [cleared_cons,ht]
    rcases hor with h0 | h1 | h2
    · rw [hterm 0 h0]
      norm_num [group,List.filter_cons,h0,cleared_cons]
      ring
    · rw [hterm 1 h1]
      norm_num [group,List.filter_cons,h1,cleared_cons]
      ring
    · rw [hterm 2 h2]
      norm_num [group,List.filter_cons,h2,cleared_cons]
      ring

private abbrev terms := SixSectionData.terms 2

/-- Only the linear and quadratic coefficients in the last parameter need the sign mask. -/
def increment (p : Fin 4) (q : Fin 3) (k : Bool) : Expr 6 :=
  if q = 0 then group p q terms (if k then 2 else 1)
  else if k then .add (.add (group p q terms 0) (group p q terms 1)) (group p q terms 2)
  else .add (scale 2 (group p q terms 0)) (group p q terms 1)

/-- In these expressions the last parameter is absent, shortening the packed degree box by a factor of three. -/
def sliceDegree (p : Fin 4) (q : Fin 3) (i : Fin 6) : ℕ := if i = 5 then 0 else degree p q i

private def groupFast (p : Fin 4) (q : Fin 3) (k : ℕ) (z : Fin 6 → ℤ) : ℤ :=
  LaurentFastValue.evaluate (flat p q) (clearing q) (terms.filter (fun t => decide (t.powers 5 = k))) z

private theorem groupFast_eq (p : Fin 4) (q : Fin 3) (k : ℕ) (z : Fin 6 → ℤ) :
    groupFast p q k z = (group p q terms k).value z :=
  LaurentFastValue.evaluate_eq _ _ _ z

/-- Evaluate a crossed coefficient at integer coordinates using cached named factors. -/
def incrementValue (p : Fin 4) (q : Fin 3) (k : Bool) (z : Fin 6 → ℤ) : ℤ :=
  if q = 0 then groupFast p q (if k then 2 else 1) z
  else if k then groupFast p q 0 z+groupFast p q 1 z+groupFast p q 2 z
  else 2*groupFast p q 0 z+groupFast p q 1 z

theorem incrementValue_eq (p : Fin 4) (q : Fin 3) (k : Bool) (z : Fin 6 → ℤ) :
    incrementValue p q k z = (increment p q k).value z := by
  by_cases hq : q = 0 <;> cases k <;> simp [incrementValue,increment,hq,groupFast_eq,Expr.value]

/-- The packed sign test uses the exact cached evaluator for the selected slice. -/
def sliceCheck (p : Fin 4) (q : Fin 3) (k : Bool) : Bool :=
  SectionExpression.checkNonnegativeAtWith (sliceDegree p q) (width p q) (increment p q k) (incrementValue p q k)

private theorem numerator_expanded (p : Fin 4) (q : Fin 3) (z : Fin 6 → ℝ) :
    (numerator p q).value z = (group p q terms 0).value z+z 5*(increment p q false).value z+
      (z 5)^2*(increment p q true).value z := by
  rw [numerator,grouped p q terms z crossed_degree_le_two]
  by_cases hq : q = 0 <;> norm_num [powerAt,increment,hq,Expr.value]
  all_goals ring

private theorem principal_update (p : Fin 4) (z : Fin 6 → ℝ) (r : ℝ) :
    let P := principal p
    let w := Function.update z 5 r
    P.first.value w = P.first.value z ∧ P.second.value w = P.second.value z ∧
      P.third.value w = P.third.value z ∧ P.denominator.value w = P.denominator.value z ∧
      P.slack.value w = P.slack.value z := by
  fin_cases p <;> norm_num [principal,Fin.ext_iff]

private theorem flat_update (p : Fin 4) (q : Fin 3) (z : Fin 6 → ℝ) (r : ℝ) (i : Fin 14) :
    ((flat p q).factor i).value (Function.update z 5 r) = ((flat p q).factor i).value z := by
  obtain ⟨ha,hb,hc,hd,hu⟩ := principal_update p z r
  fin_cases q <;> fin_cases i <;> norm_num [flat,chart,chartOf,ha,hb,hc,hd,hu,Fin.ext_iff]

private theorem group_update (p : Fin 4) (q : Fin 3) (l : List (Term 6)) (i : ℕ) (z : Fin 6 → ℝ) (r : ℝ) :
    (group p q l i).value (Function.update z 5 r) = (group p q l i).value z := by
  unfold group
  induction l.filter (fun t => decide (t.powers 5 = i)) with
  | nil => simp [cleared]
  | cons t l ih => simp only [cleared_cons,scalarProduct,flat_update,ih]

/-- Two checked coefficients compare the cleared value with its strictly positive crossed face. -/
theorem face_le_of_increments (p : Fin 4) (q : Fin 3) (z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ k : Bool, 0 ≤ (increment p q k).value z) :
    (numerator p q).value (Function.update z 5 0) ≤ (numerator p q).value z := by
  have he : (numerator p q).value (Function.update z 5 0) = (group p q terms 0).value z := by
    rw [numerator_expanded,Function.update_self,group_update]
    ring
  rw [he,numerator_expanded]
  linarith only [mul_nonneg (hz 5) (h false),mul_nonneg (sq_nonneg (z 5)) (h true)]

theorem face_le (p : Fin 4) (q : Fin 3) (z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ k : Bool, SectionExpression.checkNonnegativeAt (sliceDegree p q) (width p q) (increment p q k) = true) :
    (numerator p q).value (Function.update z 5 0) ≤ (numerator p q).value z :=
  face_le_of_increments p q z hz fun k => SectionExpression.nonneg_of_checkNonnegativeAt _ _ _ (h k) z hz

/-- The same comparison from cached integer check values. -/
theorem face_le_fast (p : Fin 4) (q : Fin 3) (z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ k : Bool, sliceCheck p q k = true) :
    (numerator p q).value (Function.update z 5 0) ≤ (numerator p q).value z := by
  apply face_le p q z hz
  intro k
  have h' := h k
  rw [sliceCheck,funext (incrementValue_eq p q k)] at h'
  exact h'

end OMA.MDO4.SixPrincipalSingletonCcfSlices
