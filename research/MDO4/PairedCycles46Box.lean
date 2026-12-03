import MDO4.LaurentFastValue
import MDO4.SixSectionData

/-! The positive crossed box for the large-principal part of section 46. -/
namespace OMA.MDO4.PairedCycles46Box

open Matrix
open LaurentSection (Chart Represents scalarProduct)
open SectionExpression (Expr)
open SectionPolynomial (Term value)
open FiveChamberCertificate (constant coordinate constant_value)
open scoped BigOperators

noncomputable section

private abbrev terms := SixSectionData.terms 46

private def binomial (k : ℕ) (i : Fin 3) : ℕ := if k ≤ i.val then (2-k).choose (i.val-k) else 0
private def blend (t : ℝ) (i : Fin 3) : ℝ := t^i.val*(1-t)^(2-i.val)

private theorem binomial_blend (t : ℝ) (k : ℕ) (hk : k ≤ 2) :
    (∑ i : Fin 3, blend t i * (binomial k i : ℝ)) = t^k := by
  interval_cases k <;> norm_num [binomial,blend,Fin.sum_univ_three] <;> ring

private def stretchTerm (i : Fin 3) (t : Term 6) : Term 6 :=
  ⟨(binomial (t.powers 2) i : ℤ)*t.coefficient,t.powers⟩

private def stretch (i : Fin 3) : List (Term 6) := terms.map (stretchTerm i)

private theorem value_blend (p : List (Term 6)) (hp : ∀ s ∈ p, s.powers 2 ≤ 2) (a b c d e f t : ℝ) :
    value ![a,b,c*t,d,e,f] p = ∑ i : Fin 3, blend t i * value ![a,b,c,d,e,f] (p.map (stretchTerm i)) := by
  induction p with
  | nil => simp [value]
  | cons k p ih =>
      have hi := ih (fun s h => hp s (List.mem_cons_of_mem k h))
      have hb := binomial_blend t (k.powers 2) (hp k (List.mem_cons_self))
      simp only [List.map_cons,value,mul_add,Finset.sum_add_distrib] at *
      rw [← hi]
      congr 1
      simp only [stretchTerm,Int.cast_mul,Int.cast_natCast,Fin.prod_univ_six,Matrix.cons_val]
      rw [mul_pow, ← hb]
      simp_rw [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

private def onePlus (e : Expr 5) : Expr 5 := .add (constant 1) e

private def principal : Expr 5 :=
  .add (.add (.add (constant 1) (coordinate 3)) (coordinate 4)) (coordinate 0)

private def productDen : Expr 5 := .mul principal (onePlus (coordinate 1))

private def chart : Chart 6 5 8 where
  factor := ![coordinate 1, coordinate 2, coordinate 3, coordinate 4, principal, productDen,
    .add productDen (coordinate 1), onePlus (coordinate 2)]
  numerator := ![![0,0,0,0,1,0,0,0], ![1,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,1,0], ![0,1,0,0,0,0,1,0], ![0,0,1,0,0,0,0,0], ![0,0,0,1,0,0,0,0]]
  denominator := ![0, ![0,0,0,0,0,1,0,0], ![0,0,0,0,0,1,0,0], ![0,0,0,0,0,1,0,1], 0, 0]

private def degrees : Fin 8 → ℕ := ![0,0,0,0,0,6,0,2]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem exponents (i : Fin 3) : ∀ t ∈ stretch i, LaurentSection.termBound chart degrees t := by
  fin_cases i
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 40000 in
private theorem second_degree : ∀ t ∈ terms, t.powers 2 ≤ 2 := by decide +kernel

private def residual (i : Fin 3) : Expr 5 := .add (LaurentSection.cleared chart degrees (stretch i)) (.neg (constant 1))

private def box : Fin 5 → ℕ := ![8,6,2,10,10]

private def packedValue (i : Fin 3) (z : Fin 5 → ℤ) : ℤ :=
  LaurentFastValue.evaluateWithCaps chart degrees (stretch i) ![2,2,2,2,2,6,4,2] z - 1

private theorem packedValue_eq (i : Fin 3) (z : Fin 5 → ℤ) : packedValue i z = (residual i).value z := by
  simp [packedValue,residual,LaurentFastValue.evaluateWithCaps_eq,Expr.value,sub_eq_add_neg]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked (i : Fin 3) : SectionExpression.checkNonnegativeAtWith box 34 (residual i) (packedValue i) = true := by
  fin_cases i
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
private theorem factors (a b d e f A B D : ℝ) (hA : a = 1+e+f+A)
    (hB : b*(a*(1+B)) = B) (hD : d*(1+D) = (1+b)*D)
    (ha : 0 < a) (hBp : 0 ≤ B) (hDp : 0 ≤ D) : Represents chart ![a,b,1+b,d,e,f] ![A,B,D,e,f] := by
  have hD' : d*((1+e+f+A)*(1+B)*(1+D)) = D*((1+e+f+A)*(1+B)+B) := by
    calc
      _ = (a*(1+B))*(d*(1+D)) := by rw [hA]; ring
      _ = D*(a*(1+B)+b*(a*(1+B))) := by rw [hD]; ring
      _ = _ := by rw [hB,hA]
  have hp : 0 < 1+e+f+A := hA ▸ ha
  constructor
  · intro i
    fin_cases i <;> norm_num [chart,scalarProduct,Fin.prod_univ_succ,
      principal,productDen,onePlus,Expr.value,Matrix.cons_val_succ',Matrix.cons_val_zero',
      Matrix.cons_val] <;> positivity
  · intro i
    fin_cases i <;> norm_num [chart,scalarProduct,Fin.prod_univ_succ,
      principal,productDen,onePlus,Expr.value,Matrix.cons_val_succ',Matrix.cons_val_zero',Matrix.cons_val]
    · exact hA
    · change b*((1+e+f+A)*(1+B)) = B
      simpa only [hA] using hB
    · change (1+b)*((1+e+f+A)*(1+B)) = (1+e+f+A)*(1+B)+B
      rw [← hA]
      linear_combination hB
    · exact hD'
    · rfl
    · rfl

/-- The strict principal-product budget gives a positive matching factor throughout the small crossed box. -/
theorem value_pos (a b c d e f : ℝ) (ha : 1+e+f < a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hab : a*b < 1)
    (hC : c < 1+b) (hD : d < 1+b) : 0 < value ![a,b,c,d,e,f] terms := by
  let A := a-(1+e+f)
  let B := a*b/(1-a*b)
  let D := d/(1+b-d)
  let z : Fin 5 → ℝ := ![A,B,D,e,f]
  have hap : 0 < a := lt_trans (by positivity) ha
  have hA : 0 ≤ A := sub_nonneg.mpr ha.le
  have hBp : 0 ≤ B := div_nonneg (mul_nonneg hap.le hb) (sub_nonneg.mpr hab.le)
  have hDp : 0 ≤ D := div_nonneg hd (sub_nonneg.mpr hD.le)
  have hz (i : Fin 5) : 0 ≤ z i := by
    fin_cases i
    · exact hA
    · exact hBp
    · exact hDp
    · exact he
    · exact hf
  have ha_eq : a = 1+e+f+A := by dsimp [A]; ring
  have hb_eq : b*(a*(1+B)) = B := calc
    _ = (a*b)*(1+B) := by ring
    _ = B := by
      let p := a*b
      change p*(1+p/(1-p)) = p/(1-p)
      have hp : 1-p ≠ 0 := (sub_pos.mpr hab).ne'
      field_simp [hp]
      ring
  have hd_eq : d*(1+D) = (1+b)*D := by
    dsimp [D]
    field_simp [(sub_pos.mpr hD).ne']
    ring
  have hR := factors a b d e f A B D ha_eq hb_eq hd_eq hap hBp hDp
  have hP : 0 < 1+e+f+A := ha_eq ▸ hap
  have hden : 0 ≤ scalarProduct chart z degrees := by
    norm_num [chart,degrees,scalarProduct,Fin.prod_univ_succ,principal,
      productDen,onePlus,Expr.value,Matrix.cons_val_succ',Matrix.cons_val_zero',Matrix.cons_val,z]
    positivity
  have hpos (i : Fin 3) : 0 < value ![a,b,1+b,d,e,f] (stretch i) := by
    have hV := LaurentSection.cleared_value chart degrees (stretch i) _ z hR (exponents i)
    have hN := SectionExpression.nonneg_of_checkNonnegativeAtWith box 34 (residual i) (packedValue i)
      (packedValue_eq i) (checked i) z hz
    simp only [residual,Expr.value,constant_value,Int.cast_one,hV] at hN
    exact pos_of_mul_pos_right (by linarith only [hN]) hden
  let u := c/(1+b)
  have hOne : 0 < 1+b := by positivity
  have hU : 0 ≤ u := div_nonneg hc hOne.le
  have hU' : u < 1 := (div_lt_one hOne).mpr hC
  have hEq : (1+b)*u = c := by dsimp [u]; field_simp
  rw [← hEq, value_blend terms second_degree]
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (mul_nonneg (pow_nonneg hU _) (pow_nonneg (sub_nonneg.mpr hU'.le) _)) (hpos i).le
  · refine ⟨0,Finset.mem_univ _,mul_pos ?_ (hpos 0)⟩
    simp only [blend,Fin.val_zero,pow_zero,one_mul,Nat.sub_zero]
    exact pow_pos (sub_pos.mpr hU') _

end

end OMA.MDO4.PairedCycles46Box
