import MDO4.PrincipalCharts
import MDO4.LaurentFastValue
import MDO4.SixSectionData

/-! Two uncompressed Laurent charts for the right endpoint of section 2. -/
namespace OMA.MDO4.Row2EndpointData

open SectionExpression (Expr)
open FiveChamberCertificate (constant coordinate)
open LaurentSection (Chart cleared)
open scoped BigOperators

abbrev principal (j : Fin 4) : ProjectiveSection.Chart 3 := PrincipalCharts.three (![0,1,3,5] j)
def firstThree : Fin 3 ↪ Fin 5 := ⟨![0,1,2],by decide⟩

def extend : Expr 3 → Expr 5
  | .table t => .table (SectionEmbedding.liftTable firstThree t)
  | .add x y => .add (extend x) (extend y)
  | .mul x y => .mul (extend x) (extend y)
  | .neg x => .neg (extend x)

theorem extend_value {R : Type*} [CommRing R] (q : Expr 3) (x : Fin 5 → R) :
    (extend q).value x = q.value (x ∘ firstThree) := by
  induction q with
  | table t => exact SectionEmbedding.value_lift firstThree firstThree.injective t x
  | add x₁ x₂ h₁ h₂ => simp only [extend,Expr.value,h₁,h₂]
  | mul x₁ x₂ h₁ h₂ => simp only [extend,Expr.value,h₁,h₂]
  | neg x₁ h₁ => simp only [extend,Expr.value,h₁]

private abbrev E := Expr 5
local instance : Add E := ⟨Expr.add⟩
local instance : Mul E := ⟨Expr.mul⟩

def factors (j : Fin 4) (high : Bool) : Fin 10 → Expr 5 :=
  let a := extend ((principal j).numerator 0)
  let b := extend ((principal j).numerator 1)
  let c := extend ((principal j).numerator 2)
  let r := extend (principal j).denominator
  let h := coordinate 3
  let z := coordinate 4
  let one := constant 1 (s := 5)
  let w := one+z
  if high then
    let k := a*w+z*r
    let v := (one+h)*r*w
    ![a,b,c,r,w,k,v,z,(k+v)*(k+r*w),h]
  else
    let d := one+h+z
    let k := a*d+r*(h+constant 2*z+h*z+z*z)
    ![a,b,c,r,w,k,d,w,(one+d)*(r*(one+w)+a),one]

def numeratorIndex : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 6
  | 4 => 7
  | _ => 8

def chart (j : Fin 4) (high : Bool) : Chart 6 5 10 where
  factor := factors j high
  numerator := fun i k => if k.val = numeratorIndex i.val then 1 else 0
  denominator := fun i k =>
    if i.val < 3 then if k.val = 3 then 1 else 0
    else if high then
      if i.val = 3 then if k.val = 5 then 1 else 0
      else if i.val = 4 then if k.val = 4 then 1 else 0
      else if k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨ k.val = 9 then 1 else 0
    else if i.val = 5 ∧ k.val = 5 then 1 else 0

def clearing (high : Bool) (k : Fin 10) : ℕ :=
  if high then if k.val = 3 then 8 else if k.val = 4 ∨ k.val = 5 then 4 else if k.val = 9 then 2 else 0
  else if k.val = 3 then 6 else if k.val = 5 then 2 else 0

abbrev terms := SixSectionData.terms 2

def numerator (j : Fin 4) (high : Bool) : Expr 5 := cleared (chart j high) (clearing high) terms

def box (j : Fin 4) (high : Bool) : Fin 5 → ℕ :=
  if high then ![12,if j = 3 then 13 else 12,12,5,8]
  else ![8,if j = 3 then 9 else 8,8,5,10]

def checked (j : Fin 4) (high : Bool) : Bool :=
  SectionExpression.checkNonnegativeAtWith (box j high) (if high then 51 else 42) (numerator j high)
    (LaurentFastValue.evaluate (chart j high) (clearing high) terms)

private def exponentsBound (t : SectionPolynomial.Term 6) : Prop :=
  t.powers 0+t.powers 1+t.powers 2 ≤ 6 ∧
  t.powers 3+t.powers 5 ≤ 4 ∧ t.powers 4+t.powers 5 ≤ 4 ∧ t.powers 5 ≤ 2

private theorem sum_six (f : Fin 6 → ℕ) : (∑ i, f i) = f 0+(f 1+f 2+f 3+f 4+f 5) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_five]
  rfl

set_option maxHeartbeats 0 in
private theorem exponents : ∀ t ∈ terms, exponentsBound t := by
  have h : terms.all (fun t => decide (t.powers 0+t.powers 1+t.powers 2 ≤ 6 ∧
      t.powers 3+t.powers 5 ≤ 4 ∧ t.powers 4+t.powers 5 ≤ 4 ∧ t.powers 5 ≤ 2)) = true := by decide +kernel
  simpa only [exponentsBound,List.all_eq_true,decide_eq_true_eq] using h

theorem term_bound (j : Fin 4) (high : Bool) :
    ∀ t ∈ terms, LaurentSection.termBound (chart j high) (clearing high) t := by
  intro t ht k
  change (∑ i, (chart j high).denominator i k*t.powers i) ≤
    clearing high k+(∑ i, (chart j high).numerator i k*t.powers i)
  obtain ⟨h₀,h₁,h₂,h₃⟩ := exponents t ht
  cases high <;> fin_cases k <;> norm_num [sum_six,chart,clearing,numeratorIndex] <;> omega

theorem nonneg_of_check (j : Fin 4) (high : Bool) (h : checked j high = true)
    (z : Fin 5 → ℝ) (hz : ∀ i, 0 ≤ z i) : 0 ≤ (numerator j high).value z :=
  SectionExpression.nonneg_of_checkNonnegativeAtWith _ _ _ _
    (LaurentFastValue.evaluate_eq _ _ _) h z hz

end OMA.MDO4.Row2EndpointData
