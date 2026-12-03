import MDO4.Row2Parts
import MDO4.Row2EndpointData

/-! The constant and linear coefficient bounds for the section 2 quadratic. -/
namespace OMA.MDO4.Row2Vertex

open Row2EndpointData (principal extend extend_value firstThree)
open Row2Parts (q slice)
open LaurentSection (Chart cleared scalarProduct)
open SectionPolynomial (Term value)
open SectionExpression (Expr)
open FiveChamberCertificate (constant coordinate constant_value coordinate_value)
open scoped BigOperators

private def shift (c : ℤ) (p : Fin 5 → ℕ) (l : List (Term 5)) : List (Term 5) :=
  l.map fun t => ⟨c*t.coefficient,fun i => p i+t.powers i⟩

private theorem value_append (z : Fin 5 → ℝ) (l r : List (Term 5)) :
    value z (l++r) = value z l+value z r := by
  induction l with
  | nil => simp [value]
  | cons t l ih => simp only [List.cons_append,value,ih,add_assoc]

private theorem value_shift (z : Fin 5 → ℝ) (c : ℤ) (p : Fin 5 → ℕ) (l : List (Term 5)) :
    value z (shift c p l) = (c:ℝ)*(∏ i,z i^p i)*value z l := by
  induction l with
  | nil => simp [shift,value]
  | cons t l ih =>
    simp only [shift,List.map_cons,value,Int.cast_mul,pow_add,Finset.prod_mul_distrib]
    change _ + value z (shift c p l) = _
    rw [ih]
    ring

def residual : List (Term 5) :=
  slice 1 ++ shift (-1) ![1,0,0,0,0] (slice 1) ++ shift 1 ![2,0,0,0,0] (slice 1) ++
  shift (-1) ![0,0,0,1,0] (slice 2) ++ shift (-1) ![0,0,0,0,1] (slice 2) ++
  shift (-1) ![0,0,0,1,1] (slice 2) ++
  [⟨-2,![2,0,0,3,1]⟩,⟨4,![2,0,0,2,2]⟩,⟨-2,![2,0,0,1,3]⟩,
   ⟨2,![3,0,0,3,1]⟩,⟨-4,![3,0,0,2,2]⟩,⟨2,![3,0,0,1,3]⟩]

theorem residual_value (a b c d e : ℝ) :
    value ![a,b,c,d,e] residual = (1-a+a^2)*q 1 a b c d e-(d+e+d*e)*q 2 a b c d e-
      2*a^2*(1-a)*d*e*(d-e)^2 := by
  simp only [residual,value_append,value_shift]
  norm_num [Fin.prod_univ_succ,value,q]
  ring

private def chart (j : Fin 4) : Chart 5 5 6 where
  factor k := if h : k.val < 3 then extend ((principal j).numerator ⟨k.val,h⟩)
    else if k.val = 3 then extend (principal j).denominator else coordinate ⟨k.val-1,by omega⟩
  numerator i k := if k.val = (if i.val < 3 then i.val else i.val+1) then 1 else 0
  denominator i k := if i.val < 3 ∧ k.val = 3 then 1 else 0

private def clearing (k : Fin 6) : ℕ := if k.val = 3 then 8 else 0

private def collection (vertex : Bool) : List (Term 5) := if vertex then residual else slice 0

private def expr (j : Fin 4) (vertex : Bool) : Expr 5 := cleared (chart j) clearing (collection vertex)

private def testExpr (j : Fin 4) (vertex : Bool) : Expr 5 :=
  if vertex then expr j vertex else .add (expr j vertex) (.neg (constant 1))

private def evaluate (j : Fin 4) (vertex : Bool) (z : Fin 5 → ℤ) : ℤ :=
  LaurentFastValue.evaluate (chart j) clearing (collection vertex) z - if vertex then 0 else 1

def checked (j : Fin 4) (vertex : Bool) : Bool :=
  SectionExpression.checkNonnegativeAtWith ![8,10,8,3,3] 32 (testExpr j vertex) (evaluate j vertex)

set_option maxHeartbeats 0 in
private theorem exponents (vertex : Bool) : ∀ t ∈ collection vertex, t.powers 0+t.powers 1+t.powers 2 ≤ 8 := by
  have h : ∀ b : Bool, (collection b).all (fun t => decide
      (t.powers 0+t.powers 1+t.powers 2 ≤ 8)) = true := by decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using h vertex

private theorem term_bound (j : Fin 4) (vertex : Bool) :
    ∀ t ∈ collection vertex, LaurentSection.termBound (chart j) clearing t := by
  intro t ht k
  change (∑ i, (chart j).denominator i k*t.powers i) ≤ clearing k+(∑ i, (chart j).numerator i k*t.powers i)
  have ho := exponents vertex t ht
  fin_cases k <;> norm_num [chart,clearing,Fin.sum_univ_five]
  omega

private theorem test_sign (j : Fin 4) (vertex : Bool) (h : checked j vertex = true)
    (z : Fin 5 → ℝ) (hz : ∀ i, 0 ≤ z i) : 0 ≤ (testExpr j vertex).value z := by
  refine SectionExpression.nonneg_of_checkNonnegativeAtWith _ _ _ _ ?_ h z hz
  intro y
  rw [evaluate,LaurentFastValue.evaluate_eq]
  cases vertex <;> simp [testExpr,expr,Expr.value,constant_value,sub_eq_add_neg]

private def point (w : Fin 3 → ℝ) (d e : ℝ) : Fin 5 → ℝ := ![w 0,w 1,w 2,d,e]

private theorem point_first (w : Fin 3 → ℝ) (d e : ℝ) : point w d e ∘ firstThree = w := by
  funext i
  fin_cases i <;> rfl

private theorem real_bound (checks : ∀ (j : Fin 4) (b : Bool), checked j b = true)
    (j : Fin 4) (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) {a b c d e : ℝ}
    (h : ProjectiveSection.Represents (principal j) ![a,b,c] w) (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 < q 0 a b c d e ∧ 0 ≤ value ![a,b,c,d,e] residual := by
  let R := (principal j).denominator.value w
  let z := point w d e
  have hR : 0 < R := h.1
  have hcomp : (![w 0,w 1,w 2,d,e] : Fin 5 → ℝ) ∘ firstThree = w := point_first w d e
  have hfactors : (fun i => ((chart j).factor i).value z) =
      (![R*a,R*b,R*c,R,d,e] : Fin 6 → ℝ) := by
    funext i
    fin_cases i <;> simp [chart,extend_value,z,hcomp,h.2,point,coordinate_value,R]
  have hprod (v : Fin 6 → ℕ) : scalarProduct (chart j) z v =
      ∏ i, (![R*a,R*b,R*c,R,d,e] : Fin 6 → ℝ) i ^ v i := by
    change (∏ i, ((chart j).factor i).value z ^ v i) = _
    exact Finset.prod_congr rfl (fun i _ => congrArg (· ^ v i) (congrFun hfactors i))
  have hrep : LaurentSection.Represents (chart j) ![a,b,c,d,e] z := by
    constructor
    · intro i
      fin_cases i <;> rw [hprod] <;> norm_num [chart,Fin.prod_univ_succ] <;> positivity
    · intro i
      fin_cases i <;> rw [hprod,hprod] <;> norm_num [chart,Fin.prod_univ_succ] <;> ring
  have hclear : 0 < scalarProduct (chart j) z clearing := by
    rw [hprod]
    norm_num [clearing,Fin.prod_univ_succ]
    positivity
  have hz (i : Fin 5) : 0 ≤ z i := by
    fin_cases i
    · exact hw 0
    · exact hw 1
    · exact hw 2
    · exact hd
    · exact he
  have base := test_sign j false (checks j false) z hz
  have pair := test_sign j true (checks j true) z hz
  simp only [testExpr,Bool.false_eq_true,if_false,Expr.value,constant_value,Int.cast_one,expr] at base
  simp only [testExpr,if_true,expr] at pair
  rw [LaurentSection.cleared_value _ _ _ _ _ hrep (term_bound j false)] at base
  rw [LaurentSection.cleared_value _ _ _ _ _ hrep (term_bound j true)] at pair
  refine ⟨(mul_pos_iff_of_pos_left hclear).mp ?_,(mul_nonneg_iff_of_pos_left hclear).mp pair⟩
  change 0 ≤ scalarProduct (chart j) z clearing * q 0 a b c d e + -1 at base
  linarith only [base]

/-- The positive constant and the absence of a positive interior minimum. -/
theorem vertex_bound (checks : ∀ (j : Fin 4) (b : Bool), checked j b = true)
    (j : Fin 4) (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) {a b c d e : ℝ}
    (hp : ProjectiveSection.Represents (principal j) ![a,b,c] w) (ha : a ≤ 1)
    (hd : 0 ≤ d) (he : 0 ≤ e) : 0 < q 0 a b c d e ∧ (0 ≤ q 2 a b c d e → 0 ≤ q 1 a b c d e) := by
  obtain ⟨h₀,hr⟩ := real_bound checks j w hw hp hd he
  refine ⟨h₀,fun h₂ => ?_⟩
  have hg : 0 < 1-a+a^2 := by nlinarith only [sq_nonneg (a-1/2)]
  have h := sub_nonneg.mpr ha
  have hpos : 0 ≤ 2*a^2*(1-a)*d*e*(d-e)^2 := by positivity
  have hterm : 0 ≤ (d+e+d*e)*q 2 a b c d e := by positivity
  apply (mul_nonneg_iff_of_pos_left hg).mp
  rw [residual_value] at hr
  linarith only [hr,hpos,hterm]

end OMA.MDO4.Row2Vertex
