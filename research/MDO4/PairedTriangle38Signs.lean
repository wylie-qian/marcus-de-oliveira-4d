import MDO4.LaurentFastValue
import MDO4.TwoPrincipalTriangleParameters

/-! Two paired discriminants and two matrix costs repair the triangle section by degree. -/
namespace OMA.MDO4.PairedTriangle38Signs

open Matrix
open LaurentSection (scalarProduct)
open SectionExpression (Expr)
open SectionPolynomial (Term value)
open TwoPrincipalTriangleParameters (Coordinates Parameters input nonneg replaceV_zero triangle_rep)
open TwoPrincipalTriangleCertificate (terms triangle)
open FiveChamberCertificate (constant coordinate constant_value coordinate_value sub)

noncomputable section

def phi (a b c e : ℝ) : ℝ :=
  (a*(e-b)+b*(c+e+1)-c*e)^2-4*a*b*(e-b)*(c+e+1)

def dcf (a b c e : ℝ) : ℝ := (1-a*b)*(c+e)-a*c*e

private def decode (n : ℕ) : Term 6 := ⟨((n%64 : ℕ) : ℤ)-32,fun i => (n/64)/(4^i.val)%4⟩

private def first : List (Term 6) := [
  72737,73055,135714,135780,135842,136740,136804,137249,137567,137762,138527,151900,
  151964,152100,152164,152860,153124,153884,168098,168284,168482,169052,169244,170018].map decode

private def second : List (Term 6) := [
  11297,11615,24737,24994,25249,25762,26018,26657,26785,26975,27743,74273,
  74338,74401,75298,75362,76321,90274,90460,90658,91230,91298,91422,91682,
  92254,92446,106657,106846,107041,107614,107806,108577,155809,155998,156193,156766,
  156958,157729].map decode

private def sq (a : Expr 6) : Expr 6 := .mul a a

private def phiExpr (a b c e : Expr 6) : Expr 6 :=
  let t := .add (.add c e) (constant 1)
  let u := sub e b
  sub (sq (sub (.add (.mul a u) (.mul b t)) (.mul c e)))
    (.mul (.mul (.mul (constant 4) a) b) (.mul u t))

private def dcfExpr (a b c e : Expr 6) : Expr 6 :=
  sub (.mul (sub (constant 1) (.mul a b)) (.add c e)) (.mul (.mul a c) e)

private def correction1 : Expr 6 :=
  let a := coordinate 0
  let b := coordinate 1
  let c := coordinate 2
  let d := coordinate 3
  let e := coordinate 4
  let f := coordinate 5
  .mul d (.add (.mul (.mul (constant 2) (sq f)) (phiExpr a b c e))
    (.mul (.mul (sq c) f) (dcfExpr b a c f)))

private def correction2 : Expr 6 :=
  let a := coordinate 0
  let b := coordinate 1
  let c := coordinate 2
  let d := coordinate 3
  let e := coordinate 4
  let f := coordinate 5
  .mul (sq d) (.add (.add (.mul f (phiExpr a b c e)) (.mul e (phiExpr b a c f)))
    (.mul (sq c) (dcfExpr a b c e)))

set_option maxRecDepth 20000 in
private theorem first_eq (x : Coordinates) :
    value x first = x 3*(2*(x 5)^2*phi (x 0) (x 1) (x 2) (x 4)+
      (x 2)^2*x 5*dcf (x 1) (x 0) (x 2) (x 5)) := by
  have h := SectionExpression.value_eq_of_check 3 (.table first) correction1 (by decide +kernel) x
  simpa [correction1,phiExpr,dcfExpr,sq,phi,dcf,FiveChamberCertificate.sub,Expr.value,pow_two,
    constant_value,coordinate_value,sub_eq_add_neg,mul_assoc] using h

set_option maxRecDepth 20000 in
private theorem second_eq (x : Coordinates) :
    value x second = (x 3)^2*(x 5*phi (x 0) (x 1) (x 2) (x 4)+
      x 4*phi (x 1) (x 0) (x 2) (x 5)+(x 2)^2*dcf (x 0) (x 1) (x 2) (x 4)) := by
  have h := SectionExpression.value_eq_of_check 3 (.table second) correction2 (by decide +kernel) x
  simpa [correction2,phiExpr,dcfExpr,sq,phi,dcf,FiveChamberCertificate.sub,Expr.value,pow_two,
    constant_value,coordinate_value,sub_eq_add_neg,mul_assoc] using h

private def part (j : ℕ) : List (Term 6) := CrossedScalePolynomial.slice {3} terms j

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem split (x : Coordinates) : value x terms = value x (part 0)+value x (part 1)+value x (part 2) := by
  exact SectionExpression.value_eq_of_check 3 (.table terms)
    (.add (.add (.table (part 0)) (.table (part 1))) (.table (part 2))) (by decide +kernel) x

private def scaleTerms (k : ℤ) (p : List (Term 6)) : List (Term 6) :=
  p.map (fun t => ⟨k*t.coefficient,t.powers⟩)

private theorem value_scaleTerms (x : Coordinates) (k : ℤ) (p : List (Term 6)) :
    value x (scaleTerms k p) = (k : ℝ)*value x p := by
  induction p with
  | nil => simp [scaleTerms,value]
  | cons t p ih =>
      simp only [scaleTerms,List.map_cons,value,Int.cast_mul] at ih ⊢
      rw [ih]
      ring

private theorem value_append (x : Coordinates) (p q : List (Term 6)) :
    value x (p++q) = value x p+value x q := by
  induction p with
  | nil => simp [value]
  | cons a p ih => simp [value,ih,add_assoc]

private def residual : Fin 3 → List (Term 6) :=
  ![part 0,scaleTerms 2 (part 1) ++ scaleTerms (-1) first,part 2 ++ scaleTerms (-1) second]

private def width (j : Fin 3) : Fin 8 → ℕ := ![4,0,6,if j=1 then 4 else 3,0,0,0,0]
private def anchor (j : Fin 3) : ℤ := if j=0 then 1 else 0

private def cleared (j : Fin 3) : Expr 6 :=
  .add (LaurentSection.cleared (triangle 0) (width j) (residual j)) (.neg (constant (anchor j)))

private def packedValue (j : Fin 3) (x : Fin 6 → ℤ) : ℤ :=
  LaurentFastValue.evaluate (triangle 0) (width j) (residual j) x - anchor j

private theorem packedValue_eq (j : Fin 3) (x : Fin 6 → ℤ) : packedValue j x = (cleared j).value x := by
  simp [packedValue,cleared,LaurentFastValue.evaluate_eq,Expr.value,sub_eq_add_neg]

private def box : Fin 6 → ℕ := ![9,6,4,2,2,2]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem exponents (j : Fin 3) : ∀ t ∈ residual j, LaurentSection.termBound (triangle 0) (width j) t := by
  fin_cases j
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked (j : Fin 3) :
    SectionExpression.checkNonnegativeAtWith box 40 (cleared j) (packedValue j) = true := by
  fin_cases j
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem anchor_le (z : Parameters) (j : Fin 3) : (anchor j : ℝ) ≤
    scalarProduct (triangle 0) z.val (width j) * value (input z.val) (residual j) := by
  have hz := triangle_rep 0 z.val (nonneg z)
  rw [replaceV_zero] at hz
  have hh := LaurentSection.cleared_value (triangle 0) (width j) (residual j) (input z.val) z.val hz (exponents j)
  have hp := SectionExpression.nonneg_of_checkNonnegativeAtWith box 40 (cleared j) (packedValue j)
    (packedValue_eq j) (checked j) z.val (nonneg z)
  simp only [cleared,Expr.value,constant_value,hh] at hp
  linarith only [hp]

private theorem width_pos (z : Parameters) (j : Fin 3) : 0 < scalarProduct (triangle 0) z.val (width j) := by
  have h0 := nonneg z 0
  have h1 := nonneg z 1
  have h2 := nonneg z 2
  have h₀ : 0 < ((triangle 0).factor 0).value z.val := by
    change 0 < (TwoPrincipalTriangleCertificate.semiaxis).value z.val
    simp only [TwoPrincipalTriangleCertificate.semiaxis,Expr.value,constant_value,coordinate_value,Int.cast_one]
    positivity
  have h₁ : 0 < ((triangle 0).factor 2).value z.val := by
    change 0 < (TwoPrincipalTriangleCertificate.productDen).value z.val
    simp only [TwoPrincipalTriangleCertificate.productDen,Expr.value,constant_value,coordinate_value,Int.cast_one]
    positivity
  have h₂ : 0 < ((triangle 0).factor 3).value z.val := by
    change 0 < (TwoPrincipalTriangleCertificate.vSum 0).value z.val
    simp only [TwoPrincipalTriangleCertificate.vSum,TwoPrincipalTriangleCertificate.vNum,
      TwoPrincipalTriangleCertificate.vDen,if_neg (by decide : (0 : Fin 3) ≠ 1),
      if_neg (by decide : (0 : Fin 3) ≠ 2),Expr.value,constant_value,coordinate_value,Int.cast_one]
    positivity
  unfold scalarProduct
  apply Finset.prod_pos
  intro i _
  fin_cases i
  · exact pow_pos h₀ _
  · change 0 < _^0
    simp
  · exact pow_pos h₁ _
  · exact pow_pos h₂ _
  · change 0 < _^0
    simp
  · change 0 < _^0
    simp
  · change 0 < _^0
    simp
  · change 0 < _^0
    simp

/-- The section factor is positive in a triangle of square roots under the paired and cost bounds. -/
theorem value_pos (z : Parameters) (x : Coordinates) (hx : input z.val = x)
    (hp : 0 ≤ phi (x 0) (x 1) (x 2) (x 4)) (hq : 0 ≤ phi (x 1) (x 0) (x 2) (x 5))
    (he : 0 ≤ dcf (x 0) (x 1) (x 2) (x 4)) (hf : 0 ≤ dcf (x 1) (x 0) (x 2) (x 5)) :
    0 < value x terms := by
  have hx₀ (i : Fin 6) : 0 ≤ x i := by
    rw [← hx]
    exact (TwoPrincipalTriangleParameters.input_pos z i).le
  have h3 := hx₀ 3
  have h4 := hx₀ 4
  have h5 := hx₀ 5
  have h0 := anchor_le z 0
  have h1 := anchor_le z 1
  have h2 := anchor_le z 2
  rw [hx] at h0 h1 h2
  norm_num [anchor] at h0 h1 h2
  have hA : 0 < value x (part 0) := by
    change 1 ≤ scalarProduct (triangle 0) z.val (width 0) * value x (part 0) at h0
    exact pos_of_mul_pos_right (zero_lt_one.trans_le h0) (width_pos z 0).le
  have hB : 0 ≤ value x (part 1) := by
    change 0 ≤ scalarProduct (triangle 0) z.val (width 1) *
      value x (scaleTerms 2 (part 1) ++ scaleTerms (-1) first) at h1
    have hm := nonneg_of_mul_nonneg_right h1 (width_pos z 1)
    rw [value_append,value_scaleTerms,value_scaleTerms,first_eq] at hm
    have hn : 0 ≤ x 3*(2*(x 5)^2*phi (x 0) (x 1) (x 2) (x 4)+
        (x 2)^2*x 5*dcf (x 1) (x 0) (x 2) (x 5)) := by positivity
    push_cast at hm
    linarith only [hm,hn]
  have hC : 0 ≤ value x (part 2) := by
    change 0 ≤ scalarProduct (triangle 0) z.val (width 2) *
      value x (part 2 ++ scaleTerms (-1) second) at h2
    have hm := nonneg_of_mul_nonneg_right h2 (width_pos z 2)
    rw [value_append,value_scaleTerms,second_eq] at hm
    have hn : 0 ≤ (x 3)^2*(x 5*phi (x 0) (x 1) (x 2) (x 4)+
        x 4*phi (x 1) (x 0) (x 2) (x 5)+(x 2)^2*dcf (x 0) (x 1) (x 2) (x 4)) := by positivity
    push_cast at hm
    linarith only [hm,hn]
  rw [split]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hA hB) hC

end

end OMA.MDO4.PairedTriangle38Signs
