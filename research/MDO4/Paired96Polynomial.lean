import MDO4.Paired96Matching
import MDO4.FiveChamberCoordinates
import MDO4.GaleFastSectionDecode

/-! The fixed paired discriminant in the six ordinary coefficients. -/
namespace OMA.MDO4.Paired96Polynomial

open Matrix SectionExpression
open FiveChamberCertificate (constant coordinate sub constant_value coordinate_value sub_value)
open FiveChamberCoordinates (power power_value)
open Paired96Matching (K P delta)
open SectionPolynomial (Term value)

private def expression : Expr 6 :=
  let o := constant 1
  let a := coordinate 0
  let b := coordinate 1
  let c := coordinate 2
  let d := coordinate 3
  let e := coordinate 4
  let f := coordinate 5
  let k := Expr.add (.add (.add (.add (.add (.add o d) e) f) (.mul d e)) (.mul d f)) (.mul e f)
  let p := Expr.add (.add (.add (sub (.add k (.mul (.mul (.add o a) (.add o b)) (.add o c))) o)
    (.mul a d)) (.mul b f)) (.mul c e)
  let A := sub (.mul k (.add (.add (.add (.add (.add k (.mul a b)) a) b) (.mul a d)) (.mul b f)))
    (.mul p (.add (.add o d) f))
  let B := Expr.mul (.add (.add (.add (.add (.mul a d) (.mul d e)) (.mul d f)) d) (.mul e f))
    (.add (.add (.add (.add (.mul b f) (.mul d e)) (.mul d f)) (.mul e f)) f)
  let C := Expr.mul (.add (.mul (.add o a) (.add o b)) e) (sub e c)
  sub (power (sub (sub A B) C) 2) (.mul (.mul (constant 4) B) C)

private theorem expr_value {R : Type*} [CommRing R] (x : Fin 6 → R) :
    expression.value x = delta (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  simp [expression,Expr.value,constant_value,coordinate_value,sub_value,power_value,delta,K,P]

private def packed : ℤ := expression.value (GaleSectionValue.point 6)

/-- The fixed paired factor in sparse monomial form. -/
def pairedTerms : List (Term 6) := GaleFastSectionDecode.fromRadix 6 packed

set_option maxRecDepth 65000 in
set_option maxHeartbeats 70000000 in
private theorem integer_identity : checkMixedSlices ![4,4,4,4,4,4] 18 (.table pairedTerms) expression = true := by
  decide +kernel

theorem paired_value {R : Type*} [CommRing R] (x : Fin 6 → R) :
    value x pairedTerms = delta (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  have h := value_eq_of_checkMixedSlices _ _ _ _ integer_identity x
  exact h.trans (expr_value x)

private def scaleTerm {s : ℕ} (n : ℤ) (t : Term s) : Term s := ⟨n*t.coefficient,t.powers⟩

private theorem value_scale {s : ℕ} {R : Type*} [CommRing R] (n : ℤ) (x : Fin s → R) (l : List (Term s)) :
    value x (l.map (scaleTerm n)) = (n : R)*value x l := by
  induction l with
  | nil => simp [value]
  | cons t l ih => simp only [List.map_cons,value,ih,scaleTerm,Int.cast_mul,mul_add,mul_assoc]

private theorem value_append {s : ℕ} {R : Type*} [CommRing R] (x : Fin s → R) (l r : List (Term s)) :
    value x (l++r) = value x l+value x r := by
  induction l with
  | nil => simp [value]
  | cons t l ih => simp only [List.cons_append,value,ih,add_assoc]

/-- The comparison between the signed factor and the fixed paired discriminant. -/
def marginTerms : List (Term 6) :=
  ((SixSectionData.terms 96).map (scaleTerm 4))++(pairedTerms.map (scaleTerm (-1)))

theorem margin_value (x : Fin 6 → ℝ) : value x marginTerms = 4*value x (SixSectionData.terms 96)-
    delta (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  simp [marginTerms,value_append,value_scale,paired_value,sub_eq_add_neg]

def degrees : Fin 6 → ℕ := ![3,3,3,2,2,2]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 45000000 in
theorem fits : ∀ t ∈ marginTerms, ∀ i, t.powers i ≤ degrees i := by decide +kernel

end OMA.MDO4.Paired96Polynomial
