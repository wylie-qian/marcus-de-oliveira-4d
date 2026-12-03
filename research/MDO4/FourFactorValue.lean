import MDO4.FourAxisFactors
import MDO4.GaleFastSectionDecode
import MDO4.FiveChamberCoordinates

/-! Interpret the formula-generated four-axis tables over any commutative ring. -/
namespace OMA.MDO4.FourFactorValue

open scoped BigOperators Matrix
open FiveChamberCertificate (constant coordinate constant_value coordinate_value)
open FiveChamberCoordinates (power power_value)
open SectionExpression (Expr)

private abbrev Expr4 := Expr 4

section Arithmetic

local instance : Add Expr4 := ⟨Expr.add⟩
local instance : Mul Expr4 := ⟨Expr.mul⟩
local instance : Neg Expr4 := ⟨Expr.neg⟩
local instance : Sub Expr4 := ⟨fun a b => a + -b⟩
local instance : Pow Expr4 ℕ := ⟨power⟩
local instance (n : ℕ) : OfNat Expr4 n := ⟨constant n⟩

variable {R : Type*} [CommRing R]

@[simp] private theorem eval_add (x : Fin 4 → R) (a b : Expr4) :
    (a+b).value x = a.value x+b.value x := rfl

@[simp] private theorem eval_mul (x : Fin 4 → R) (a b : Expr4) :
    (a*b).value x = a.value x*b.value x := rfl

@[simp] private theorem eval_sub (x : Fin 4 → R) (a b : Expr4) :
    (a-b).value x = a.value x-b.value x := by
  change a.value x + -(b.value x) = _
  rw [sub_eq_add_neg]

@[simp] private theorem eval_pow (x : Fin 4 → R) (a : Expr4) (n : ℕ) :
    (a^n).value x = a.value x^n := power_value a n x

private theorem eval_nat (x : Fin 4 → R) (n : ℕ) :
    (OfNat.ofNat n : Expr4).value x = (n : R) := by
  change (constant (n : ℤ) : Expr4).value x = _
  simp [constant_value]

@[simp] private theorem eval_one (x : Fin 4 → R) : (1 : Expr4).value x = 1 := by
  simpa using eval_nat x 1

@[simp] private theorem eval_two (x : Fin 4 → R) : (2 : Expr4).value x = 2 := by
  simpa using eval_nat x 2

@[simp] private theorem eval_three (x : Fin 4 → R) : (3 : Expr4).value x = 3 := by
  simpa using eval_nat x 3

private def principalTriple (a b c : Expr4) : Expr4 := 1-a*b-a*c-b*c+2*a*b*c
private def principalSingletonPair (a b c : Expr4) : Expr4 := a^2*c+(1+a)*(1+b+c)-a*b*c
private def principalTwoPairs (a c d : Expr4) : Expr4 := (a^2+a+1)*(c+d)+1+a+(1+a-2*a^2)*c*d
private def twoSingletonsPair (b c d : Expr4) : Expr4 := (1+b)*(1+c)+d-b*c*d

private def threePrincipalsSingleton (a b c d : Expr4) : Expr4 :=
  let s := a+b+c
  let t := a*b+a*c+b*c
  let u := a*b*c
  (1+a)*(1+b)*(1+c)*(principalTriple a b c+d*(3-2*t+3*u)) +
    d^2*(s*(3-t+u)+3+2*t-t^2+3*u)+d^3*(1+s+t)

private def twoPrincipalsTwoPairs (a b c d : Expr4) : Expr4 :=
  (1-a*b)*principalTwoPairs a c d+a*b*a*((1+a)*(c+d)-2*(a-1)*c*d)

private def shiftedSingletons (a b c d : Expr4) : Expr4 :=
  let t := twoSingletonsPair b c d
  ((1+b)*(1+c)+d)*twoSingletonsPair b (c+a) d +
    a*(c*t+d*(c*(b-c)+b+1+d*(1+(b-1)*c))+a*d*t)

private def singletonTwoPairs (a b c d : Expr4) : Expr4 :=
  let u := 1+a-a*c
  let t := (a^2+a+1)*c+a+1
  let l := a*(a-1)*c*(c-1)+2*c+a^2+2*a+2
  (1+c)*principalTwoPairs a c d+b*((1+c)*u+t+d*l)+b^2*(1+d)*u

private def signedExpr (t : Fin 14) (a b c d : Expr4) : Expr4 :=
  ![threePrincipalsSingleton a b c d,
    (1+c+d)*principalTriple a b c+c*d*(1+c)*(1-a*b),
    b*(a^2*d+a*d+(1+a+d)*(1-a*b)) +
      (1+c-a*b)*(principalSingletonPair a c d+b*c*(1+a)) +
      b*(a^2*d*(1+a)+a*c+c*(1+d)),
    twoPrincipalsTwoPairs a b c d,
    shiftedSingletons a b c d,
    principalSingletonPair a b d+c*(1+a)*(1+b+d),
    twoSingletonsPair b c d+a*((1+b)*(1+c)+d),
    (1+b)*principalSingletonPair a b d+c*((1+a+b)*(1+d)+a*b+d*((a-b)^2+a*b)),
    principalSingletonPair a b d,
    singletonTwoPairs a b c d,
    (let p := (1+c)*(1+d)
     p*((1+2*b)*principalTwoPairs a c d+b*a*c*d*(a+2)) +
       b^2*(p*((1+a)*p+2*a*c*d)+a^2*(c^2+c*d+d^2+c+d))),
    twoSingletonsPair b c d+a*((1+b)*(1+c)+d),
    (1+a+c)*twoSingletonsPair a b d+a*(1+a)*c*d,
    twoSingletonsPair a b c] t

private def positiveExpr (t : Fin 14) (a b c d : Expr4) : Expr4 :=
  ![1, (1+a)*(1+b)*(1+d), 1+c+d, (1+b)*(1+c)*(1+d), (1+b)*(1+c),
    (1+b)*(1+c)^2*(1+b+d), (1+b)*(1+c)*((1+b)*(1+c)+d), b+(1+c)*(1+d),
    (1+b)*(1+c)^2*(1+b+d), (1+b)*(1+d), 1, (1+a)^2*(1+b)*(1+c)*((1+b)*(1+c)+d),
    (1+b)*((1+a)*(1+b)+c*(1+b+d)+d), (1+a)*(1+b)*(1+d)^2*((1+a)*(1+b)+c)] t

private def factoredExpr (t : Fin 14) : Expr4 :=
  let a := coordinate 0
  let b := coordinate 1
  let c := coordinate 2
  let d := coordinate 3
  positiveExpr t a b c d * signedExpr t a b c d

private theorem factoredExpr_value (t : Fin 14) (x : Fin 4 → R) :
    (factoredExpr t).value x = FourAxisFactors.factoredPolynomial t (x 0) (x 1) (x 2) (x 3) := by
  fin_cases t <;> simp [factoredExpr,positiveExpr,signedExpr,threePrincipalsSingleton,
    twoPrincipalsTwoPairs,shiftedSingletons,singletonTwoPairs,principalTriple,
    principalSingletonPair,principalTwoPairs,twoSingletonsPair,coordinate_value] <;>
    unfold_four_axis_factors

end Arithmetic

/-- Encode a symbolic four-axis factor at the balanced radix point. -/
def sectionRadix (t : Fin 14) : ℤ :=
  let x := GaleSectionValue.point 4
  FourAxisFactors.factoredPolynomial t (x 0) (x 1) (x 2) (x 3)

private def decoded (t : Fin 14) : Expr4 := .table (GaleFastSectionDecode.fromRadix 4 (sectionRadix t))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem checked (t : Fin 14) : SectionExpression.check 3 (decoded t) (factoredExpr t) = true := by
  fin_cases t <;> decide +kernel

/-- The exact radix decoder preserves the value of the symbolic factor over any commutative ring. -/
theorem value_of_decoded {R : Type*} [CommRing R] (t : Fin 14) (x : Fin 4 → R) :
    SectionPolynomial.value x (GaleFastSectionDecode.fromRadix 4 (sectionRadix t)) =
      FourAxisFactors.factoredPolynomial t (x 0) (x 1) (x 2) (x 3) :=
  (SectionExpression.value_eq_of_check 3 _ _ (checked t) x).trans (factoredExpr_value t x)

end OMA.MDO4.FourFactorValue
