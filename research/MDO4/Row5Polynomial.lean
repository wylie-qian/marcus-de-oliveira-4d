import MDO4.FiveChamberCoordinates
import MDO4.SixSectionData

/-! Collect the shared-singleton section by the degree of its singleton coefficient. -/
namespace OMA.MDO4.Row5Polynomial

section Formulas

variable {R : Type*} [Add R] [Sub R] [Mul R] [Pow R ℕ]
  [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4] [OfNat R 6]

def pairSum (a b c : R) : R := a*b+a*c+b*c
def principal (a b c : R) : R := 1-pairSum a b c+2*a*b*c
def slack (a b c : R) : R := 1-a*(b+c)
def cost (a b c d f : R) : R := slack a b c*(d+f)-a*d*f

def side (a b c : R) : R := a^2*(1-b)*(1-c)+2*(a-a*b*c)

def center0 (a b c : R) : R :=
  let s := a+c
  let p := a*c
  let w := a^2+c^2
  4*(1-b*s)+(4*s-2*b*w-p*s)+(2*w-p*(1+p))+(p+s+1)*a*b*c

def top0 (a b c : R) : R := a^2+c^2+a+c+principal a b c-a*b*c

def rest0 (a b c e f : R) : R :=
  let P := principal a b c
  let u := a*b*c
  let A := 2*P+side a b c
  let C := 2*P+side c b a
  (1+b)*((1+a)*(1+c)*P+(1+a)*C*e+(1+c)*A*f+
    (1+a)*(P+(1+c)*(c-u))*e^2+(1+c)*(P+(1+a)*(a-u))*f^2+
    center0 a b c*e*f+(A+c*(1+c)*(2+a-a*b))*e^2*f+(C+a*(1+a)*(2+c-b*c))*e*f^2)

def q0 (a b c e f : R) : R := rest0 a b c e f+(1+b)*top0 a b c*e^2*f^2

def side1 (a b c : R) : R := 2*a^2-a^2*(b+c)+a*b*c-2*pairSum a b c+3*a+4
def center1 (a b c : R) : R :=
  2*(a^2+c^2)+3*(a+c)+6-b*(a^2+c^2+2*(a+c))

def base1 (a b c e : R) : R :=
  (1+a)*((1+c)*(3-2*pairSum a b c+3*a*b*c)+e*side1 c b a+e^2*(c^2+1))

def middle1 (a b c e : R) : R := (1+c)*side1 a b c+e*center1 a b c+e^2*(c^2-c+2)

def lead1 (a c e : R) : R := (1-(a+c))*e^2+(a^2-a+2)*e+(a^2+1)*(1+c)

def q1 (a b c e f : R) : R := (1+b)*(base1 a b c e+f*middle1 a b c e+f^2*lead1 a c e)

def head (a b c : R) : R := 1+a+b+c+a*b+b*c
def crossed (a c e f : R) : R := (e-a)*(f-c)
def q3 (a b c e f : R) : R := head a b c+crossed a c e f

def base2 (a b c : R) : R :=
  let S := pairSum a b c
  let u := a*b*c
  (a+b+c)*(2-S+u)+2+S-S^2+3*u

def side2 (a b c : R) : R := (1+b)*(1+c)+a^2*(1+b+c)
def center2 (a b c : R) : R := 1+b-(a+c)-pairSum a b c

def q2 (a b c e f : R) : R :=
  (1+e)*(1+f)*q3 a b c e f+base2 a b c+side2 c b a*e+side2 a b c*f+center2 a b c*e*f

def value (a b c d e f : R) : R :=
  q0 a b c e f+d*q1 a b c e f+d^2*q2 a b c e f+d^3*q3 a b c e f

end Formulas

open SectionExpression (Expr)
open FiveChamberCertificate (constant coordinate constant_value coordinate_value)
open FiveChamberCoordinates (power power_value)

section Certificate

private abbrev SixExpr := Expr 6

local instance : Add SixExpr := ⟨Expr.add⟩
local instance : Mul SixExpr := ⟨Expr.mul⟩
local instance : Sub SixExpr := ⟨fun a b => .add a (.neg b)⟩
local instance : Pow SixExpr ℕ := ⟨power⟩
local instance (n : ℕ) : OfNat SixExpr n := ⟨constant n⟩

variable {R : Type*} [CommRing R]

@[simp] private theorem eval_add (x : Fin 6 → R) (a b : SixExpr) :
    (a+b).value x = a.value x+b.value x := rfl

@[simp] private theorem eval_mul (x : Fin 6 → R) (a b : SixExpr) :
    (a*b).value x = a.value x*b.value x := rfl

@[simp] private theorem eval_sub (x : Fin 6 → R) (a b : SixExpr) :
    (a-b).value x = a.value x-b.value x := by
  change a.value x + -(b.value x) = _
  rw [sub_eq_add_neg]

@[simp] private theorem eval_pow (x : Fin 6 → R) (a : SixExpr) (n : ℕ) :
    (a^n).value x = a.value x^n := power_value a n x

private theorem eval_nat (x : Fin 6 → R) (n : ℕ) :
    (OfNat.ofNat n : SixExpr).value x = (n : R) := by
  change (constant (n : ℤ) : SixExpr).value x = _
  simp [constant_value]

@[simp] private theorem eval_one (x : Fin 6 → R) : (1 : SixExpr).value x = 1 := by simpa using eval_nat x 1
@[simp] private theorem eval_two (x : Fin 6 → R) : (2 : SixExpr).value x = 2 := by simpa using eval_nat x 2
@[simp] private theorem eval_three (x : Fin 6 → R) : (3 : SixExpr).value x = 3 := by simpa using eval_nat x 3
@[simp] private theorem eval_four (x : Fin 6 → R) : (4 : SixExpr).value x = 4 := by simpa using eval_nat x 4
@[simp] private theorem eval_six (x : Fin 6 → R) : (6 : SixExpr).value x = 6 := by simpa using eval_nat x 6

private def formula : SixExpr := value (coordinate 0) (coordinate 1) (coordinate 2)
  (coordinate 3) (coordinate 4) (coordinate 5)

private def exchanged : SixExpr := value (coordinate 2) (coordinate 1) (coordinate 0)
  (coordinate 3) (coordinate 5) (coordinate 4)

private theorem formula_value (x : Fin 6 → R) :
    formula.value x = value (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  simp [formula,value,q0,q1,q2,q3,rest0,top0,center0,base1,middle1,lead1,side1,center1,
    base2,side2,center2,head,crossed,pairSum,principal,side]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem checked : SectionExpression.check 3 (.table (SixSectionData.terms 5)) formula = true := by
  decide +kernel

/-- The exact cubic decomposition agrees with the original ordered section table. -/
theorem value_eq (x : Fin 6 → R) : SectionPolynomial.value x (SixSectionData.terms 5) =
    value (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  (SectionExpression.value_eq_of_check 3 _ _ checked x).trans (formula_value x)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- The checked polynomial has the exchange symmetry of the two shared costs. -/
theorem exchange (x : Fin 6 → R) :
    value (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) =
      value (x 2) (x 1) (x 0) (x 3) (x 5) (x 4) := by
  have h := SectionExpression.value_eq_of_check 3 formula exchanged (by decide +kernel) x
  rw [formula_value] at h
  simpa [exchanged,value,q0,q1,q2,q3,rest0,top0,center0,base1,middle1,lead1,side1,center1,
    base2,side2,center2,head,crossed,pairSum,principal,side] using h

end Certificate

end OMA.MDO4.Row5Polynomial
