import MDO4.SixChamberTriangleFactors

/-! The central crossed-coordinate quadratic has two paired discriminant factors. -/

namespace OMA.MDO4.PairedSingletonQuadratic

open Matrix
open SixChamberTriangleDomain (size discriminant)
open SixChamberTriangleFactors (terms)
open SectionExpression (Expr)
open SectionPolynomial (value)
open FiveChamberCertificate (constant coordinate sub constant_value coordinate_value sub_value)
open FiveChamberCoordinates (power power_value)

def linearHalf (a b c : ℝ) : ℝ := (a-b-c)*(a+b+1)+2*b*(b+1)

def pairedFactor (a b c F : ℝ) : ℝ :=
  ((a-b-c)*F+c*(a+b+1))^2-4*b*c*F*(F-b-1)

def mixed (a b c D F : ℝ) : ℝ :=
  let G := size a b c
  discriminant a b c*D*F+(b*linearHalf a c b+2*G)*F+(c*linearHalf a b c+2*G)*D+
    a*b*c*(a-b-c)-(b*c+2)*(1+b)*(1+c)-2*a*(1+b+c)

def midpoint (a b c D e F : ℝ) : ℝ :=
  2*size a b c*(D+b)*(F+c)+e*mixed a b c D F

local infixl:65 " +ₑ " => Expr.add
local infixl:65 " -ₑ " => sub
local infixl:70 " *ₑ " => Expr.mul
local postfix:80 " ²ₑ" => fun z => power z 2

private def factorExpr (a b c F : Expr 6) : Expr 6 :=
  ((a -ₑ b -ₑ c) *ₑ F +ₑ c *ₑ (a +ₑ b +ₑ constant 1)) ²ₑ -ₑ
    constant 4 *ₑ b *ₑ c *ₑ F *ₑ (F -ₑ b -ₑ constant 1)

private def linearExpr (a b c : Expr 6) : Expr 6 :=
  (a -ₑ b -ₑ c) *ₑ (a +ₑ b +ₑ constant 1) +ₑ constant 2 *ₑ b *ₑ (b +ₑ constant 1)

private def sizeExpr (a b c : Expr 6) : Expr 6 :=
  constant 1 +ₑ a +ₑ b +ₑ c +ₑ a *ₑ b +ₑ a *ₑ c +ₑ b *ₑ c

private def mixedExpr (a b c D F : Expr 6) : Expr 6 :=
  let G := sizeExpr a b c
  let H := a ²ₑ +ₑ b ²ₑ +ₑ c ²ₑ -ₑ constant 2 *ₑ (a *ₑ b +ₑ a *ₑ c +ₑ b *ₑ c)
  H *ₑ D *ₑ F +ₑ (b *ₑ linearExpr a c b +ₑ constant 2 *ₑ G) *ₑ F +ₑ
    (c *ₑ linearExpr a b c +ₑ constant 2 *ₑ G) *ₑ D +ₑ
    a *ₑ b *ₑ c *ₑ (a -ₑ b -ₑ c) -ₑ (b *ₑ c +ₑ constant 2) *ₑ
      (constant 1 +ₑ b) *ₑ (constant 1 +ₑ c) -ₑ constant 2 *ₑ a *ₑ (constant 1 +ₑ b +ₑ c)

private def baseExpr : Expr 6 := sizeExpr (coordinate 0) (coordinate 1) (coordinate 2)

private def leftExpr : Expr 6 := constant 4 *ₑ baseExpr *ₑ .table terms

private def rightExpr : Expr 6 :=
  let a := coordinate 0
  let b := coordinate 1
  let c := coordinate 2
  let D := coordinate 3 +ₑ constant 1
  let e := coordinate 4
  let F := coordinate 5 +ₑ constant 1
  let W := constant 2 *ₑ baseExpr *ₑ (D +ₑ b) *ₑ (F +ₑ c) +ₑ e *ₑ mixedExpr a b c D F
  W ²ₑ -ₑ e ²ₑ *ₑ factorExpr a b c F *ₑ factorExpr a c b D

set_option maxRecDepth 70000 in
set_option maxHeartbeats 120000000 in
set_option Elab.async false in
private theorem checked : SectionExpression.check 4 leftExpr rightExpr = true := by decide +kernel

/-- The exact section polynomial is a difference of the squared midpoint and the paired product. -/
theorem square_identity (a b c d e f : ℝ) :
    4*size a b c*value ![a,b,c,d,e,f] terms =
      (midpoint a b c (d+1) e (f+1))^2-e^2*pairedFactor a b c (f+1)*pairedFactor a c b (d+1) := by
  have h := SectionExpression.value_eq_of_check 4 _ _ checked (![a,b,c,d,e,f] : Fin 6 → ℝ)
  simpa only [leftExpr,rightExpr,baseExpr,factorExpr,sizeExpr,linearExpr,mixedExpr,Expr.value,
    sub_value,power_value,constant_value,coordinate_value,Int.cast_ofNat,Int.cast_one,Matrix.cons_val,
    size,discriminant,linearHalf,pairedFactor,midpoint,mixed] using h

/-- A completed square locates the paired factor's positive boundary. -/
theorem completed (a b c F : ℝ) :
    (-(discriminant a b c)*F-c*linearHalf a b c)^2 =
      4*c^2*(a*b*size a b c)+discriminant a b c*pairedFactor a b c F := by
  unfold size discriminant linearHalf pairedFactor
  ring

end OMA.MDO4.PairedSingletonQuadratic
