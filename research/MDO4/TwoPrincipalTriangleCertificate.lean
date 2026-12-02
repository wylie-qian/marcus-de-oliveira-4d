import MDO4.PrincipalTriangleCertificate
import MDO4.TwoPrincipalTriangleCoefficients

/-! Exact sign checks for a two-principal triangle and its two projected DCF bounds. -/

namespace OMA.MDO4.TwoPrincipalTriangleCertificate

open Matrix
open SectionPolynomial (Term)
open SectionExpression (Expr)
open LaurentSection (Chart)
open FiveChamberCertificate (constant coordinate sub)
open FiveChamberCoordinates (power)

abbrev axes : Fin 6 ↪ Fin 13 := SixSectionData.axes 38
abbrev terms : List (Term 6) := SixSectionData.terms 38
abbrev moving := PrincipalTriangleCertificate.moving
abbrev part := CrossedScalePolynomial.slice moving terms

def quarticTerm (t : Term 6) : Bool := t.powers 3 == 2 && t.powers 4+t.powers 5 == 2
def remainder (j : ℕ) : List (Term 6) := (part j).filter (fun t => !quarticTerm t)
def lower := terms.filter (fun t => CrossedScalePolynomial.degree moving t < 5)

set_option maxRecDepth 65000 in
theorem degree_bound : ∀ t ∈ terms, CrossedScalePolynomial.degree moving t ≤ 5 := by decide +kernel

def semiaxis : Expr 6 := .add (constant 1) (coordinate 0)
def productDen : Expr 6 := .add (constant 1) (coordinate 1)

def vNum (mode : Fin 3) : Expr 6 := if mode = 2 then .add (constant 1) (coordinate 2) else coordinate 2
def vDen (mode : Fin 3) : Expr 6 := if mode = 1 then .add (constant 1) (coordinate 2) else constant 1
def vSum (mode : Fin 3) : Expr 6 := .add (vNum mode) (vDen mode)

def triangleNum (mode : Fin 3) : Expr 6 :=
  .add (.mul (power (coordinate 0) 2) (vSum mode)) (.mul (constant 4) (.mul semiaxis (vNum mode)))

def triangle (mode : Fin 3) : Chart 6 6 8 where
  factor := ![semiaxis,coordinate 1,productDen,vSum mode,triangleNum mode,coordinate 3,coordinate 4,coordinate 5]
  numerator := ![![1,1,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,1,0,0,1,0,0,0],
    ![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,1]]
  denominator := ![![0,0,1,0,0,0,0,0],![1,0,1,0,0,0,0,0],![1,0,1,1,0,0,0,0],0,0,0]

def triWidths : Fin 5 → Fin 8 → ℕ :=
  ![![4,0,6,3,0,0,0,0],![4,0,6,3,0,0,0,0],![4,0,6,3,0,0,0,0],
    ![4,0,5,3,0,0,0,0],![3,0,3,2,0,0,0,0]]

def heightSum : Expr 6 := .add (coordinate 0) productDen
def heightCap : Expr 6 := .mul (coordinate 0) (coordinate 1)
def heightCrossedDen : Expr 6 := .add (.add (constant 1) (coordinate 3)) (coordinate 5)

def heightChart : Chart 6 6 10 where
  factor := ![semiaxis,productDen,heightSum,vSum 0,triangleNum 0,heightCap,heightCrossedDen,
    coordinate 3,coordinate 4,coordinate 5]
  numerator := ![![1,1,0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0,0,0],![0,1,0,0,1,0,0,0,0,0],
    ![0,0,0,0,0,1,0,1,0,0],![0,0,0,0,0,0,0,0,1,0],![0,0,0,0,0,1,0,0,0,1]]
  denominator := ![![0,0,1,0,0,0,0,0,0,0],![1,0,1,0,0,0,0,0,0,0],![1,0,1,1,0,0,0,0,0,0],
    ![0,0,1,0,0,0,1,0,0,0],0,![0,0,1,0,0,0,1,0,0,0]]

def heightWidth : Fin 10 → ℕ := ![4,0,8,3,0,0,4,0,0,0]

def check {m : ℕ} (c : Chart 6 6 m) (D : Fin m → ℕ) (p : List (Term 6)) (anchor : Expr 6) (bits : ℕ) : Bool :=
  p.all (fun t => decide (LaurentSection.termBound c D t)) &&
    SectionExpression.checkNonnegative bits (.add (LaurentSection.cleared c D p) (.neg anchor))

def table (l : List (Term 6)) : Expr 6 := .table l

open TwoPrincipalTriangleCoefficients

def quartic : Expr 6 :=
  let d := coordinate 4
  let g := coordinate 5
  .mul (power (coordinate 3) 2) (.add (.mul (table left) (power d 2))
    (.add (.mul (table middle) (.mul d g)) (.mul (table right) (power g 2))))

set_option maxRecDepth 78000 in
theorem quartic_checked : SectionExpression.check 3 (.table (part 4)) (.add (.table (remainder 4)) quartic) = true := by
  decide +kernel

set_option maxRecDepth 64000 in
theorem remainder_eq (j : Fin 4) : (remainder j.val).length = (part j.val).length := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 64000 in
theorem lowerMix_checked : SectionExpression.check 4 (.table lowerMix)
    (.add (.table middle) (.mul (constant 2) (.mul (coordinate 0) (.table left)))) = true := by decide +kernel

set_option maxRecDepth 64000 in
theorem upperMix_checked : SectionExpression.check 4 (.table upperMix)
    (.add (.mul (coordinate 0) (.table middle)) (.mul (constant 2) (.table right))) = true := by decide +kernel

set_option maxRecDepth 95000 in
theorem discriminant_checked : SectionExpression.check 6 (.table discriminant)
    (sub (.mul (constant 4) (.mul (.table left) (.table right))) (power (.table middle) 2)) = true := by decide +kernel

set_option maxRecDepth 64000 in
theorem leading_checked : SectionExpression.check 2 (.table (part 5)) PrincipalTriangleCertificate.leadingExpr = true := by
  decide +kernel

def swap : Fin 6 → Fin 6 := ![1,0,2,3,5,4]

theorem swap_injective : Function.Injective swap := by decide +kernel

set_option maxRecDepth 85000 in
theorem swap_checked : SectionExpression.check 3 (.table (SectionEmbedding.liftTable swap terms)) (.table terms) = true := by
  decide +kernel

set_option maxRecDepth 85000
set_option maxHeartbeats 280000000
set_option Elab.async false

theorem radial_checked (j : Fin 5) :
    check (triangle 0) (triWidths j) (remainder j.val) (constant (if j=0 then 1 else 0)) 22 = true := by
  fin_cases j <;> decide +kernel

theorem left_checked : check (triangle 0) ![2,0,4,2,0,0,0,0] left (constant 1) 12 = true := by decide +kernel

theorem right_checked : check (triangle 0) ![3,0,4,2,0,0,0,0] right (constant 1) 12 = true := by decide +kernel

theorem lowerMix_sign : check (triangle 0) ![3,0,5,3,0,0,0,0] lowerMix (constant 0) 17 = true := by decide +kernel

theorem upperMix_sign : check (triangle 1) ![3,0,5,3,0,0,0,0] upperMix (constant 0) 18 = true := by decide +kernel

theorem discriminant_sign : check (triangle 2) ![6,0,8,6,0,0,0,0] discriminant (constant 0) 34 = true := by decide +kernel

theorem height_checked : check heightChart heightWidth terms (coordinate 4) 34 = true := by decide +kernel

end OMA.MDO4.TwoPrincipalTriangleCertificate
