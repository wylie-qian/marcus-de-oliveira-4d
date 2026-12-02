import MDO4.CrossedScalePolynomial
import MDO4.LaurentSection
import MDO4.PrincipalCharts

/-! Exact radial and height signs for the three-principal, three-crossed triangle. -/

namespace OMA.MDO4.PrincipalTriangleCertificate

open Matrix
open SectionPolynomial (Term)
open SectionExpression (Expr)
open LaurentSection (Chart)
open FiveChamberCertificate (constant coordinate)
open FiveChamberCoordinates (power)

abbrev axes : Fin 6 ↪ Fin 13 := SixSectionData.axes 10
abbrev terms : List (Term 6) := SixSectionData.terms 10

def moving : Finset (Fin 6) := {3,4,5}

abbrev part := CrossedScalePolynomial.slice moving terms

set_option maxRecDepth 50000 in
theorem degree_bound : ∀ t ∈ terms, CrossedScalePolynomial.degree moving t ≤ 5 := by decide +kernel

abbrev principalIndex : Fin 3 → Fin 6 := Fin.castAdd 3

abbrev crossedIndex : Fin 3 → Fin 6 := Fin.natAdd 3

/-- Extend a chart expression in the first three variables. -/
def lift : Expr 3 → Expr 6
  | .table l => .table (SectionEmbedding.liftTable principalIndex l)
  | .add a b => .add (lift a) (lift b)
  | .mul a b => .mul (lift a) (lift b)
  | .neg a => .neg (lift a)

theorem lift_value {R : Type*} [CommRing R] (e : Expr 3) (x : Fin 6 → R) : (lift e).value x = e.value (x ∘ principalIndex) := by
  induction e with
  | table l => exact SectionEmbedding.value_lift principalIndex (Fin.castAdd_injective 3 3) l x
  | add _ _ hx hy => simp only [lift, Expr.value, hx, hy]
  | mul _ _ hx hy => simp only [lift, Expr.value, hx, hy]
  | neg _ ih => simp only [lift, Expr.value, ih]

def projected (c : Fin 7) : Chart 6 6 7 :=
  let p := PrincipalCharts.three c
  ⟨![lift (p.numerator 0),lift (p.numerator 1),lift (p.numerator 2),
      coordinate 3,coordinate 4,coordinate 5,lift p.denominator],
    ![![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],
      ![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0]],
    ![![0,0,0,0,0,0,1],![0,0,0,0,0,0,1],![0,0,0,0,0,0,1],0,0,0]⟩

def width (j : Fin 5) : Fin 7 → ℕ := ![0,0,0,0,0,0,if j = 4 then 4 else 6]

def largePrincipal : Expr 6 := .add (constant 1) (coordinate 0)
def smallPrincipals : Expr 6 := .add (.add (constant 1) (coordinate 1)) (coordinate 2)
def crossedDenominator : Expr 6 := .add (.add (constant 1) (coordinate 3)) (coordinate 5)

def heightChart : Chart 6 6 9 where
  factor := ![coordinate 0,coordinate 1,coordinate 2,coordinate 3,coordinate 4,coordinate 5,
    largePrincipal,smallPrincipals,crossedDenominator]
  numerator := ![![0,0,0,0,0,0,1,0,0],![0,1,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0],
    ![1,0,0,1,0,0,0,0,0],![0,0,0,0,1,0,0,0,0],![1,0,0,0,0,1,0,0,0]]
  denominator := ![0,![0,0,0,0,0,0,1,1,0],![0,0,0,0,0,0,1,1,0],
    ![0,0,0,0,0,0,0,0,1],0,![0,0,0,0,0,0,0,0,1]]

def heightWidth : Fin 9 → ℕ := ![0,0,0,0,0,0,4,4,4]

def check {m : ℕ} (c : Chart 6 6 m) (D : Fin m → ℕ) (p : List (Term 6)) (anchor : ℤ) (bits : ℕ) : Bool :=
  p.all (fun t => decide (LaurentSection.termBound c D t)) &&
    SectionExpression.checkNonnegative bits (.add (LaurentSection.cleared c D p) (.neg (constant anchor)))

set_option maxRecDepth 95000 in
set_option maxHeartbeats 470000000 in
set_option Elab.async false in
theorem lower_checked (c : Fin 7) (j : Fin 5) :
    check (projected c) (width j) (part j.val) (if j = 0 then 1 else 0) 30 = true := by
  fin_cases c <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 95000 in
set_option maxHeartbeats 180000000 in
set_option Elab.async false in
theorem height_checked : check heightChart heightWidth terms 1 23 = true := by decide +kernel

def square (i : Fin 6) : Expr 6 := power (coordinate i) 2
def prod (i j : Fin 6) : Expr 6 := .mul (coordinate i) (coordinate j)

def leadingExpr : Expr 6 :=
  let triangle := Expr.add (.add (square 0) (.add (square 1) (square 2)))
    (.mul (constant (-2)) (.add (prod 0 1) (.add (prod 0 2) (prod 1 2))))
  let crossed := Expr.mul (.mul (prod 3 4) (coordinate 5)) (.add (prod 3 4) (.add (prod 3 5) (prod 4 5)))
  .mul crossed triangle

set_option maxRecDepth 49000 in
theorem leading_checked : SectionExpression.check 2 (.table (part 5)) leadingExpr = true := by decide +kernel

/-- Cyclically permute the principal triple and its crossed partners. -/
def rotate : Fin 6 → Fin 6 := ![1,2,0,4,5,3]

theorem rotate_injective : Function.Injective rotate := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 34000000 in
theorem rotate_checked : SectionExpression.check 3 (.table (SectionEmbedding.liftTable rotate terms))
    (.table terms) = true := by decide +kernel

end OMA.MDO4.PrincipalTriangleCertificate
