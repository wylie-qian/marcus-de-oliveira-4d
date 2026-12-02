import MDO4.CrossedScalePolynomial
import MDO4.LaurentSection

/-! Packed sign certificates for the two-principal, four-cycle matching section. -/

namespace OMA.MDO4.TwoPrincipalCycleCertificate

open Matrix
open LaurentSection (Chart Represents scalarProduct)
open SectionExpression (Expr)
open SectionPolynomial (Term value)
open FiveChamberCertificate (constant coordinate)
open scoped BigOperators

noncomputable section

abbrev axes : Fin 6 ↪ Fin 13 := SixSectionData.axes 46
abbrev terms : List (Term 6) := SixSectionData.terms 46

def moving : Finset (Fin 6) := {2,3}

abbrev part := CrossedScalePolynomial.slice moving terms

set_option maxRecDepth 50000 in
theorem degree_bound : ∀ t ∈ terms, CrossedScalePolynomial.degree moving t ≤ 4 := by decide +kernel

def smallChart : Chart 6 6 8 where
  factor := ![coordinate 0,coordinate 1,coordinate 2,coordinate 3,coordinate 4,coordinate 5,
    .add (constant 1) (coordinate 0),.add (constant 1) (coordinate 1)]
  numerator := ![![1,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],
    ![0,0,0,1,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,0,1,0,0]]
  denominator := ![![0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,1],0,0,0,0]

def fixed6 : Expr 6 := .add (.add (constant 1) (coordinate 4)) (coordinate 5)

def bandChart : Chart 6 6 9 where
  factor := ![coordinate 0,coordinate 1,coordinate 2,coordinate 3,coordinate 4,coordinate 5,
    .add (constant 1) (coordinate 0),.add (constant 1) (coordinate 1),
    .add (constant 1) (.mul (coordinate 0) fixed6)]
  numerator := ![![0,0,0,0,0,0,0,0,1],![0,1,0,0,0,0,1,0,0],![0,0,1,0,0,0,0,0,0],
    ![0,0,0,1,0,0,0,0,0],![0,0,0,0,1,0,0,0,0],![0,0,0,0,0,1,0,0,0]]
  denominator := ![![0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,1,1],0,0,0,0]

def edgeChart : Chart 6 6 8 where
  factor := ![coordinate 0,coordinate 1,coordinate 2,coordinate 3,coordinate 4,coordinate 5,
    .add (constant 1) (coordinate 1),fixed6]
  numerator := ![![0,0,0,0,0,0,0,1],![0,1,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],
    ![0,0,0,1,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,0,1,0,0]]
  denominator := ![0,![0,0,0,0,0,0,1,1],0,0,0,0]

def fixed5 : Expr 5 := .add (.add (constant 1) (coordinate 3)) (coordinate 4)
def upper : Expr 5 := .add fixed5 (coordinate 0)
def productDen : Expr 5 := .add (constant 1) (coordinate 1)
def lightProductDen : Expr 5 := .mul (.add (constant 1) (coordinate 0)) productDen
def lightCutNum : Expr 5 := .add (.mul fixed5 productDen) (coordinate 1)
def lightCutDen : Expr 5 := .mul (.mul productDen (coordinate 0))
  (.add (constant 1) (coordinate 2))

def highChart : Chart 6 5 6 where
  factor := ![upper,coordinate 1,coordinate 2,coordinate 3,coordinate 4,productDen]
  numerator := ![![1,0,0,0,0,0],![0,1,0,0,0,0],![0,0,1,0,0,0],0,![0,0,0,1,0,0],![0,0,0,0,1,0]]
  denominator := ![0,![1,0,0,0,0,1],0,0,0,0]

def cutChart : Chart 6 5 8 where
  factor := ![upper,coordinate 1,coordinate 2,coordinate 3,coordinate 4,lightProductDen,lightCutNum,lightCutDen]
  numerator := ![![1,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,1,0,0,0,1,0],
    ![0,0,0,0,0,0,1,0],![0,0,0,1,0,0,0,0],![0,0,0,0,1,0,0,0]]
  denominator := ![0,![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,1],0,0]

def highestAnchor : Expr 5 := .mul (coordinate 0) (.mul (coordinate 2) (coordinate 2))
def cutAnchor : Expr 5 := .mul (coordinate 0) (coordinate 2)

def signedCleared {n m : ℕ} (c : Chart 6 n m) (D : Fin m → ℕ) (p : List (Term 6))
    (negative : Bool) : Expr n :=
  let e := LaurentSection.cleared c D p
  if negative then .neg e else e

def tested {n : ℕ} (w : ℕ) (e anchor : Expr n) : Bool :=
  SectionExpression.checkNonnegative w (.add e (.neg anchor))

def checked {n m : ℕ} (c : Chart 6 n m) (D : Fin m → ℕ) (p : List (Term 6))
    (negative : Bool) (w : ℕ) (anchor : Expr n) : Bool :=
  p.all (fun t => decide (LaurentSection.termBound c D t)) && tested w (signedCleared c D p negative) anchor

set_option maxRecDepth 110000
set_option maxHeartbeats 220000000
set_option Elab.async false

theorem check_small : checked smallChart ![0,0,0,0,0,0,2,2] terms false 14 (constant 1) = true := by
  decide +kernel

theorem check_band : checked bandChart ![0,0,0,0,0,0,2,2,2] terms false 19 (constant 1) = true := by
  decide +kernel

theorem check_edge : checked edgeChart ![0,0,0,0,0,0,2,2] terms false 17 (constant 1) = true := by
  decide +kernel

theorem check_high0 : checked highChart ![2,0,0,0,0,2] (part 0) false 13 (constant 1) = true := by
  decide +kernel

theorem check_high1 : checked highChart ![2,0,0,0,0,2] (part 1) false 16 (constant 1) = true := by
  decide +kernel

theorem check_high2 : checked highChart ![2,0,0,0,0,2] (part 2) false 17 (constant 1) = true := by
  decide +kernel

theorem check_high4 : checked highChart ![2,0,0,0,0,2] (part 4) true 15 highestAnchor = true := by
  decide +kernel

theorem check_cut : checked cutChart ![0,0,0,0,0,2,0,4] terms false 26 cutAnchor = true := by
  decide +kernel

end

end OMA.MDO4.TwoPrincipalCycleCertificate
