import MDO4.SixChamberTriangleData
import MDO4.SixChamberTriangleDomain
import MDO4.CrossedScalePolynomial
import MDO4.FiveChamberCoordinates
import MDO4.LaurentSection
import MDO4.SixSectionData

/-! Integer decompositions for the low and high coefficients of the crossed triangle. -/

namespace OMA.MDO4.SixChamberTriangleFactors

open Matrix
open SixChamberTriangleData SixChamberTriangleDomain
open SectionExpression (Expr)
open SectionPolynomial (Term value)
open FiveChamberCertificate (constant coordinate sub scale constant_value coordinate_value sub_value)
open FiveChamberCoordinates (power power_value)
open LaurentSection (Chart)

abbrev axes : Fin 6 ↪ Fin 13 := SixSectionData.axes 63
abbrev terms : List (Term 6) := SixSectionData.terms 63
def moving : Finset (Fin 6) := {3,5}

def rc (i j : Fin 3) : Expr 6 := .table (coefficients i j)

def combination : List (Expr 6) → Expr 6
  | [] => constant 0
  | e::l => .add e (combination l)

theorem combination_nonneg (l : List (Expr 6)) (x : Coordinates)
    (h : ∀ e ∈ l, 0 ≤ e.value x) : 0 ≤ (combination l).value x := by
  induction l with
  | nil => simp [combination]
  | cons e l ih => exact add_nonneg (h e List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

def jExpr (a b c e : Expr 6) : Expr 6 :=
  sub (.add (.add b c) e) (.mul (.mul a (.add b c)) e)

def dcExpr (a c e : Expr 6) : Expr 6 :=
  sub (.add c e) (.mul (.mul a c) e)

def ccExpr (b c e : Expr 6) : Expr 6 :=
  .add (.mul (.add (constant 1) b) (.add (constant 1) c))
    (.mul e (sub (constant 1) (.mul b c)))

def tExpr (a b c e : Expr 6) : Expr 6 :=
  ccExpr b (.add c a) e

def lExpr (a b c e : Expr 6) : Expr 6 :=
  let m := combination [.mul a b,.mul a c,.mul b c]
  .add (combination [constant 1,a,b,c,m])
    (.mul e (sub (combination [power a 2,power b 2,power c 2]) (scale 2 m)))

def mixExpr (a b c e : Expr 6) : Expr 6 :=
  .add (.mul (combination [constant 1,b,c,e,.mul b c]) (tExpr a b c e))
    (.mul a (.add (.mul (.add c (.mul a e)) (ccExpr b c e))
      (.mul e (combination [.mul c (sub b c),b,constant 1,
        .mul e (.add (constant 1) (.mul (sub b (constant 1)) c))]))))

def squareDifference (a b : Expr 6) : Expr 6 := power (sub a (scale 2 b)) 2

def diagLower (a b c e : Expr 6) : List (Expr 6) :=
  let ce := Expr.mul c e
  let be := Expr.mul b e
  let bc := Expr.mul b c
  let bce := Expr.mul bc e
  let ee := power e 2
  let abSq := squareDifference a b
  let baSq := squareDifference b a
  let acSq := squareDifference a c
  let caSq := squareDifference c a
  let bcSq := squareDifference b c
  let cbSq := squareDifference c b
  [scale 360 (.mul ce (dcExpr a c e)),
    scale 120 (.mul ce (jExpr a b c e)),
    scale 480 (.mul be (jExpr a b c e)),
    scale 396 (.mul bc (jExpr a b c e)),
    scale 528 (.mul bc (tExpr a c b e)),
    scale 70 (.mul ee abSq),scale 210 (.mul be abSq),
    scale 140 (.mul ee baSq),scale 120 (.mul ce baSq),scale 120 (.mul be baSq),scale 231 (.mul bce baSq),
    scale 210 (.mul ee acSq),scale 210 (.mul ce acSq),
    scale 120 (.mul ce caSq),scale 120 (.mul be caSq),scale 99 (.mul bce caSq),
    scale 10 (.mul ee bcSq),scale 181 (.mul bce bcSq),
    scale 80 (.mul ee cbSq),scale 137 (.mul bce cbSq),
    scale 600 (mixExpr a b c e)]

def low01 (a b c e : Expr 6) : Expr 6 :=
  combination [.mul (.mul c e) (dcExpr a c e),.mul (.mul (.mul b c) e) (tExpr a b c e),
    scale 2 (.mul (.add (constant 1) b) (mixExpr a b c e))]

def low12 (a b c e : Expr 6) : Expr 6 :=
  combination [scale 4 (.mul b (tExpr a b c e)),.mul e (squareDifference a c),
    scale 4 (.mul (combination [constant 1,b,e]) (lExpr a b c e))]

def lowLarge02 (a b c v : Expr 6) : Expr 6 :=
  combination [scale 4 (.mul (combination [power b 2,.mul b v,scale 2 b])
    (tExpr a b c (.add (constant 1) v))),.mul (.add (scale 2 v) (power v 2)) (squareDifference c a)]

abbrev A := coordinate (0 : Fin 6)
abbrev B := coordinate (1 : Fin 6)
abbrev C := coordinate (2 : Fin 6)
abbrev E := coordinate (4 : Fin 6)

def q00 : Expr 6 := .mul (.mul (.add (constant 1) B) (.add (constant 1) C)) (mixExpr A B C E)

def eChart (small : Bool) : Chart 6 6 7 where
  factor := ![coordinate 0,coordinate 1,coordinate 2,coordinate 3,coordinate 4,coordinate 5,.add (constant 1) E]
  numerator := ![![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],
    (if small then ![0,0,0,0,1,0,0] else ![0,0,0,0,0,0,1]),![0,0,0,0,0,1,0]]
  denominator := ![0,0,0,0,(if small then ![0,0,0,0,0,0,1] else 0),0]

def eWidth (small : Bool) : Fin 7 → ℕ := ![0,0,0,0,0,0,(if small then 2 else 0)]

def swap : Fin 6 → Fin 6 := ![0,2,1,5,4,3]

theorem swap_injective : Function.Injective swap := by decide +kernel

def component (k : Fin 5) : Expr 6 :=
  let d := coordinate 3
  let f := coordinate 5
  ![rc 0 0,.add (.mul f (rc 0 1)) (.mul d (rc 1 0)),
    combination [.mul (power f 2) (rc 0 2),.mul (.mul d f) (rc 1 1),.mul (power d 2) (rc 2 0)],
    .add (.mul (.mul d (power f 2)) (rc 1 2)) (.mul (.mul (power d 2) f) (rc 2 1)),
    .mul (.mul (power d 2) (power f 2)) (rc 2 2)] k

set_option maxRecDepth 65000
set_option maxHeartbeats 60000000
set_option Elab.async false

theorem degree_bound : ∀ t ∈ terms, CrossedScalePolynomial.degree moving t ≤ 4 := by decide +kernel

theorem component_checked (k : Fin 5) :
    SectionExpression.check 3 (.table (CrossedScalePolynomial.slice moving terms k.val)) (component k) = true := by
  fin_cases k <;> decide +kernel

theorem reflected (i j : Fin 3) :
    SectionExpression.check 3 (.table (SectionEmbedding.liftTable swap (coefficients i j))) (rc j i) = true := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem leading_checked : SectionExpression.check 2 (rc 2 2) (lExpr A B C E) = true := by decide +kernel

theorem q00_checked : SectionExpression.check 3 (rc 0 0) q00 = true := by decide +kernel

theorem q01_checked :
    SectionExpression.check 3 (rc 0 1) (.add (low01 A B C E) (.table remainder01)) = true := by decide +kernel

theorem q11_checked : SectionExpression.check 3 (scale 480 (rc 1 1))
    (.add (combination (diagLower A B C E)) (.table remainder11)) = true := by decide +kernel

theorem q12_checked : SectionExpression.check 3 (scale 4 (rc 1 2))
    (.add (low12 A B C E) (.table remainder12)) = true := by decide +kernel

theorem q02_small_checked : LaurentSection.check 3 (eChart true) (eWidth true) (coefficients 0 2)
    (.table small02) = true := by decide +kernel

theorem q02_large_checked : LaurentSection.scaledCheck 3 4 (eChart false) (eWidth false) (coefficients 0 2)
    (.add (lowLarge02 A B C E) (.table largeRemainder02)) = true := by decide +kernel

theorem remainder_positive :
    ∀ l ∈ [remainder01,remainder11,remainder12,small02,largeRemainder02], ∀ t ∈ l, 0 ≤ t.coefficient := by
  decide +kernel

end OMA.MDO4.SixChamberTriangleFactors
