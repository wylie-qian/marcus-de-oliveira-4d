import MDO4.MixedPrincipalData
import MDO4.FiveChamberCoordinates
import MDO4.PairedPackedValue

/-! The four exact coefficient comparisons for the principal and five four-cycle section. -/
namespace OMA.MDO4.Principal87Forms

open Matrix
open SectionExpression (Expr checkNonnegativeAt)
open FiveChamberCertificate (constant coordinate sub)
open FiveChamberCoordinates (power)
open MixedPrincipalData (coefficientTable k₀ crossSum)
open MixedSingletonPolynomial (P₀)

def coord (x : Fin 5 → Expr s) : Expr s := .add (x 2) (x 3)
def height (x : Fin 5 → Expr s) : Expr s :=
  let o := constant 1
  .add (.mul (.add (.add o (x 0)) (x 1)) (.add (.add (.add o (x 2)) (x 3)) (x 4))) (.mul (coord x) (x 4))

def heightNumerator (x : Fin 5 → Expr s) : Expr s :=
  let o := constant 1
  let b := x 0
  let c := x 1
  let d := x 2
  let e := x 3
  let f := x 4
  .add (.add (.add (.add (height x)
    (.mul (.mul b c) (.add (.add (.add o d) e) f))) (.mul (.mul d e) (.add (.add (.add o b) c) f)))
    (.mul (.mul b d) f)) (.mul (.mul c e) f)

def tail : Fin 5 → Expr 5 := coordinate
def lowTail : Fin 5 → Expr 6 := coordinate ∘ Fin.succ
def qt (j : ℕ) : Expr 5 := .table (coefficientTable j)
def cutoffNum : Expr 5 := .mul (tail 0) (tail 4)
def cutoffDen : Expr 5 := .mul (.add (constant 1) (tail 0)) (.add (constant 1) (tail 4))
def qAtCutoff : Expr 5 := .add (.add (.mul (power cutoffDen 2) (qt 0))
  (.mul (.mul cutoffNum cutoffDen) (qt 1))) (.mul (power cutoffNum 2) (qt 2))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 53000000 in
theorem cutoff_checked : checkNonnegativeAt ![4,2,2,2,4] 32 (sub qAtCutoff (constant 1)) = true := by
  rw [← PairedPackedValue.check_eq]
  decide +kernel

def bLow {R : Type*} [CommRing R] (v n b e f : R) : R :=
  (b*(e+f)+e*f+e)*((b*(1+e+f)+e*f)*v-e*n)

def cLow {R : Type*} [CommRing R] (v n c d f : R) : R :=
  ((1+c)*(1+d+f)+d*f)*((c*(d+f)+d*f+f)*v-d*n)

def aLow {R : Type*} [CommRing R] (u : Fin 5 → R) (v n : R) : R :=
  let b := u 0
  let c := u 1
  let d := u 2
  let e := u 3
  (k₀ u*v-crossSum u*n)*(k₀ u-b*d-c*e+b*c+d*e) - (P₀ u*v-d*e*n)*(1+b+c+d+e)

/-- The three products for the `(12 | 45)` pairing after eliminating the matching height. -/
def lowProducts {R : Type*} [CommRing R] (u : Fin 5 → R) (a : R) : Fin 3 → R :=
  ![aLow u 1 a, bLow 1 a (u 0) (u 3) (u 4), cLow 1 a (u 1) (u 2) (u 4)]

def discriminant {R : Type*} [CommRing R] (p : Fin 3 → R) : R := (p 0-p 1-p 2)^2-4*p 1*p 2

def lowMargin : Expr 6 :=
  let x := lowTail
  let t := coordinate 0
  let o := constant 1
  let b := x 0
  let c := x 1
  let d := x 2
  let e := x 3
  let f := x 4
  let k := height x
  let p := heightNumerator x
  let v := Expr.mul (.mul (.add o b) (.add o f)) (.add o t)
  let n := Expr.mul (.mul b f) t
  let A := sub (.mul (sub (.mul k v) (.mul (coord x) n))
    (.add (.add (sub (sub k (.mul b d)) (.mul c e)) (.mul b c)) (.mul d e)))
    (.mul (sub (.mul p v) (.mul (.mul d e) n)) (.add (.add (.add (.add o b) c) d) e))
  let B := Expr.mul (.add (.add (.mul b (.add e f)) (.mul e f)) e)
    (sub (.mul (.add (.mul b (.add (.add o e) f)) (.mul e f)) v) (.mul e n))
  let C := Expr.mul (.add (.mul (.add o c) (.add (.add o d) f)) (.mul d f))
    (sub (.mul (.add (.add (.mul c (.add d f)) (.mul d f)) f) v) (.mul d n))
  let H := sub (.mul (.mul (.mul (.mul (.mul (constant 4) b) c) d) e) f) p
  sub (sub (.mul (.mul (constant 4) B) C) (power (sub (sub A B) C) 2))
    (.mul (.mul (.mul (.mul (.mul (power t 2) (power b 3)) d) (power f 2)) (.add o f)) H)

def lowAnchor : Expr 6 := .mul (.mul (lowTail 0) (lowTail 3)) (lowTail 4)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 55000000 in
theorem low_checked : checkNonnegativeAt ![2,6,4,4,4,6] 34 (sub lowMargin lowAnchor) = true := by
  rw [← PairedPackedValue.check_eq]
  decide +kernel

/-- The three products for the `(01 | 67)` pairing after eliminating the matching height. -/
def highProducts {R : Type*} [CommRing R] (u : Fin 5 → R) (a : R) : Fin 3 → R :=
  let b := u 0
  let c := u 1
  let d := u 2
  let e := u 3
  let f := u 4
  ![-((a*(d+e)+(1+d)*(1+e))*(k₀ u-a*crossSum u)-(d+e)*(P₀ u-a*d*e)),
    (a*d-b*d-b)*(a*d-c*d-c*f-c-d*f),
    (-a*e+c*e)*(-a*e+b*e+b*f+e*f+f)]

def highCoefficients : Fin 3 → Expr 5 :=
  let o := constant 1
  let b := tail 0
  let c := tail 1
  let d := tail 2
  let e := tail 3
  let f := tail 4
  let k := height tail
  let p := heightNumerator tail
  let de := Expr.mul d e
  let A₀ := sub (.mul (coord tail) p) (.mul (.mul (.add o d) (.add o e)) k)
  let A₁ := Expr.mul (coord tail) (sub (.add (.add o d) e) k)
  let L := Expr.mul b (.add o d)
  let M := Expr.add (.mul c (.add (.add o d) f)) (.mul d f)
  let N := Expr.mul c e
  let P := Expr.add (.add (.mul b (.add e f)) (.mul e f)) f
  let B₀ := Expr.mul L M
  let B₁ := Expr.neg (.mul d (.add L M))
  let C₀ := Expr.mul N P
  let C₁ := Expr.neg (.mul e (.add N P))
  let W := sub (sub A₀ B₀) C₀
  let Z := sub (sub A₁ B₁) C₁
  ![sub (power W 2) (.mul (.mul (constant 4) B₀) C₀),
    sub (.mul (.mul (constant 2) W) Z) (.mul (constant 4) (.add (.mul B₁ C₀) (.mul B₀ C₁))),
    sub (.add (power Z 2) (.mul (.mul (constant 4) de) W))
      (.mul (constant 4) (.add (.add (.mul (power d 2) C₀) (.mul B₁ C₁)) (.mul B₀ (power e 2))))]

def residual (j : Fin 2) : Expr 5 :=
  sub (.mul (qt 2) (highCoefficients j.castSucc)) (.mul (highCoefficients 2) (qt j.val))
def highAtCut : Expr 5 := .add (.mul (coord tail) (residual 0)) (.mul (height tail) (residual 1))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 76000000 in
theorem high_slope_checked : checkNonnegativeAt ![4,4,6,6,4] 34
    (sub (residual 1) (.mul (tail 2) (tail 3))) = true := by
  rw [← PairedPackedValue.check_eq]
  decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 96000000 in
theorem high_cut_checked : checkNonnegativeAt ![5,5,7,7,5] 36 (sub highAtCut (power (tail 3) 2)) = true := by
  rw [← PairedPackedValue.check_eq]
  decide +kernel

end OMA.MDO4.Principal87Forms
