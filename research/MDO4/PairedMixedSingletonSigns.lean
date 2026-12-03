import MDO4.MixedSingletonPolynomial
import MDO4.FiveChamberCoordinates
import MDO4.PairedMatchingDiscriminant

/-! A coefficient comparison with the fixed paired singleton discriminant. -/
namespace OMA.MDO4.PairedMixedSingletonSigns

open SectionExpression (Expr checkNonnegativeAt nonneg_of_checkNonnegativeAt)
open FiveChamberCertificate (constant coordinate sub constant_value coordinate_value sub_value)
open FiveChamberCoordinates (power power_value)
open MixedSingletonPolynomial (terms)
open PairedMatchingDiscriminant (discriminant)
open Matrix

def K {R : Type*} [CommRing R] (b c d e f : R) : R := (1+b+c)*(1+d+e+f)+(d+e)*f
def P₀ {R : Type*} [CommRing R] (b c d e f : R) : R :=
  K b c d e f+b*c*(1+d+e+f)+d*e*(1+b+c+f)+b*d*f+c*e*f

/-- The three fixed complementary products, with a common affine height eliminated. -/
def A₀ {R : Type*} [CommRing R] (b c d e f : R) : R :=
  K b c d e f*(K b c d e f-b*d-c*e+b*c+d*e)-P₀ b c d e f*(1+b+c+d+e)
def A₁ {R : Type*} [CommRing R] (b c d e f : R) : R :=
  K b c d e f*(1+c+e)-(1+c)*(1+e)*(1+b+c+d+e)

def aProduct {R : Type*} [CommRing R] (v u b c d e f : R) : R := A₀ b c d e f*v+A₁ b c d e f*u
def bProduct {R : Type*} [CommRing R] (v u b e f : R) : R :=
  let l := b*(e+f)+e*f+f
  l*((l+1+b+e)*v+(1+e)*u)
def cProduct {R : Type*} [CommRing R] (v u c d f : R) : R :=
  let l := c*(d+f)+d*f
  (l+d)*((l+c)*v+c*u)

private def margin : Expr 6 :=
  let a := coordinate 0
  let b := coordinate 1
  let c := coordinate 2
  let d := coordinate 3
  let e := coordinate 4
  let f := coordinate 5
  let o := constant 1
  let s := Expr.add (.add (.add (.add o b) c) d) e
  let u := Expr.add (.add (.add o d) e) f
  let k := Expr.add (.mul (.add (.add o b) c) u) (.mul (.add d e) f)
  let p := Expr.add (.add (.add (.add k (.mul (.mul b c) u))
    (.mul (.mul d e) (.add (.add (.add o b) c) f))) (.mul (.mul b d) f)) (.mul (.mul c e) f)
  let a₀ := sub (.mul k (.add (.add (sub (sub k (.mul b d)) (.mul c e)) (.mul b c)) (.mul d e))) (.mul p s)
  let a₁ := sub (.mul k (.add (.add o c) e)) (.mul (.mul (.add o c) (.add o e)) s)
  let A := Expr.add a₀ (.mul a₁ a)
  let L := Expr.add (.add (.mul b (.add e f)) (.mul e f)) f
  let M := Expr.add (.mul c (.add d f)) (.mul d f)
  let B := Expr.mul L (.add (.add (.add (.add L o) b) e) (.mul (.add o e) a))
  let C := Expr.mul (.add M d) (.add (.add M c) (.mul c a))
  sub (.add (.mul (constant 2) (.table terms)) (.mul (.mul (constant 4) B) C)) (power (sub (sub A B) C) 2)

set_option maxRecDepth 66000 in
set_option maxHeartbeats 72000000 in
private theorem checked : checkNonnegativeAt ![3,4,4,4,4,4] 30 (sub margin (constant 1)) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private theorem margin_value (a b c d e f : ℝ) :
    margin.value ![a,b,c,d,e,f] = 2*SectionPolynomial.value ![a,b,c,d,e,f] terms -
      discriminant (aProduct 1 a b c d e f) (bProduct 1 a b e f) (cProduct 1 a c d f) := by
  simp only [margin,Expr.value,constant_value,coordinate_value,power_value,sub_value,
    K,P₀,A₀,A₁,aProduct,bProduct,cProduct,discriminant,Int.cast_ofNat,Int.cast_one,Matrix.cons_val]
  ring

/-- Any nonnegative value of the fixed discriminant forces the signed factor to be positive. -/
theorem factor_pos (a b c d e f : ℝ) (hx : ∀ i : Fin 6, 0 ≤ (![a,b,c,d,e,f] : Fin 6 → ℝ) i)
    (hn : 0 ≤ discriminant (aProduct 1 a b c d e f) (bProduct 1 a b e f) (cProduct 1 a c d f)) :
    0 < SectionPolynomial.value ![a,b,c,d,e,f] terms := by
  have h := nonneg_of_checkNonnegativeAt _ _ _ checked _ hx
  simp only [sub_value,constant_value,Int.cast_one,margin_value] at h
  linarith only [h,hn]

end OMA.MDO4.PairedMixedSingletonSigns
