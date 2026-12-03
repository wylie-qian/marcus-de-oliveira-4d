import MDO4.FiveChamberCoordinates
import MDO4.SectionEmbedding
import MDO4.SixSectionData

/-! The coefficients in the crossed coordinate of the section 2 factor. -/
namespace OMA.MDO4.Row2Parts

open SectionPolynomial (Term value)
open SectionExpression (Expr)
open FiveChamberCertificate (constant coordinate constant_value coordinate_value)
open FiveChamberCoordinates (power power_value)

abbrev original := SixSectionData.terms 2

def slice (k : ℕ) : List (Term 5) :=
  (original.filter fun t => decide (t.powers 5 = k)).map fun t => ⟨t.coefficient,t.powers ∘ Fin.castSucc⟩

def q {R : Type*} [CommRing R] (k : ℕ) (a b c d e : R) : R := value ![a,b,c,d,e] (slice k)

private def five : Fin 5 ↪ Fin 6 := ⟨![0,1,2,3,4],by decide⟩

private def lifted (k : ℕ) : Expr 6 := .table (SectionEmbedding.liftTable five (slice k))

private def assembled : Expr 6 :=
  .add (lifted 0) (.add (.mul (coordinate 5) (lifted 1)) (.mul (power (coordinate 5) 2) (lifted 2)))

private theorem compose {R : Type*} (a b c d e f : R) :
    (![a,b,c,d,e,f] : Fin 6 → R) ∘ five = (![a,b,c,d,e] : Fin 5 → R) := by
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem checked : SectionExpression.check 3 (.table original) assembled = true := by decide +kernel

/-- The original table is a quadratic in the crossed coordinate. -/
theorem value_eq {R : Type*} [CommRing R] (a b c d e f : R) :
    value ![a,b,c,d,e,f] original = q 0 a b c d e+f*q 1 a b c d e+f^2*q 2 a b c d e := by
  have h := SectionExpression.value_eq_of_check 3 _ _ checked (![a,b,c,d,e,f] : Fin 6 → R)
  simp only [assembled,Expr.value,coordinate_value,power_value,lifted,
    SectionEmbedding.value_lift five five.injective,compose] at h
  change _ = q 0 a b c d e+(f*q 1 a b c d e+f^2*q 2 a b c d e) at h
  simpa only [add_assoc] using h

section Formula

variable {R : Type*} [Add R] [Sub R] [Mul R] [Pow R ℕ] [OfNat R 1] [OfNat R 2]

def radial (a b c t v : R) : R :=
  let p := b*c
  let s := b+c
  let L := 1+s+p
  L*(1-a*s-p+2*a*p+a*(a+1)*(1-p))+(a^2+1)*L*t+
    ((2*a^2*p+a^2*s-2*a*p+2*a+2*p+s)*v-a*t^2)-
    (a^2+1)*t*v-(a^2-a+1)*v^2

end Formula

private abbrev E := Expr 5
local instance : Add E := ⟨Expr.add⟩
local instance : Mul E := ⟨Expr.mul⟩
local instance : Sub E := ⟨fun a b => .add a (.neg b)⟩
local instance : Pow E ℕ := ⟨power⟩
local instance (n : ℕ) : OfNat E n := ⟨constant n⟩

private def radialExpr : Expr 5 := radial (coordinate 0) (coordinate 1) (coordinate 2)
  (coordinate 3+coordinate 4) (coordinate 3*coordinate 4)

@[simp] private theorem eval_add {R : Type*} [CommRing R] (x : Fin 5 → R) (a b : E) :
    (a+b).value x = a.value x+b.value x := rfl

@[simp] private theorem eval_mul {R : Type*} [CommRing R] (x : Fin 5 → R) (a b : E) :
    (a*b).value x = a.value x*b.value x := rfl

@[simp] private theorem eval_sub {R : Type*} [CommRing R] (x : Fin 5 → R) (a b : E) :
    (a-b).value x = a.value x-b.value x := by
  change a.value x + -(b.value x) = _
  rw [sub_eq_add_neg]

@[simp] private theorem eval_pow {R : Type*} [CommRing R] (x : Fin 5 → R) (a : E) (n : ℕ) :
    (a^n).value x = a.value x^n := power_value _ _ _

@[simp] private theorem eval_one {R : Type*} [CommRing R] (x : Fin 5 → R) : (1 : E).value x = 1 := by
  change (constant 1 : E).value x = _
  simp

@[simp] private theorem eval_two {R : Type*} [CommRing R] (x : Fin 5 → R) : (2 : E).value x = 2 := by
  change (constant 2 : E).value x = _
  simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- The exact leading coefficient, collected by the sum and product of the two singletons. -/
theorem leading {R : Type*} [CommRing R] (a b c d e : R) :
    q 2 a b c d e = radial a b c (d+e) (d*e) := by
  have h := SectionExpression.value_eq_of_check 2 (.table (slice 2)) radialExpr (by decide +kernel)
    (![a,b,c,d,e] : Fin 5 → R)
  simpa [q,radialExpr,radial,Expr.value] using h

end OMA.MDO4.Row2Parts
