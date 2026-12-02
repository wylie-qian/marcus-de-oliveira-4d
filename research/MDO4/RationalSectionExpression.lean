import MDO4.FiveChamberCertificate

/-! Rational coordinate expressions with a recorded nonzero denominator. -/
namespace OMA.MDO4.RationalSectionExpression

open SectionExpression (Expr)
open FiveChamberCertificate (constant coordinate sub)

structure Fraction (n : ℕ) where
  num : Expr n
  den : Expr n

namespace Fraction
variable {n : ℕ}

instance (a : ℕ) : OfNat (Fraction n) a := ⟨⟨constant a,constant 1⟩⟩
def var (i : Fin n) : Fraction n := ⟨coordinate i,constant 1⟩
instance : Add (Fraction n) := ⟨fun a b => ⟨.add (.mul a.num b.den) (.mul b.num a.den),.mul a.den b.den⟩⟩
instance : Sub (Fraction n) := ⟨fun a b => ⟨sub (.mul a.num b.den) (.mul b.num a.den),.mul a.den b.den⟩⟩
instance : Mul (Fraction n) := ⟨fun a b => ⟨.mul a.num b.num,.mul a.den b.den⟩⟩
instance : Div (Fraction n) := ⟨fun a b => ⟨.mul a.num b.den,.mul a.den b.num⟩⟩

structure Represents (q : Fraction n) (z : Fin n → ℝ) (a : ℝ) : Prop where
  regular : q.den.value z ≠ 0
  identity : q.num.value z = a*q.den.value z

theorem represents_nat (k : ℕ) (z : Fin n → ℝ) : Represents (OfNat.ofNat k) z (k : ℝ) := by
  constructor
  · change (constant (1 : ℤ) : Expr n).value z ≠ 0
    simp
  · change (constant (k : ℤ) : Expr n).value z = (k : ℝ)*(constant (1 : ℤ) : Expr n).value z
    simp

theorem represents_var (i : Fin n) (z : Fin n → ℝ) : Represents (var i) z (z i) := by
  constructor <;> simp [var]

variable {p q : Fraction n} {z : Fin n → ℝ} {a b : ℝ}

theorem Represents.add (hp : Represents p z a) (hq : Represents q z b) :
    Represents (p+q) z (a+b) := by
  refine ⟨mul_ne_zero hp.regular hq.regular,?_⟩
  change p.num.value z*q.den.value z+q.num.value z*p.den.value z = _
  change _ = (a+b)*(p.den.value z*q.den.value z)
  rw [hp.identity,hq.identity]
  ring

theorem Represents.sub (hp : Represents p z a) (hq : Represents q z b) :
    Represents (p-q) z (a-b) := by
  refine ⟨mul_ne_zero hp.regular hq.regular,?_⟩
  change (FiveChamberCertificate.sub _ _ : Expr n).value z = (a-b)*(p.den.value z*q.den.value z)
  simp only [FiveChamberCertificate.sub_value,Expr.value,hp.identity,hq.identity]
  ring

theorem Represents.mul (hp : Represents p z a) (hq : Represents q z b) :
    Represents (p*q) z (a*b) := by
  refine ⟨mul_ne_zero hp.regular hq.regular,?_⟩
  change p.num.value z*q.num.value z = a*b*(p.den.value z*q.den.value z)
  rw [hp.identity,hq.identity]
  ring

theorem Represents.div (hp : Represents p z a) (hq : Represents q z b) (hb : b ≠ 0) :
    Represents (p/q) z (a/b) := by
  have hn : q.num.value z ≠ 0 := hq.identity ▸ mul_ne_zero hb hq.regular
  refine ⟨mul_ne_zero hp.regular hn,?_⟩
  change p.num.value z*q.den.value z = (a/b)*(p.den.value z*q.num.value z)
  rw [hp.identity,hq.identity]
  field_simp [hb]

/-- A polynomial cross-multiplication transports the represented scalar to another numerator. -/
theorem Represents.cross (h : Represents p z a) (u v : Expr n)
    (he : p.num.value z * v.value z = p.den.value z * u.value z) :
    a*v.value z = u.value z := by
  rw [h.identity] at he
  apply mul_left_cancel₀ h.regular
  calc
    _ = (a*p.den.value z)*v.value z := by ring
    _ = _ := he

end Fraction
end OMA.MDO4.RationalSectionExpression
