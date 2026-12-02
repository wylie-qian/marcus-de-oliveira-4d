import Mathlib.Tactic

/-! A four-coefficient sign identity using only the principal slack and a projected DCF cost. -/
namespace OMA.MDO4.SixHarmonicPairScalar

def quotient {R : Type*} [CommRing R] (a b c d e f u v : R) : R :=
  let base := u*(1+c)+c+(1-u)*c^2
  let extras := b^2+b*c+b
  let R₀ := base+(a+b+a*b)*(1+c)*(u+c)+
    e*(a^2*(b+1)*(c+1)+a+b*c+(1-u)*c+b*u+1)+c*v
  let R₁ := (1+a)*(1+b)*(u+c)+e*((a-c)^2+a*c+a^2*b+a+b*c+1+(b+c)*u)
  let R₂ := base+a*(1+c)*(u+c)+(1+a)*(1+c)*extras+
    e*(a^2*(c+1)+a+extras+u)+c*v
  let R₃ := (1+a)*(u+c+extras)+e*(a-b-c)^2
  R₀+d*R₁+f*R₂+d*f*R₃

/-- The affine coefficients have a positive anchor on the nonnegative ordinary orthant. -/
theorem quotient_pos {a b c d e f u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hu : 0 < u) (hu₁ : u ≤ 1) (hv : 0 ≤ v) :
    0 < quotient a b c d e f u v := by
  have h := sub_nonneg.mpr hu₁
  dsimp only [quotient]
  positivity

end OMA.MDO4.SixHarmonicPairScalar
