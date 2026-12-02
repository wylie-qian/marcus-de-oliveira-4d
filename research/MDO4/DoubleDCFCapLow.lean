import MDO4.FiveDFFGenerators

/-! The additional generator in the first shared-singleton DCF region. -/
namespace OMA.MDO4.DoubleDCFCapLow

open SectionExpression (Expr)
open FiveChamberCertificate (coordinate sub coordinate_value sub_value)

def cap : Expr 5 := sub PrincipalNumerator.denominator (.mul (coordinate 1) (coordinate 2))

def generator (i : Fin 21) : Expr 5 :=
  if hi : i.val < 20 then FiveDFFGenerators.generator ⟨i.val,hi⟩ else cap

theorem cap_nonneg {x z : Fin 5 → ℝ} {u : ℝ} (h : PrincipalNumerator.Coordinates x z u)
    (hx : x 1*x 2 ≤ 1-x 0*x 1) : 0 ≤ cap.value z := by
  have hu : u = 1-x 0*x 1 := by
    have hi := h.inverse
    rw [← h.first] at hi
    have h1 := h.scaled 1 (by decide)
    nlinarith only [hi,congrArg (x 0 * ·) h1]
  have he : u^2*(cap.value z) = u-x 1*x 2 := by
    simp only [cap,sub_value,Expr.value,coordinate_value,PrincipalNumerator.denominator_value]
    calc
      _ = u*(u*(1+z 0*z 1))-(u*z 1)*(u*z 2) := by ring
      _ = _ := by rw [h.inverse,← h.scaled 1 (by decide),← h.scaled 2 (by decide),mul_one]
  apply (mul_nonneg_iff_of_pos_left (sq_pos_of_pos h.slack_pos)).1
  rw [he,hu]
  exact sub_nonneg.mpr hx

theorem generator_nonneg (z : Fin 5 → ℝ) (h : FiveDFFCosts.Signs z) (hcap : 0 ≤ cap.value z)
    (i : Fin 21) : 0 ≤ (generator i).value z := by
  unfold generator
  split
  · exact FiveDFFGenerators.generator_nonneg z h _
  · exact hcap

end OMA.MDO4.DoubleDCFCapLow
