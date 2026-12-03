import MDO4.SixPrincipalSingletonCosts

/-! Scalar reduction of the section 2 sign to its shifted CCF endpoint. -/
namespace OMA.MDO4.Row2Quadratic

variable {a d e f u : ℝ}

def shifted (a d e f : ℝ) : ℝ := (1+d)*(1+e+a)+f*(1-d*(e+a))

private theorem shifted_iff (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 < f) :
    0 < shifted a d e f ↔ 0 < 1/(1+d)+1/(1+e+a)+1/f-1 := by
  have hD : 0 < 1+d := by positivity
  have hE : 0 < 1+e+a := by positivity
  have h := mul_pos (mul_pos hD hE) hf
  have hEq : (1+d)*(1+e+a)*f*(1/(1+d)+1/(1+e+a)+1/f-1) = shifted a d e f := by
    unfold shifted
    field_simp [hD.ne',hE.ne',hf.ne']
    ring
  rw [← hEq, mul_pos_iff_of_pos_left h]

/-- The reciprocal CCF cost stays positive when all three coefficients shrink. -/
theorem shifted_of_scaled (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 < f)
    (hu : 0 < u) (h₁ : u ≤ 1) (h : 0 < shifted a (d/u) (e/u) (f/u)) :
    0 < shifted a d e f := by
  have le_div (x : ℝ) (hx : 0 ≤ x) : x ≤ x/u :=
    (le_div_iff₀ hu).mpr (by simpa using mul_le_mul_of_nonneg_left h₁ hx)
  have hD' : 1+d ≤ 1+d/u := by linarith only [le_div d hd]
  have hE' : 1+e+a ≤ 1+e/u+a := by linarith only [le_div e he]
  have hD := one_div_le_one_div_of_le (show 0 < 1+d by positivity) hD'
  have hE := one_div_le_one_div_of_le (show 0 < 1+e+a by positivity) hE'
  have hF := one_div_le_one_div_of_le hf (le_div f hf.le)
  rw [shifted_iff ha hd he hf]
  have hs := (shifted_iff ha (div_nonneg hd hu.le) (div_nonneg he hu.le) (div_pos hf hu)).mp h
  linarith only [hD,hE,hF,hs]

/-- A quadratic with no positive interior minimum is controlled by the right endpoint. -/
theorem pos_of_endpoint {q₀ q₁ q₂ H A f : ℝ} (h₀ : 0 < q₀) (hf : 0 ≤ f)
    (hbound : 0 < A-H*f) (hlinear : 0 ≤ q₂ → 0 ≤ q₁) (hlow : H ≤ 0 → 0 ≤ q₂)
    (hend : 0 < H → 0 ≤ H^2*q₀+H*A*q₁+A^2*q₂) : 0 < q₀+f*q₁+f^2*q₂ := by
  by_cases h₂ : 0 ≤ q₂
  · have h₁ := hlinear h₂
    positivity
  have hH : 0 < H := lt_of_not_ge fun hh => h₂ (hlow hh)
  have hHf := mul_nonneg hH.le hf
  have hA := hHf.trans_lt (sub_pos.mp hbound)
  have hN := hend hH
  have hQ := neg_nonneg.mpr (le_of_not_ge h₂)
  have hpositive :
      0 < (A-H*f)*(H^2*q₀)+(H*f)*(H^2*q₀+H*A*q₁+A^2*q₂)+A*(-q₂)*(H*f)*(A-H*f) := by
    have hleft := mul_pos hbound (mul_pos (pow_pos hH 2) h₀)
    have hmid := mul_nonneg hHf hN
    have hright := mul_nonneg (mul_nonneg (mul_nonneg hA.le hQ) hHf) hbound.le
    linarith only [hleft,hmid,hright]
  apply (mul_pos_iff_of_pos_left (mul_pos hA (pow_pos hH 2))).mp
  calc
    0 < (A-H*f)*(H^2*q₀)+(H*f)*(H^2*q₀+H*A*q₁+A^2*q₂)+A*(-q₂)*(H*f)*(A-H*f) := hpositive
    _ = A*H^2*(q₀+f*q₁+f^2*q₂) := by ring

/-- A quartic divided by radius squared decreases when its outer coefficients have these signs. -/
theorem nonneg_of_radial_boundary {r v₀ v₁ v₂ v₃ v₄ : ℝ} (hr : 1 ≤ r)
    (h₀ : 0 ≤ v₀) (h₁ : 0 ≤ v₁) (h₃ : 0 ≤ v₃) (h₄ : 0 ≤ v₄)
    (h : 0 ≤ v₀+r*v₁+r^2*v₂-r^3*v₃-r^4*v₄) : 0 ≤ v₀+v₁+v₂-v₃-v₄ := by
  have hrs : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hΔ := sub_nonneg.mpr hr
  have H : 0 ≤ (r-1)*((r+1)*v₀+r*v₁+r^2*v₃+r^2*(r+1)*v₄) := by positivity
  apply (mul_nonneg_iff_of_pos_left (pow_pos hrs 2)).mp
  calc
    0 ≤ (v₀+r*v₁+r^2*v₂-r^3*v₃-r^4*v₄)+(r-1)*((r+1)*v₀+r*v₁+r^2*v₃+r^2*(r+1)*v₄) :=
      add_nonneg h H
    _ = r^2*(v₀+v₁+v₂-v₃-v₄) := by ring

/-- A singleton pair below the CCF product threshold can be scaled to that threshold. -/
theorem exists_radial_boundary (ha : 0 < a) (hd : 0 < d) (he : 0 ≤ e)
    (h : d*(e+a) ≤ 1) : ∃ r : ℝ, 1 ≤ r ∧ (r*d)*(r*e+a) = 1 := by
  let b := 1+1/(d*a)
  have hda := mul_pos hd ha
  have hb : 1 ≤ b := by dsimp only [b]; linarith only [div_nonneg zero_le_one hda.le]
  have hb' : 0 ≤ b := (zero_le_one : (0:ℝ) ≤ 1).trans hb
  have hz : b*d*a = d*a+1 := by
    dsimp [b]
    field_simp [hd.ne',ha.ne']
  have hhigh : 1 ≤ (b*d)*(b*e+a) := by
    nlinarith only [hz,hda,mul_nonneg (mul_nonneg hb' hd.le) (mul_nonneg hb' he)]
  have hc : Continuous (fun r : ℝ => (r*d)*(r*e+a)) := by fun_prop
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc hb hc.continuousOn ⟨by simpa only [one_mul] using h,hhigh⟩
  exact ⟨r,hr.1,hr'⟩

end OMA.MDO4.Row2Quadratic
