import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Elementary root windows and a residual sign for real quadratics. -/
namespace OMA.MDO4.Principal87Scalar

def value (c₀ c₁ c₂ a : ℝ) : ℝ := c₀+a*c₁+a^2*c₂

private theorem mono (c₀ c₁ c₂ : ℝ) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : value c₀ c₁ c₂ a ≤ value c₀ c₁ c₂ b := by
  unfold value
  linarith only [mul_le_mul_of_nonneg_right hab h₁,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2) h₂]

private theorem concave_pos (c₀ c₁ c₂ : ℝ) (hc : c₂ ≤ 0) {l a r : ℝ}
    (hl : l ≤ a) (hr : a ≤ r) (hlr : l < r)
    (hL : 0 < value c₀ c₁ c₂ l) (hR : 0 < value c₀ c₁ c₂ r) : 0 < value c₀ c₁ c₂ a := by
  have hn := mul_nonneg (mul_nonneg (sub_nonneg.mpr hlr.le) (neg_nonneg.mpr hc))
    (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr))
  have hi : 0 < (r-a)*value c₀ c₁ c₂ l+(a-l)*value c₀ c₁ c₂ r := by
    by_cases ha : a = l
    · rw [ha,sub_self,zero_mul,add_zero]
      exact mul_pos (sub_pos.mpr hlr) hL
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr) hL.le)
        (mul_pos (sub_pos.mpr (lt_of_le_of_ne hl (Ne.symm ha))) hR)
  have he : (r-l)*value c₀ c₁ c₂ a = (r-a)*value c₀ c₁ c₂ l+(a-l)*value c₀ c₁ c₂ r +
      (r-l)*(-c₂)*((a-l)*(r-a)) := by
    unfold value
    ring
  have h := lt_of_lt_of_le hi (le_add_of_nonneg_right hn)
  rw [← he] at h
  exact pos_of_mul_pos_right h (sub_nonneg.mpr hlr.le)

/-- A nonnegative root below one lies below any positive lower cutoff with a positive value. -/
theorem lower (c₀ c₁ c₂ a t : ℝ) (h₁ : 0 ≤ c₁) (ha : 0 ≤ a) (ha₁ : a < 1)
    (ht₀ : 0 ≤ t) (ht₁ : t < 1) (hOne : 0 < value c₀ c₁ c₂ 1) (hCut : 0 < value c₀ c₁ c₂ t)
    (hq : value c₀ c₁ c₂ a = 0) : a < t ∧ c₀ ≤ 0 := by
  rcases le_total 0 c₂ with hc|hc
  · refine ⟨?_,?_⟩
    · by_contra! h
      linarith only [hCut,mono c₀ c₁ c₂ h₁ hc ht₀ h,hq]
    · have hm := mono c₀ c₁ c₂ h₁ hc le_rfl ha
      simpa [value] using (show value c₀ c₁ c₂ 0 ≤ 0 from hq ▸ hm)
  · refine ⟨?_,?_⟩
    · by_contra! h
      linarith only [concave_pos c₀ c₁ c₂ hc h ha₁.le ht₁ hCut hOne,hq]
    · by_contra! h
      have hp : 0 < value c₀ c₁ c₂ 0 := by simpa [value] using h
      linarith only [concave_pos c₀ c₁ c₂ hc ha ha₁.le zero_lt_one hp hOne,hq]

/-- A root above one occurs beyond any higher cutoff with a positive value. -/
theorem higher (c₀ c₁ c₂ a t : ℝ) (h₁ : 0 ≤ c₁) (ha₁ : 1 < a)
    (ht : 1 < t) (hOne : 0 < value c₀ c₁ c₂ 1) (hCut : 0 < value c₀ c₁ c₂ t)
    (hq : value c₀ c₁ c₂ a = 0) : c₂ < 0 ∧ t < a := by
  have hc : c₂ < 0 := by
    by_contra! h
    linarith only [hOne,mono c₀ c₁ c₂ h₁ h zero_le_one ha₁.le,hq]
  refine ⟨hc,?_⟩
  by_contra! h
  linarith only [concave_pos c₀ c₁ c₂ hc.le ha₁.le h ht hOne hCut,hq]

/-- A second quadratic is negative at a high root if its residual slope and cutoff are positive. -/
theorem residual_neg (q₀ q₁ q₂ d₀ d₁ d₂ a k l : ℝ)
    (hq : value q₀ q₁ q₂ a = 0) (hc : q₂ < 0)
    (hl : 0 < l) (ha : k < a*l)
    (hs : 0 < q₂*d₁-d₂*q₁)
    (ht : 0 < l*(q₂*d₀-d₂*q₀)+k*(q₂*d₁-d₂*q₁)) :
    value d₀ d₁ d₂ a < 0 := by
  have hp : 0 < l*((q₂*d₀-d₂*q₀)+a*(q₂*d₁-d₂*q₁)) := by
    have he := add_pos ht (mul_pos (sub_pos.mpr ha) hs)
    linarith only [he]
  have hp' := pos_of_mul_pos_right hp hl.le
  have he : q₂*value d₀ d₁ d₂ a = (q₂*d₀-d₂*q₀)+a*(q₂*d₁-d₂*q₁) := by
    unfold value at hq ⊢
    linear_combination d₂*hq
  rw [← he] at hp'
  exact neg_of_mul_pos_right hp' hc.le

end OMA.MDO4.Principal87Scalar
