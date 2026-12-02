import MDO4.CanonicalCrossedBudget

/-! Positivity of the seven mixed three-axis polynomials under the actual unitary budget. -/

namespace OMA.MDO4.ThreeAxisPositivity

open SpectralOrbit (Unitary4 principal_star_budget crossed_pair_cost_pos)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open CanonicalMatrixBudget (canonicalObstruction unitary_principal_product unitary_dcf_reciprocal)

noncomputable section

/-- Axes in the order of the seven mixed restrictions in `HoldenTriples.py`. -/
def mixedAxes : Fin 7 → Fin 3 → Fin 13 :=
  ![![0,1,2], ![0,1,3], ![0,1,7], ![0,1,9], ![3,4,9], ![0,3,9], ![0,9,10]]

/-- The signed factor of each mixed restriction, in the positive orientation of the checker. -/
def mixedFactor (t : Fin 7) (x y z : ℝ) : ℝ :=
  ![2*x*y*z-x*y-x*z-y*z+1,
    1+z-x*y,
    1-x*y,
    x*(x+1)*z-(x+z+1)*(x*y-1),
    x*y+x+y+z+1-x*y*z,
    x*x*z-x*y*z+x*y+x*z+x+y+z+1,
    (x*x+x+1)*(y+z)+x+1-(2*x*x-x-1)*y*z] t

private def multiplier (t : Fin 7) (x y z : ℝ) : ℝ :=
  ![4*(1+x)*(1+y)*(1+z),
    4*(1+x)*(1+y)*(1+z)^2,
    4*(1+x)*(1+y)*(1+z)^2,
    4*(1+y)*(1+z),
    4*(1+x)*(1+y)*(x*y+x+y+z+1),
    4*(1+y)*(1+y+z),
    4*(1+y)*(1+z)] t

/-- The explicit value of `mixed_polynomial` in the corresponding three ordinary coefficients. -/
def mixedPolynomial (t : Fin 7) (x y z : ℝ) : ℝ := multiplier t x y z * mixedFactor t x y z

private theorem three_principal_factor_pos {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hxstar : x*(y+z) < 1) (hystar : y*(x+z) < 1) (hzstar : z*(x+y) < 1) :
    0 < 2*x*y*z-x*y-x*z-y*z+1 := by
  by_cases hxx : 1/2 ≤ x
  · nlinarith only [hxstar, mul_nonneg (show 0 ≤ 2*x-1 by linarith only [hxx]) (mul_nonneg hy hz)]
  by_cases hyy : 1/2 ≤ y
  · nlinarith only [hystar, mul_nonneg (show 0 ≤ 2*y-1 by linarith only [hyy]) (mul_nonneg hx hz)]
  by_cases hzz : 1/2 ≤ z
  · nlinarith only [hzstar, mul_nonneg (show 0 ≤ 2*z-1 by linarith only [hzz]) (mul_nonneg hx hy)]
  have hsmall {a b : ℝ} (ha : a ≤ 1/2) (hb : b ≤ 1/2) (hb₀ : 0 ≤ b) : a*b ≤ 1/4 := calc
    a*b ≤ (1/2)*b := mul_le_mul_of_nonneg_right ha hb₀
    _ ≤ (1/2)*(1/2) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by norm_num
  nlinarith only [mul_nonneg (mul_nonneg hx hy) hz,
    hsmall (le_of_not_ge hxx) (le_of_not_ge hyy) hy,
    hsmall (le_of_not_ge hxx) (le_of_not_ge hzz) hz,
    hsmall (le_of_not_ge hyy) (le_of_not_ge hzz) hz]

private theorem principal_pair_budget {τ A B x y : ℝ} (hτ : 0 < τ) (hA : 0 ≤ A)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hAB : τ^2 ≤ A*B) (hcost : x*A+y*B < 2*τ) : x*y < 1 := by
  simpa using principal_star_budget (z := 0) hτ hA hx hy (le_refl 0) hAB hAB (by simpa using hcost)

private theorem crossed_pair_budget {τ A F G a d e : ℝ} (hA : 0 ≤ A) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hbound : 2*τ ≤ A+2*Real.sqrt A*(Real.sqrt F+Real.sqrt G)+2*Real.sqrt F*Real.sqrt G)
    (hcost : a*A+d*F+e*G < 2*τ) : 0 < (1+d)*(1+e)+a*(1-d*e) := by
  apply crossed_pair_cost_pos (A := Real.sqrt A) (F := Real.sqrt F) (G := Real.sqrt G) ha hd he
  · simpa only [Real.sq_sqrt hA] using hbound
  · simpa only [Real.sq_sqrt hA, Real.sq_sqrt hF, Real.sq_sqrt hG] using hcost

private theorem dcf_factor_pos {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hreciprocal : 0 < y → 0 < z → x < 1/y + 1/z) :
    0 < x*x*z-x*y*z+x*y+x*z+x+y+z+1 := by
  rcases hy.eq_or_lt with h | hy'
  · rw [← h]
    ring_nf
    positivity
  rcases hz.eq_or_lt with h | hz'
  · rw [← h]
    ring_nf
    positivity
  have hr := hreciprocal hy' hz'
  rw [div_add_div _ _ hy'.ne' hz'.ne', lt_div_iff₀ (mul_pos hy' hz')] at hr
  nlinarith only [hr, mul_nonneg hx hy, mul_nonneg hx hz, hx, mul_nonneg (mul_nonneg hx hx) hz]

/-- Positivity of the signed crossed-pair factor from the corresponding scalar cost bound. -/
theorem dff_factor_pos {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hbudget : 0 < (1+y)*(1+z)+x*(1-y*z)) :
    0 < (x*x+x+1)*(y+z)+x+1-(2*x*x-x-1)*y*z := by
  by_cases h₁ : x ≤ 1
  · have hd : 2*x*x-x-1 ≤ 0 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 2*x+1 by positivity)]
    have hp := mul_nonpos_of_nonpos_of_nonneg hd (mul_nonneg hy hz)
    have hbase : 0 < (x*x+x+1)*(y+z)+x+1 := by positivity
    linarith only [hp, hbase]
  let L := 2*(x+1)-(x-1)*(y+z)
  by_cases hL : 0 < L
  · have hd : 0 ≤ 2*x*x-x-1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h₁)))
        (show 0 ≤ 2*x+1 by positivity)]
    have hpos := mul_pos hL (show 0 < (2*x+1)*(y+z)+2 by positivity)
    dsimp only [L] at hpos
    nlinarith only [hpos, mul_nonneg hd (sq_nonneg (y-z))]
  · have hp := mul_pos (show 0 < 2*x+1 by positivity) hbudget
    have hn := mul_nonpos_of_nonneg_of_nonpos hx (le_of_not_gt hL)
    dsimp only [L] at hn
    nlinarith only [hp, hn]

/-- The signed factor of each mixed three-axis polynomial is strictly positive on the
canonical ordinary-cost budget of every complex unitary. -/
theorem mixedFactor_pos (U : Unitary4) (t : Fin 7) (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hcost : x*ordinaryCost (weight U) (mixedAxes t 0) +
      y*ordinaryCost (weight U) (mixedAxes t 1) + z*ordinaryCost (weight U) (mixedAxes t 2) <
        -expectation (weight U) exceptional) : 0 < mixedFactor t x y z := by
  let m := ordinaryCost (weight U)
  let τ := canonicalObstruction (weight U)
  have hm (i : Fin 13) : 0 ≤ m i := ordinaryCost_nonneg U i
  have h : x*m (mixedAxes t 0)+y*m (mixedAxes t 1)+z*m (mixedAxes t 2) < 2*τ := by
    dsimp only [m, τ, canonicalObstruction]
    linarith only [hcost]
  have hτ : 0 < τ := by
    linarith only [h, mul_nonneg hx (hm (mixedAxes t 0)), mul_nonneg hy (hm (mixedAxes t 1)),
      mul_nonneg hz (hm (mixedAxes t 2))]
  have h₀₁ : τ^2 ≤ m 0*m 1 := unitary_principal_product U 1 2 (by decide) (by decide) (by decide) hτ.le
  have hpair (i : Fin 13) (hb : x*m 0+y*m 1+z*m i < 2*τ) : x*y < 1 :=
    principal_pair_budget hτ (hm 0) hx hy h₀₁ (by linarith only [hb, mul_nonneg hz (hm i)])
  fin_cases t
  · change x*m 0+y*m 1+z*m 2 < 2*τ at h
    have h₀₂ : τ^2 ≤ m 0*m 2 := unitary_principal_product U 1 3 (by decide) (by decide) (by decide) hτ.le
    have h₁₂ : τ^2 ≤ m 1*m 2 := unitary_principal_product U 2 3 (by decide) (by decide) (by decide) hτ.le
    exact three_principal_factor_pos hx hy hz
      (principal_star_budget hτ (hm 0) hx hy hz h₀₁ h₀₂ h)
      (principal_star_budget hτ (hm 1) hy hx hz (by simpa only [mul_comm] using h₀₁) h₁₂
        (by linarith only [h]))
      (principal_star_budget hτ (hm 2) hz hx hy (by simpa only [mul_comm] using h₀₂)
        (by simpa only [mul_comm] using h₁₂) (by linarith only [h]))
  · change 0 < 1+z-x*y
    linarith only [hpair 3 h, hz]
  · exact sub_pos.mpr (hpair 7 h)
  · change 0 < x*(x+1)*z-(x+z+1)*(x*y-1)
    have hneg : (x+z+1)*(x*y-1) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (hpair 9 h))
    exact sub_pos.mpr (hneg.trans_le (by positivity))
  · have hb : z*m 9+x*m 3+y*m 4 < 2*τ := by
      change x*m 3+y*m 4+z*m 9 < 2*τ at h
      linarith only [h]
    have hm' : 2*τ ≤ m 9+2*Real.sqrt (m 9)*(Real.sqrt (m 3)+Real.sqrt (m 4)) +
        2*Real.sqrt (m 3)*Real.sqrt (m 4) := by
      have hc := CanonicalCrossedBudget.unitary_ccf U
      change 2*τ ≤ m 9+2*Real.sqrt (m 3)*Real.sqrt (m 4)+
        2*Real.sqrt (m 9)*(Real.sqrt (m 3)+Real.sqrt (m 4)) at hc
      linarith only [hc]
    have hf := crossed_pair_budget (hm 9) (hm 3) (hm 4) hz hx hy hm' hb
    change 0 < x*y+x+y+z+1-x*y*z
    nlinarith only [hf]
  · exact dcf_factor_pos hx hy hz (fun hy' hz' => unitary_dcf_reciprocal U x y z hx hy' hz' h)
  · exact dff_factor_pos hx hy hz
      (crossed_pair_budget (hm 0) (hm 9) (hm 10) hx hy hz (CanonicalCrossedBudget.unitary_dff U) h)

/-- All seven factored polynomial values are strictly positive under the original unitary
cost constraint, including the boundaries where ordinary coefficients vanish. -/
theorem mixedPolynomial_pos (U : Unitary4) (t : Fin 7) (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hcost : x*ordinaryCost (weight U) (mixedAxes t 0) +
      y*ordinaryCost (weight U) (mixedAxes t 1) + z*ordinaryCost (weight U) (mixedAxes t 2) <
        -expectation (weight U) exceptional) : 0 < mixedPolynomial t x y z := by
  have hm : 0 < multiplier t x y z := by
    fin_cases t <;> simp [multiplier] <;> positivity
  exact mul_pos hm (mixedFactor_pos U t x y z hx hy hz hcost)

end

end OMA.MDO4.ThreeAxisPositivity
