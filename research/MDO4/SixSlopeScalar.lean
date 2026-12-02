import MDO4.FiveChamberCosts

/-! The nonnegative slope of the six-axis section through the ordinary axis 7. -/
namespace OMA.MDO4.SixSlopeScalar

open FiveChamberCosts (joint crossed)

def slope {R : Type*} [CommRing R] (a b c e f : R) : R :=
  (c-(a+b))^2*e*f+(1+a)*(1+b)*(1+c)^2+
    e*((1+c)*(1+b+a*(a+b))+a-a*c^2)+f*((1+c)*(1+a+b*(a+b))+b-b*c^2)

private theorem last_cost {b c f s : ℝ} (hb : 0 ≤ b) (hc : 1 ≤ c) (hf : 0 ≤ f)
    (hs : 1 ≤ s) (hbc : b ≤ c) (hM : 0 ≤ c+1-s) (hT : 0 ≤ crossed f b c) :
    -b*c*(1+c) ≤ f*(1-b)*c*(c+1-s) := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  by_cases hb1 : b ≤ 1
  · have h := mul_nonneg (mul_nonneg (mul_nonneg hf (sub_nonneg.mpr hb1)) hc0) hM
    have h' : 0 ≤ b*c*(1+c) := by positivity
    linarith only [h,h']
  let K := (b-1)*(c+1-s)
  have hb1' : 1 < b := lt_of_not_ge hb1
  have hK : 0 ≤ K := mul_nonneg (sub_nonneg.mpr hb1'.le) hM
  have hbc' : 0 < b*c-1 := by
    nlinarith only [hb1',mul_nonneg hb (sub_nonneg.mpr hc)]
  have hbsq : 0 ≤ b^2-1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb1'.le) (add_nonneg hb zero_le_one)]
  have hK' : K*(1+b) ≤ b*(b*c-1) := by
    dsimp only [K]
    nlinarith only [sub_nonneg.mpr hbc,mul_nonneg hbsq (sub_nonneg.mpr hs)]
  have hF : f*(b*c-1) ≤ (1+b)*(1+c) := by
    unfold crossed at hT
    nlinarith only [hT]
  have hFc : K*f ≤ b*(1+c) := by
    apply le_of_mul_le_mul_right _ hbc'
    nlinarith only [mul_le_mul_of_nonneg_left hF hK,
      mul_le_mul_of_nonneg_right hK' (show 0 ≤ 1+c by positivity)]
  have h := mul_le_mul_of_nonneg_left hFc hc0
  dsimp only [K] at h
  nlinarith only [h]

set_option maxHeartbeats 3500000 in
/-- The DCF and CCF scalar costs imply nonnegativity of the affine coefficient. -/
theorem slope_nonneg {a b c e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hJ : 0 ≤ joint a c e) (hT : 0 ≤ crossed f b c) :
    0 ≤ slope a b c e f := by
  let s := a+b
  let S := (c-s)^2
  let C := (1+a)*(1+b)*(1+c)^2
  let E := (1+c)*(1+b+a*s)+a
  let F := (1+c)*(1+a+b*s)+b
  let J := joint a c e
  let T := crossed f b c
  change 0 ≤ J at hJ
  change 0 ≤ T at hT
  have hs : 0 ≤ s := add_nonneg ha hb
  have hS : 0 ≤ S := sq_nonneg _
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hEc : 0 ≤ E-c := by
    calc
      0 ≤ 1+(1+c)*(b+a*s)+a := by positivity
      _ = E-c := by dsimp only [E]; ring
  have hFc : 0 ≤ F-c := by
    calc
      0 ≤ 1+(1+c)*(a+b*s)+b := by positivity
      _ = F-c := by dsimp only [F]; ring
  let C₁ := (1+b)*(1+c)*(1+a)+a*c*(1+b+b*c)
  let C₂ := (1+b)*((1+a)*(1+2*c)+a*c^2)
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  by_cases hc1 : c ≤ 1
  · have h : 0 ≤ 1-c^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc1) (add_nonneg zero_le_one hc)]
    calc
      0 ≤ S*e*f+C+e*(E-a)+f*(F-b)+(a*e+b*f)*(1-c^2) := by
        have hE' : 0 ≤ E-a := by dsimp only [E]; rw [add_sub_cancel_right]; positivity
        have hF' : 0 ≤ F-b := by dsimp only [F]; rw [add_sub_cancel_right]; positivity
        positivity
      _ = slope a b c e f := by dsimp only [slope,S,C,E,F,s]; ring
  by_cases ha1 : 1 ≤ a
  · have h : 0 ≤ a-1 := sub_nonneg.mpr ha1
    calc
      0 ≤ S*e*f+C₁+e*(E-c)+f*(F-c)+c*J+c*T+c^2*(a-1) := by positivity
      _ = slope a b c e f := by dsimp only [slope,S,C₁,E,F,s,J,T,joint,crossed]; ring
  by_cases he1 : e ≤ 1
  · have h : 0 ≤ 1-e := sub_nonneg.mpr he1
    calc
      0 ≤ S*e*f+C₁+e*E+f*(F-c)+c*T+a*c^2*(1-e) := by positivity
      _ = slope a b c e f := by dsimp only [slope,S,C₁,E,F,s,T,crossed]; ring
  by_cases hf1 : f ≤ 1
  · have h : 0 ≤ 1-f := sub_nonneg.mpr hf1
    calc
      0 ≤ S*e*f+C₂+e*(E-c)+f*F+c*J+b*c^2*(1-f) := by positivity
      _ = slope a b c e f := by dsimp only [slope,S,C₂,E,F,s,J,joint]; ring
  by_cases hcb : c ≤ b
  · have hsc : 0 ≤ s-c := sub_nonneg.mpr (hcb.trans (le_add_of_nonneg_left ha))
    have hp : 0 ≤ (1+c)*(1+a)+b*s+b+b*c*(s-c) := by positivity
    have hf' : 0 ≤ F-b*c^2 := by dsimp only [F] at *; nlinarith only [hp]
    have hC' : 0 ≤ C-c^2 := by
      calc
        0 ≤ (1+a)*(1+b)*(1+2*c)+(a+b+a*b)*c^2 := by positivity
        _ = C-c^2 := by dsimp only [C]; ring
    calc
      0 ≤ S*e*f+(C-c^2)+e*(E-c)+f*(F-b*c^2)+c*J := by positivity
      _ = slope a b c e f := by dsimp only [slope,S,C,E,F,s,J,joint]; ring
  have hc' : 1 < c := lt_of_not_ge hc1
  have ha' : a < 1 := lt_of_not_ge ha1
  have hb' : b < c := lt_of_not_ge hcb
  have hsc : 0 ≤ 2*c-s := by dsimp only [s]; linarith only [hc',ha',hb']
  have hM : 0 ≤ c+1-s := by dsimp only [s]; linarith only [ha',hb']
  have h1a : 0 ≤ 1-a := sub_nonneg.mpr ha'.le
  have he' : 0 ≤ e-1 := sub_nonneg.mpr (lt_of_not_ge he1).le
  have hf' : 0 ≤ f-1 := sub_nonneg.mpr (lt_of_not_ge hf1).le
  have hbase : b*c*(1+c) ≤ C-S := by
    have h : 0 ≤ (1+a)*(1+b)+c*(2*(1+a)+b*(1+2*a))+a*(1+b)*c^2+s*(2*c-s) := by positivity
    dsimp only [C,S] at *
    nlinarith only [h]
  have hfb : -b*c*(1+c) ≤ f*(1-b)*c*(c+1-s) := by
    by_cases hb1 : 1 ≤ b
    · exact last_cost hb hc'.le hf (hb1.trans (le_add_of_nonneg_left ha)) hb'.le hM hT
    · have h1b : 0 ≤ 1-b := sub_nonneg.mpr (lt_of_not_ge hb1).le
      have hD : 0 ≤ b*c*(1+c) := by positivity
      have hE : 0 ≤ f*(1-b)*c*(c+1-s) := by positivity
      nlinarith only [hD,hE]
  have hA : 0 ≤ e*((1-a)*c*(c+1-s)+s^2+a*s+s+1) := by positivity
  have hB : 0 ≤ f*(s^2+b*s+s+1) := by positivity
  have hS' : 0 ≤ S*(e-1)*(f-1) := by positivity
  have hid : slope a b c e f = S*(e-1)*(f-1)+(C-S)+
      e*((1-a)*c*(c+1-s)+s^2+a*s+s+1)+f*(1-b)*c*(c+1-s)+f*(s^2+b*s+s+1) := by
    dsimp only [slope,S,C,s]
    ring
  rw [hid]
  linarith only [hbase,hfb,hA,hB,hS']

end OMA.MDO4.SixSlopeScalar
