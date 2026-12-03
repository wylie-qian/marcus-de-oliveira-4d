import MDO4.PairedSingletonQuadratic
import MDO4.SixChamberTrianglePositivity

/-! The paired boundary occurs before any radial section root in the projected budget. -/

namespace OMA.MDO4.PairedSingletonBoundary

open Matrix PairedSingletonQuadratic SixChamberTriangleDomain
open SixChamberTriangleFactors (terms moving)
open SectionPolynomial (value)

private theorem size_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < size a b c := by unfold size; positivity

private theorem shrink_cost {a b c e r : ℝ} (hb : 0 < b) (hc : 0 < c) (ha : 0 < a)
    (he : 0 < e) (hr : 0 < r) (hle : r ≤ e) (h : Admissible a b c e) : Admissible a b c r := by
  have e₀ : e * merged a b c r = r * merged a b c e + (e-r)*(b+c) := by unfold merged; ring
  have e₁ (u v : ℝ) : e * shifted a u v r = r * shifted a u v e + (e-r)*((1+u)*(1+v+a)) := by
    unfold shifted
    ring
  constructor
  · apply nonneg_of_mul_nonneg_right _ he
    rw [e₀]
    exact add_nonneg (mul_nonneg hr.le h.merged_nonneg) (mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hb.le hc.le))
  · apply pos_of_mul_pos_right _ he.le
    rw [e₁]
    exact add_pos_of_pos_of_nonneg (mul_pos hr h.left_pos)
      (mul_nonneg (sub_nonneg.mpr hle) (by positivity))
  · apply pos_of_mul_pos_right _ he.le
    rw [e₁]
    exact add_pos_of_pos_of_nonneg (mul_pos hr h.right_pos)
      (mul_nonneg (sub_nonneg.mpr hle) (by positivity))

private theorem scaled_sqrt_bound {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    c*Real.sqrt (a*b*size a b c)*(1+(a+b)) ≤ size a b c*(a+b)*(1+c) := by
  let G := size a b c
  let s := a+b
  have hG : 0 < G := size_pos ha hb hc
  have hs : 0 < s := add_pos ha hb
  have hab : 0 < a*b := mul_pos ha hb
  have h₁s : 0 < 1+s := by positivity
  have h₁c : 0 < 1+c := by positivity
  have hG₁ : a*b ≤ G := by dsimp only [G,size]; nlinarith only [ha,hb,hc,mul_pos ha hc,mul_pos hb hc]
  have hG₂ : (1+s)*(1+c) ≤ G := by
    dsimp only [G,size,s]
    nlinarith only [hab]
  have hsq : c^2*(a*b)*(1+s)^2 ≤ G*s^2*(1+c)^2 := by
    by_cases hcs : c ≤ s
    · have hh : c*(1+s) ≤ s*(1+c) := by nlinarith only [hcs]
      have hp := (sq_le_sq₀ (mul_nonneg hc.le h₁s.le) (mul_nonneg hs.le h₁c.le)).mpr hh
      calc
        c^2*(a*b)*(1+s)^2 = (a*b)*(c*(1+s))^2 := by ring
        _ ≤ G*(s*(1+c))^2 := mul_le_mul hG₁ hp (sq_nonneg _) hG.le
        _ = G*s^2*(1+c)^2 := by ring
    · have hcs' : s ≤ c := le_of_not_ge hcs
      have hscale : (1+s)^2 ≤ G := by
        rw [pow_two]
        have ho : 1+s ≤ 1+c := by linarith only [hcs']
        exact (mul_le_mul_of_nonneg_left ho h₁s.le).trans hG₂
      have hbyp : a*b ≤ s^2 := by
        dsimp only [s]
        nlinarith only [sq_nonneg a,sq_nonneg b,hab]
      have hpow : c^2 ≤ (1+c)^2 := (sq_le_sq₀ hc.le h₁c.le).mpr (by linarith)
      calc
        c^2*(a*b)*(1+s)^2 ≤ ((1+c)^2*s^2)*G :=
          mul_le_mul (mul_le_mul hpow hbyp hab.le (sq_nonneg _)) hscale (sq_nonneg _) (by positivity)
        _ = G*s^2*(1+c)^2 := by ring
  change c*Real.sqrt (a*b*G)*(1+s) ≤ G*s*(1+c)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    (c*Real.sqrt (a*b*G)*(1+s))^2 = G*(c^2*(a*b)*(1+s)^2) := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
      ring
    _ ≤ G*(G*s^2*(1+c)^2) := mul_le_mul_of_nonneg_left hsq hG.le
    _ = (G*s*(1+c))^2 := by ring

private theorem positive_slope {a b c e F : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : 0 < e) (hF : 1 ≤ F) (h : 0 < shifted a c b e) :
    0 < size a b c*(e+F+c)-e*c*Real.sqrt (a*b*size a b c) := by
  let G := size a b c
  let s := a+b
  have hG : 0 < G := size_pos ha hb hc
  have hs : 0 < s := add_pos ha hb
  change 0 < G*(e+F+c)-e*c*Real.sqrt (a*b*G)
  have hmid := scaled_sqrt_bound ha hb hc
  change c*Real.sqrt (a*b*G)*(1+s) ≤ G*s*(1+c) at hmid
  have hcap : e*s*(1+c) < (e+F+c)*(1+s) := by
    have hcF := mul_nonneg (sub_nonneg.mpr hF) (show 0 ≤ 1+s by positivity)
    unfold shifted at h
    dsimp only [s] at hcF ⊢
    nlinarith only [h,hcF]
  have hleft := mul_le_mul_of_nonneg_left hmid he.le
  have hright := mul_lt_mul_of_pos_left hcap hG
  have hfin : (e*c*Real.sqrt (a*b*G))*(1+s) < (G*(e+F+c))*(1+s) := by
    linarith only [hleft,hright]
  exact sub_pos.mpr (lt_of_mul_lt_mul_right hfin (by positivity : 0 ≤ 1+s))

private theorem boundary_pos {a b c D e F : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : 0 < e) (hD : 1 ≤ D) (hF : 1 ≤ F) (h : Admissible a b c e)
    (hroot : pairedFactor a b c F = 0)
    (hthreshold : -discriminant a b c*F-c*linearHalf a b c = 2*c*Real.sqrt (a*b*size a b c)) :
    0 < value ![a,b,c,D-1,e,F-1] terms := by
  let G := size a b c
  have hG : 0 < G := size_pos ha hb hc
  have hF' : 0 < F := zero_lt_one.trans_le hF
  have hleft : 0 < midpoint a b c 1 e F := by
    by_contra! hn
    let A := 2*G*(1+b)*(F+c)
    let B := mixed a b c 1 F
    have ha' : 0 < A := by dsimp only [A]; positivity
    change A+e*B ≤ 0 at hn
    have hb' : B < 0 := by
      by_contra! hBn
      linarith only [ha',hn,mul_nonneg he.le hBn]
    let e₀ := A/(-B)
    have hden : 0 < -B := neg_pos.mpr hb'
    have h₀ : 0 < e₀ := div_pos ha' hden
    have h₁ : e₀ ≤ e := (div_le_iff₀ hden).mpr (by linarith only [hn])
    have heq : midpoint a b c 1 e₀ F = 0 := by
      change A+(A/(-B))*B = 0
      field_simp [hb'.ne]
      ring
    have hface := SixChamberTrianglePositivity.left_face_pos a b c e₀ (F-1)
      ha hb hc h₀ (sub_nonneg.mpr hF) (shrink_cost hb hc ha he h₀ h₁ h)
    have hs := square_identity a b c 0 e₀ (F-1)
    simp only [zero_add,sub_add_cancel,hroot,heq,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,sub_zero] at hs
    exact (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hG) hface).ne' hs
  have hderiv := positive_slope ha hb hc he hF h.right_pos
  have hline : midpoint a b c D e F = midpoint a b c 1 e F +
      (D-1)*(2*(G*(e+F+c)-e*c*Real.sqrt (a*b*G))) := by
    unfold PairedSingletonQuadratic.midpoint mixed
    dsimp only [G]
    linear_combination -(D-1)*e*hthreshold
  have hp : 0 < midpoint a b c D e F := by
    rw [hline]
    exact add_pos_of_pos_of_nonneg hleft (mul_nonneg (sub_nonneg.mpr hD) (by positivity))
  have hs := square_identity a b c (D-1) e (F-1)
  simp only [sub_add_cancel,hroot,mul_zero,zero_mul,sub_zero] at hs
  have hq : 0 < 4*G*value ![a,b,c,D-1,e,F-1] terms := hs.symm ▸ sq_pos_of_pos hp
  exact pos_of_mul_pos_right hq (mul_nonneg zero_le_four hG.le)

/-- Any positive radial root in the budget has strictly negative paired factor. -/
theorem pairedFactor_neg_of_root {a b c d e f : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (h : Admissible a b c e)
    (hq : value ![a,b,c,d,e,f] terms = 0) : pairedFactor a b c (f+1) < 0 := by
  by_contra! hn
  let x : Fin 6 → ℝ := ![a,b,c,d,e,f]
  have hx : ∀ i, 0 < x i := by
    intro i
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd | exact he | exact hf
  have hl := SixChamberTrianglePositivity.leading_neg_of_root x hx h hq
  change size a b c+e*discriminant a b c < 0 at hl
  have hG := size_pos ha hb hc
  have hH : discriminant a b c < 0 := neg_of_mul_neg_right (by linarith only [hl,hG]) he.le
  let χ := -discriminant a b c
  have hχ : 0 < χ := neg_pos.mpr hH
  let V := 2*c*Real.sqrt (a*b*size a b c)
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hV₂ : V^2 = 4*c^2*(a*b*size a b c) := by
    dsimp only [V]
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  let F := (V+c*linearHalf a b c)/χ
  have hF : χ*F-c*linearHalf a b c = V := by
    dsimp only [F]
    field_simp [hχ.ne']
    ring
  have hple : χ*(f+1)-c*linearHalf a b c ≤ V := by
    by_contra! hgt
    have hsq := (sq_lt_sq₀ hV (hV.trans hgt.le)).mpr hgt
    have hcompleted := completed a b c (f+1)
    change (χ*(f+1)-c*linearHalf a b c)^2 = _ at hcompleted
    rw [← hV₂] at hcompleted
    linarith only [hcompleted,hsq,mul_nonpos_of_nonpos_of_nonneg hH.le hn]
  have hFl : f+1 ≤ F := by
    apply le_of_mul_le_mul_left _ hχ
    linarith only [hF,hple]
  have hzero : pairedFactor a b c F = 0 := by
    have hcomp := completed a b c F
    change (χ*F-c*linearHalf a b c)^2 = _ at hcomp
    rw [hF,hV₂] at hcomp
    exact (mul_eq_zero.mp (by linarith only [hcomp] : discriminant a b c*pairedFactor a b c F = 0)).resolve_left hH.ne
  let t := (F-1)/f
  have ht : 1 ≤ t := (le_div_iff₀ hf).mpr (by linarith only [hFl])
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have htF : t*f = F-1 := div_mul_cancel₀ _ hf.ne'
  have hboundary := boundary_pos ha hb hc he (show 1 ≤ t*d+1 by have := mul_pos ht' hd; linarith)
    (by linarith only [hFl,hf]) h hzero hF
  have hz : 0 < value ![a,b,c,t*d,e,t*f] terms := by simpa only [add_sub_cancel_right,htF] using hboundary
  obtain ⟨z,hz₀⟩ := present x hx h hl
  have hshape : SignedRadialRoot.Shape (CrossedScalePolynomial.polynomial moving terms x) 3 :=
    hz₀ ▸ SixChamberTrianglePositivity.shape z
  have hEval : (CrossedScalePolynomial.polynomial moving terms x).eval 1 = 0 := by
    rw [CrossedScalePolynomial.eval_polynomial,CrossedScalePolynomial.scale_one]
    exact hq
  have hroot := SignedRadialRoot.root_eq hshape (by decide) zero_lt_one hEval
  have hs : CrossedScalePolynomial.scale moving x t = ![a,b,c,t*d,e,t*f] := by
    funext i
    fin_cases i <;> rfl
  have hPos : 0 < (CrossedScalePolynomial.polynomial moving terms x).eval t := by
    rw [CrossedScalePolynomial.eval_polynomial,hs]
    exact hz
  have hContr := (SignedRadialRoot.eval_pos_iff hshape (by decide) ht').mp hPos
  rw [hroot] at hContr
  exact (not_lt_of_ge ht) hContr

end OMA.MDO4.PairedSingletonBoundary
