import MDO4.Row5Polynomial

/-! Positivity of the shared-singleton cubic from its principal and harmonic inequalities. -/
namespace OMA.MDO4.Row5Positivity

open Row5Polynomial

/-- The three strict principal star inequalities and their positive coefficients. -/
structure PrincipalBounds (a b c : ℝ) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  first : a*(b+c) < 1
  middle : b*(a+c) < 1
  third : c*(a+b) < 1

variable {a b c d e f : ℝ}

private theorem PrincipalBounds.swap (h : PrincipalBounds a b c) : PrincipalBounds c b a :=
  ⟨h.c_pos,h.b_pos,h.a_pos,by simpa [add_comm] using h.third,
    by simpa [add_comm] using h.middle,by simpa [add_comm] using h.first⟩

private theorem PrincipalBounds.pairs (h : PrincipalBounds a b c) : a*b < 1 ∧ a*c < 1 ∧ b*c < 1 := by
  exact ⟨by nlinarith only [h.first,mul_nonneg h.a_pos.le h.c_pos.le],
    by nlinarith only [h.first,mul_nonneg h.a_pos.le h.b_pos.le],
    by nlinarith only [h.middle,mul_nonneg h.a_pos.le h.b_pos.le]⟩

private theorem PrincipalBounds.sum_pairs (h : PrincipalBounds a b c) : pairSum a b c < 3/2 := by
  unfold pairSum
  nlinarith only [h.first,h.middle,h.third]

private theorem principal_pos (h : PrincipalBounds a b c) : 0 < principal a b c := by
  by_cases ha : (1/2:ℝ) ≤ a
  · unfold principal pairSum
    nlinarith only [h.first,mul_nonneg (mul_nonneg h.b_pos.le h.c_pos.le) (show 0 ≤ 2*a-1 by linarith only [ha])]
  by_cases hb : (1/2:ℝ) ≤ b
  · unfold principal pairSum
    nlinarith only [h.middle,mul_nonneg (mul_nonneg h.a_pos.le h.c_pos.le) (show 0 ≤ 2*b-1 by linarith only [hb])]
  by_cases hc : (1/2:ℝ) ≤ c
  · unfold principal pairSum
    nlinarith only [h.third,mul_nonneg (mul_nonneg h.a_pos.le h.b_pos.le) (show 0 ≤ 2*c-1 by linarith only [hc])]
  have hprod {x y : ℝ} (hy : 0 ≤ y) (hx' : x ≤ 1/2) (hy' : y ≤ 1/2) : x*y ≤ 1/4 := by
    calc
      _ ≤ (1/2:ℝ)*y := mul_le_mul_of_nonneg_right hx' hy
      _ ≤ (1/2:ℝ)*(1/2) := mul_le_mul_of_nonneg_left hy' (by norm_num)
      _ = _ := by norm_num
  unfold principal pairSum
  nlinarith only [hprod h.b_pos.le (le_of_lt (lt_of_not_ge ha)) (le_of_lt (lt_of_not_ge hb)),
    hprod h.c_pos.le (le_of_lt (lt_of_not_ge ha)) (le_of_lt (lt_of_not_ge hc)),
    hprod h.c_pos.le (le_of_lt (lt_of_not_ge hb)) (le_of_lt (lt_of_not_ge hc)),
    mul_nonneg (mul_nonneg h.a_pos.le h.b_pos.le) h.c_pos.le]

private theorem side_pos (h : PrincipalBounds a b c) : 0 ≤ side a b c := by
  have hB := sub_nonneg.mpr h.middle.le
  have hC := sub_nonneg.mpr h.third.le
  have ha := h.a_pos.le
  have hb := h.b_pos.le
  have hc := h.c_pos.le
  calc
    _ = a^2*(1+b*c)+a*((1-b*(a+c))+(1-c*(a+b))) := by unfold side; ring
    _ ≥ 0 := by positivity

private theorem center0_pos (h : PrincipalBounds a b c) : 0 ≤ center0 a b c := by
  have ha := h.a_pos.le
  have hb := h.b_pos.le
  have hc := h.c_pos.le
  have hAC := h.pairs.2.1.le
  have hw : a^2+c^2 ≤ (a+c)^2 := by nlinarith only [mul_nonneg ha hc]
  have h0 : 0 ≤ 1-b*(a+c) := sub_nonneg.mpr h.middle.le
  have h1 : 0 ≤ 4*(a+c)-2*b*(a^2+c^2)-(a*c)*(a+c) := by
    have hg := mul_le_mul_of_nonneg_left hw hb
    have hB := mul_le_mul_of_nonneg_left h.middle.le (add_nonneg ha hc)
    have hC := mul_le_mul_of_nonneg_right hAC (add_nonneg ha hc)
    nlinarith only [hg,hB,hC,add_nonneg ha hc]
  have h2 : 0 ≤ 2*(a^2+c^2)-(a*c)*(1+a*c) := by
    have hg := mul_le_mul_of_nonneg_left (show 1+a*c ≤ 2 by linarith only [hAC]) (mul_nonneg ha hc)
    nlinarith only [hg,sq_nonneg (a-c),mul_nonneg ha hc]
  unfold center0
  dsimp only
  positivity

private theorem top0_ge (h : PrincipalBounds a b c) : a^2+c^2 ≤ top0 a b c := by
  have ha := mul_nonneg h.a_pos.le (sub_nonneg.mpr h.pairs.2.2.le)
  unfold top0
  nlinarith only [ha,principal_pos h,h.c_pos]

private theorem rest0_pos (h : PrincipalBounds a b c) (he : 0 ≤ e) (hf : 0 ≤ f) :
    0 < rest0 a b c e f := by
  have ha := h.a_pos.le
  have hb := h.b_pos.le
  have hc := h.c_pos.le
  have hp := principal_pos h
  have ha' : 0 ≤ a-a*b*c := by nlinarith only [mul_nonneg ha (sub_nonneg.mpr h.pairs.2.2.le)]
  have hc' : 0 ≤ c-a*b*c := by nlinarith only [mul_nonneg hc (sub_nonneg.mpr h.pairs.1.le)]
  have hA : 0 ≤ 2+a-a*b := by linarith only [h.pairs.1,ha]
  have hC : 0 ≤ 2+c-b*c := by linarith only [h.pairs.2.2,hc]
  have hs := side_pos h
  have hs' := side_pos h.swap
  have hm := center0_pos h
  unfold rest0
  dsimp only
  positivity

private theorem q0_pos (h : PrincipalBounds a b c) (he : 0 ≤ e) (hf : 0 ≤ f) : 0 < q0 a b c e f := by
  have h0 := rest0_pos h he hf
  have hL := (add_nonneg (sq_nonneg a) (sq_nonneg c)).trans (top0_ge h)
  have hb := h.b_pos.le
  unfold q0
  positivity

private theorem side1_pos (h : PrincipalBounds a b c) : 0 ≤ side1 a b c := by
  have hz := mul_le_mul_of_nonneg_left h.first.le h.a_pos.le
  unfold side1
  nlinarith only [hz,h.sum_pairs,sq_nonneg a,h.a_pos,
    mul_nonneg (mul_nonneg h.a_pos.le h.b_pos.le) h.c_pos.le]

private theorem center1_pos (h : PrincipalBounds a b c) : 0 ≤ center1 a b c := by
  have hu : a^2+c^2 ≤ (a+c)^2 := by nlinarith only [mul_nonneg h.a_pos.le h.c_pos.le]
  have hv := mul_le_mul_of_nonneg_left hu h.b_pos.le
  have hs := add_nonneg h.a_pos.le h.c_pos.le
  have hw := mul_le_mul_of_nonneg_left h.middle.le hs
  unfold center1
  nlinarith only [hv,hw,h.middle,sq_nonneg a,sq_nonneg c,hs]

private theorem base1_nonneg (h : PrincipalBounds a b c) (he : 0 ≤ e) : 0 ≤ base1 a b c e := by
  have ha := h.a_pos.le
  have hb := h.b_pos.le
  have hc := h.c_pos.le
  have hS : 0 ≤ 3-2*pairSum a b c := by linarith only [h.sum_pairs]
  have h0 : 0 ≤ 3-2*pairSum a b c+3*a*b*c := by positivity
  have h1 := side1_pos h.swap
  unfold base1
  positivity

private theorem middle1_nonneg (h : PrincipalBounds a b c) (he : 0 ≤ e) : 0 ≤ middle1 a b c e := by
  have hc := h.c_pos.le
  have h0 := side1_pos h
  have h1 := center1_pos h
  have h2 : 0 ≤ c^2-c+2 := by nlinarith only [sq_nonneg (c-1/2)]
  unfold middle1
  positivity

private theorem lead1_ge (h : PrincipalBounds a b c) (he : 0 ≤ e) (hea : e ≤ a) :
    1+e ≤ lead1 a c e := by
  have h0 : 0 ≤ (a^2+1)*(1+c)-1 := by
    nlinarith only [h.c_pos,sq_nonneg a,mul_nonneg (sq_nonneg a) h.c_pos.le]
  by_cases hsc : a+c ≤ 1
  · have h1 : 0 ≤ a^2-a+1 := by nlinarith only [sq_nonneg (a-1/2)]
    unfold lead1
    nlinarith only [h0,mul_nonneg h1 he,mul_nonneg (sub_nonneg.mpr hsc) (sq_nonneg e)]
  · have h1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr (le_of_not_ge hsc)) he) (sub_nonneg.mpr hea)
    have h2 := mul_nonneg (sub_nonneg.mpr h.pairs.2.1.le) he
    unfold lead1
    nlinarith only [h0,h1,h2]

private theorem q1_capped (h : PrincipalBounds a b c) (he : 0 ≤ e) (hf : 0 ≤ f) (hea : e ≤ a) :
    0 ≤ q1 a b c e f-slack a b c*(1+e)*f^2 := by
  have h0 := base1_nonneg h he
  have h1 := mul_nonneg hf (middle1_nonneg h he)
  have hL := lead1_ge h he hea
  have hL0 : 0 ≤ lead1 a c e := by linarith only [hL,he]
  have h2 := mul_le_mul_of_nonneg_left hL (sq_nonneg f)
  have h3 : 0 ≤ b*(base1 a b c e+f*middle1 a b c e+f^2*lead1 a c e) := by
    have hb := h.b_pos.le
    positivity
  have hu : slack a b c ≤ 1 := by
    unfold slack
    exact sub_le_self _ (mul_nonneg h.a_pos.le (add_nonneg h.b_pos.le h.c_pos.le))
  have h4 := mul_le_mul_of_nonneg_right hu (show 0 ≤ (1+e)*f^2 by positivity)
  unfold q1
  nlinarith only [h0,h1,h2,h3,h4]

private theorem q1_small (h : PrincipalBounds a b c) (he : 0 ≤ e) (hf : 0 ≤ f) (hs : a+c ≤ 1) :
    0 ≤ q1 a b c e f := by
  have hb := h.b_pos.le
  have hc := h.c_pos.le
  have h0 := base1_nonneg h he
  have h1 := middle1_nonneg h he
  have hz := sub_nonneg.mpr hs
  have h2 : 0 ≤ a^2-a+2 := by nlinarith only [sq_nonneg (a-1/2)]
  unfold q1 lead1
  positivity

private theorem q1_upper (h : PrincipalBounds a b c) (he : 0 ≤ e) (hf : 0 ≤ f) (hs : 1 ≤ a+c) :
    0 ≤ q1 a b c e f+(1+b)*(a+c-1)*(e*f*crossed a c e f) := by
  have ha := h.a_pos.le
  have hb := h.b_pos.le
  have hc := h.c_pos.le
  have h0 := base1_nonneg h he
  have h1 := side1_pos h
  have h2 := center1_pos h
  have hs' := sub_nonneg.mpr hs
  have hp : 0 ≤ 2-a*c := by linarith only [h.pairs.2.1]
  calc
    _ = (1+b)*(base1 a b c e+
        f*((1+c)*side1 a b c+e*(center1 a b c+(a+c-1)*a*c)+e^2*(2-a*c))+
        f^2*((1+c)*(a^2+1)+e*(2-a*c))) := by
          unfold q1 middle1 lead1 crossed
          ring
    _ ≥ 0 := by positivity

private theorem base2_pos (h : PrincipalBounds a b c) : 0 ≤ base2 a b c := by
  have ha := h.a_pos.le
  have hb := h.b_pos.le
  have hc := h.c_pos.le
  let S := pairSum a b c
  have hS : 0 ≤ S := by unfold S pairSum; positivity
  have h0 : 0 ≤ 2-S := by linarith only [h.sum_pairs]
  have h1 : 0 ≤ 2+S-S^2 := by
    have ht := mul_nonneg hS (sub_nonneg.mpr h.sum_pairs.le)
    nlinarith only [ht,h.sum_pairs]
  have h2 : 0 ≤ (a+b+c)*(2-S+a*b*c) := by positivity
  have h3 : 0 ≤ 3*(a*b*c) := by positivity
  unfold base2
  change 0 ≤ (a+b+c)*(2-S+a*b*c)+2+S-S^2+3*(a*b*c)
  linarith only [h1,h2,h3]

private theorem side2_pos (h : PrincipalBounds a b c) : 0 ≤ side2 a b c := by
  have hb := h.b_pos.le
  have hc := h.c_pos.le
  unfold side2
  positivity

private theorem q2_common (h : PrincipalBounds a b c) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hR : 0 ≤ crossed a c e f) : e*f*crossed a c e f ≤ q2 a b c e f := by
  have ha := h.a_pos.le
  have hb := h.b_pos.le
  have hc := h.c_pos.le
  have h0 := base2_pos h
  have h1 := side2_pos h
  have h2 := side2_pos h.swap
  have h3 : 0 ≤ head a b c := by unfold head; positivity
  have h4 : 0 ≤ head a b c+center2 a b c := by
    unfold head center2 pairSum
    nlinarith only [h.pairs.2.1,hb]
  apply sub_nonneg.mp
  calc
    _ = (1+e+f)*head a b c+e*f*(head a b c+center2 a b c)+(1+e+f)*crossed a c e f+
        base2 a b c+side2 c b a*e+side2 a b c*f := by
          unfold q2 q3
          ring
    _ ≥ 0 := by positivity

private theorem q3_common (h : PrincipalBounds a b c) (hR : 0 ≤ crossed a c e f) :
    0 ≤ q3 a b c e f := by
  have ha := h.a_pos.le
  have hb := h.b_pos.le
  have hc := h.c_pos.le
  unfold q3 head
  positivity

private theorem mixed_pos (h : PrincipalBounds a b c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hea : e ≤ a) (hcf : c ≤ f) (hcost : 0 ≤ cost a b c d f) :
    0 < value a b c d e f := by
  let A := 2*a*b+c^2*(1+a+b)+c*(a+b)+2*(1+a+b)
  let H := a^2*(1+b+c)+3*a*(b+c)+2*b*c+2*b+2*c
  let N := a*(b+c)-a+2*b-c+2
  let r2 := base2 a b c+head a b c+a*c+e*A+e^2*(f+1)*(f-c)+f*(H+e*N+e*f)
  let r3 := head a b c+a*c-slack a b c-c*e+e*f
  have ha := h.a_pos.le
  have hb := h.b_pos.le
  have hc := h.c_pos.le
  have h2eq : q2 a b c e f-slack a b c*(2+e)*f+a*(1+e)*f^2 = r2 := by
    dsimp only [r2,A,H,N]
    unfold q2 q3 head side2 center2 pairSum crossed slack
    ring
  have h3eq : q3 a b c e f-slack a b c+a*f = r3 := by
    dsimp only [r3]
    unfold q3 crossed
    ring
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hHN : 0 ≤ H+a*N := by
    calc
      _ = 2*a^2*(b+c)+5*a*b+2*a*c+2*b*c+2*b+2*c+2*a := by dsimp [H,N]; ring
      _ ≥ 0 := by positivity
  have hHE : 0 ≤ H+e*N := by
    rcases le_total 0 N with hn | hn
    · exact add_nonneg hH (mul_nonneg he hn)
    · exact hHN.trans (by
        have hp := mul_le_mul_of_nonpos_right hea hn
        linarith only [hp])
  have hr2 : 0 ≤ r2 := by
    have h0 := base2_pos h
    have h1 : 0 ≤ head a b c := by unfold head; positivity
    have h2 : 0 ≤ f-c := sub_nonneg.mpr hcf
    have h3 : 0 ≤ A := by dsimp [A]; positivity
    dsimp only [r2]
    positivity
  have hr3 : 0 ≤ r3 := by
    have h0 := mul_le_mul_of_nonneg_left hea hc
    have h1 : 0 ≤ head a b c-slack a b c := by
      calc
        _ = a+b+c+a*b+b*c+a*(b+c) := by unfold head slack; ring
        _ ≥ 0 := by positivity
    dsimp only [r3]
    nlinarith only [h0,h1,mul_nonneg he hf]
  have hEq : value a b c d e f = q0 a b c e f+d*(q1 a b c e f-slack a b c*(1+e)*f^2)+
      d^2*r2+d^3*r3+d*(d+(1+e)*f)*cost a b c d f := by
    rw [← h2eq, ← h3eq]
    unfold value cost
    ring
  rw [hEq]
  have hQ0 := q0_pos h he hf
  have hQ1 := q1_capped h he hf hea
  positivity

private theorem lower_pos (h : PrincipalBounds a b c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hea : e ≤ a) (hfc : f ≤ c) : 0 < value a b c d e f := by
  have hR : 0 ≤ crossed a c e f :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hea) (sub_nonpos.mpr hfc)
  have hQ0 := q0_pos h he hf
  have hQ1 : 0 ≤ q1 a b c e f := by
    have hu : 0 ≤ slack a b c := sub_nonneg.mpr h.first.le
    have ht : 0 ≤ slack a b c*(1+e)*f^2 := by positivity
    linarith only [q1_capped h he hf hea,ht]
  have hQ2 := (mul_nonneg (mul_nonneg he hf) hR).trans (q2_common h he hf hR)
  have hQ3 := q3_common h hR
  unfold value
  positivity

private theorem upper_pos (h : PrincipalBounds a b c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hae : a ≤ e) (hcf : c ≤ f) : 0 < value a b c d e f := by
  have hR : 0 ≤ crossed a c e f := mul_nonneg (sub_nonneg.mpr hae) (sub_nonneg.mpr hcf)
  have hRle : crossed a c e f ≤ e*f :=
    mul_le_mul (sub_le_self _ h.a_pos.le) (sub_le_self _ h.c_pos.le) (sub_nonneg.mpr hcf) he
  have hQ2 := q2_common h he hf hR
  have hQ3 := q3_common h hR
  let X := e*f*crossed a c e f
  let B := 1+b
  let L := top0 a b c
  let s := a+c
  have hX : 0 ≤ X := mul_nonneg (mul_nonneg he hf) hR
  by_cases hs : s ≤ 1
  · have hQ0 := q0_pos h he hf
    have hQ1 := q1_small h he hf hs
    have hQ2' := hX.trans hQ2
    unfold value
    positivity
  have hs' : 1 < s := lt_of_not_ge hs
  have hBpos : 0 ≤ B := by
    dsimp [B]
    exact add_nonneg zero_le_one h.b_pos.le
  have hLle : a^2+c^2 ≤ L := top0_ge h
  have hLpos := (add_nonneg (sq_nonneg a) (sq_nonneg c)).trans hLle
  have hb1 : b ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hs'.le h.b_pos.le
    linarith only [hh,h.middle]
  have hB : B ≤ 2 := by dsimp [B]; linarith only [hb1]
  have hdisc : 0 ≤ 4*L-B*(s-1)^2 := by
    have hss : (s-1)^2 ≤ s^2 := by nlinarith only [hs']
    have hBss := mul_le_mul_of_nonneg_left hss hBpos
    have hBs := mul_le_mul_of_nonneg_right hB (sq_nonneg s)
    have hcauchy : s^2 ≤ 2*(a^2+c^2) := by dsimp [s]; nlinarith only [sq_nonneg (a-c)]
    nlinarith only [hBss,hBs,hcauchy,hLle]
  have hsquares : 0 ≤ d^2-B*(s-1)*d+B*L := by
    nlinarith only [sq_nonneg (2*d-B*(s-1)),mul_nonneg hBpos hdisc]
  have h0 : B*L*X ≤ (1+b)*top0 a b c*e^2*f^2 := by
    have hr := mul_le_mul_of_nonneg_left hRle (mul_nonneg he hf)
    have ht := mul_le_mul_of_nonneg_left hr (mul_nonneg hBpos hLpos)
    dsimp only [B,L,X] at ht ⊢
    nlinarith only [ht]
  have h1 : -(B*(s-1)*X) ≤ q1 a b c e f := by
    have hr := q1_upper h he hf hs'.le
    dsimp only [B,s,X]
    linarith only [hr]
  have heq1 := mul_le_mul_of_nonneg_left h1 hd
  have heq2 := mul_le_mul_of_nonneg_left hQ2 (sq_nonneg d)
  have hterm := mul_nonneg hX hsquares
  unfold value q0
  nlinarith only [rest0_pos h he hf,h0,heq1,heq2,hterm,mul_nonneg (pow_nonneg hd 3) hQ3]

/-- The three principal stars and the two harmonic costs suffice for strict positivity. -/
theorem positive (h : PrincipalBounds a b c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (first : 0 ≤ cost a b c d f) (third : 0 ≤ cost c b a d e) : 0 < value a b c d e f := by
  rcases le_total e a with hea | hae
  · rcases le_total f c with hfc | hcf
    · exact lower_pos h hd he hf hea hfc
    · exact mixed_pos h hd he hf hea hcf first
  · rcases le_total c f with hcf | hfc
    · exact upper_pos h hd he hf hae hcf
    · have hex : value a b c d e f = value c b a d f e := Row5Polynomial.exchange ![a,b,c,d,e,f]
      rw [hex]
      exact mixed_pos h.swap hd hf he hfc hae third

end OMA.MDO4.Row5Positivity
