import MDO4.TwoPrincipalTriangleBudget

/-! The two DCF caps admit three ordered charts using a common principal ratio. -/
namespace OMA.MDO4.CompactTriangleDCFCharts

open Matrix
open scoped BigOperators
open LaurentSection (Chart Represents scalarProduct)
open SectionExpression (Expr)
open FiveChamberCertificate (constant coordinate constant_value coordinate_value)
open FiveChamberCoordinates (power power_value)

abbrev Parameters := Fin 5 → ℝ
abbrev Coordinates := Fin 6 → ℝ

def unitPoint (x : Coordinates) : Coordinates := Function.update x 3 1

def ratio : Expr 5 := .add (constant 1) (coordinate 0)
def ratioDifference : Expr 5 := .mul (coordinate 0) (.add (constant 2) (coordinate 0))

def factors (j : Fin 3) : Fin 14 → Expr 5 :=
  ![coordinate 0, coordinate 1, coordinate 2, coordinate 3, coordinate 4, ratio,
    .add (constant 1) (coordinate 1), .add (constant 1) (.mul (constant 2) (coordinate 1)),
    if j = 0 then constant 1 else .add (power ratio 2) (coordinate 2),
    if j = 2 then constant 1 else .add (constant 1) (coordinate 2), ratioDifference,
    .add ratioDifference (coordinate 2), .add (constant 1) (coordinate 3),
    .add (constant 1) (coordinate 4)]

def numerators (j : Fin 3) : Fin 6 → Finset (Fin 14) :=
  ![{1,5}, {1}, {7,8}, ∅, if j = 0 then {3} else {3,7,8},
    if j = 0 then {4} else if j = 1 then {4,5,7} else {4,5,7,8}]

def denominators (j : Fin 3) : Fin 6 → Finset (Fin 14) :=
  ![{6}, {5,6}, if j = 2 then {1,5,6} else {1,5,6,9}, ∅,
    if j = 0 then ∅ else if j = 1 then {1,5,6,10,12} else {1,5,6,11,12},
    if j = 0 then ∅ else if j = 1 then {1,6} else {1,2,6,13}]

private def mask (I : Finset (Fin 14)) (i : Fin 14) : ℕ := if i ∈ I then 1 else 0

def chart (j : Fin 3) : Chart 6 5 14 :=
  ⟨factors j, mask ∘ numerators j, mask ∘ denominators j⟩

private theorem scalarProduct_mask (j : Fin 3) (z : Parameters) (I : Finset (Fin 14)) :
    scalarProduct (chart j) z (mask I) = ∏ i ∈ I, (factors j i).value z := by
  rw [scalarProduct, ← Finset.prod_subset (Finset.subset_univ I) (f := fun i =>
    ((chart j).factor i).value z ^ mask I i)]
  · apply Finset.prod_congr rfl
    intro i hi
    simp [mask, hi, chart]
  · intro i _ hi
    simp [mask, hi]

structure Domain (j : Fin 3) (z : Parameters) : Prop where
  ratio_nonneg : 0 ≤ z 0
  principal_pos : 0 < z 1
  reciprocal_nonneg : 0 ≤ z 2
  crossed_pos : 0 < z 3
  other_crossed_pos : 0 < z 4
  middle_ratio : j = 1 → 0 < z 0
  upper_reciprocal : j = 2 → 0 < z 2

theorem Domain.nonneg {j : Fin 3} {z : Parameters} (h : Domain j z) (i : Fin 5) : 0 ≤ z i := by
  fin_cases i
  · exact h.ratio_nonneg
  · exact h.principal_pos.le
  · exact h.reciprocal_nonneg
  · exact h.crossed_pos.le
  · exact h.other_crossed_pos.le

private theorem denominator_members : ∀ (j : Fin 3) (k : Fin 6) (i : Fin 14),
    i ∈ denominators j k → i = 1 ∨ i = 5 ∨ i = 6 ∨ i = 9 ∨ i = 12 ∨ i = 13 ∨
      (j = 1 ∧ i = 10) ∨ (j = 2 ∧ (i = 2 ∨ i = 11)) := by decide +kernel

private theorem factor_pos_of_mem {j : Fin 3} {z : Parameters} (hz : Domain j z)
    (k : Fin 6) (i : Fin 14) (h : i ∈ denominators j k) : 0 < (factors j i).value z := by
  have hs := hz.ratio_nonneg
  have hy := hz.principal_pos
  have hv := hz.reciprocal_nonneg
  have hd := hz.crossed_pos
  have hg := hz.other_crossed_pos
  rcases denominator_members j k i h with rfl | rfl | rfl | rfl | rfl | rfl | ⟨hj,rfl⟩ | ⟨hj,rfl | rfl⟩
  · simpa [factors, coordinate_value] using hy
  · simpa [factors, ratio, Expr.value, constant_value, coordinate_value] using
      add_pos_of_pos_of_nonneg zero_lt_one hs
  · simpa [factors, Expr.value, constant_value, coordinate_value] using
      add_pos_of_pos_of_nonneg zero_lt_one hy.le
  · by_cases h₂ : j = 2
    · simp [factors, h₂, constant_value]
    · simpa [factors, h₂, Expr.value, constant_value, coordinate_value] using
        add_pos_of_pos_of_nonneg zero_lt_one hv
  · simpa [factors, Expr.value, constant_value, coordinate_value] using
      add_pos_of_pos_of_nonneg zero_lt_one hd.le
  · simpa [factors, Expr.value, constant_value, coordinate_value] using
      add_pos_of_pos_of_nonneg zero_lt_one hg.le
  · have hs' := hz.middle_ratio hj
    have he : 0 < z 0*(2+z 0) := by positivity
    simpa [factors, ratioDifference, Expr.value, constant_value, coordinate_value] using he
  · simpa [factors, coordinate_value] using hz.upper_reciprocal hj
  · have hv' := hz.upper_reciprocal hj
    have he : 0 < z 0*(2+z 0)+z 2 := by positivity
    simpa [factors, ratioDifference, Expr.value, constant_value, coordinate_value] using he

theorem scale_pos {j : Fin 3} {z : Parameters} (hz : Domain j z) (w : Fin 14 → ℕ)
    (hw : ∀ i, w i ≠ 0 → ∃ k, i ∈ denominators j k) : 0 < scalarProduct (chart j) z w := by
  apply Finset.prod_pos
  intro i _
  by_cases hi : w i = 0
  · simp [hi]
  · obtain ⟨k,hk⟩ := hw i hi
    exact pow_pos (factor_pos_of_mem hz k i hk) _

private theorem represents {j : Fin 3} {x : Coordinates} {z : Parameters} (hz : Domain j z)
    (he : ∀ i, unitPoint x i * ∏ k ∈ denominators j i, (factors j k).value z =
      ∏ k ∈ numerators j i, (factors j k).value z) : Represents (chart j) (unitPoint x) z where
  positive i := by
    rw [show (chart j).denominator i = mask (denominators j i) by rfl, scalarProduct_mask]
    exact Finset.prod_pos (factor_pos_of_mem hz i)
  coordinate i := by
    rw [show (chart j).denominator i = mask (denominators j i) by rfl,
      show (chart j).numerator i = mask (numerators j i) by rfl, scalarProduct_mask, scalarProduct_mask]
    exact he i

private theorem logistic {p : ℝ} (hp : p < 1) :
    p/(1-p) / (1+p/(1-p)) = p := by
  have h : 1+p/(1-p) = 1/(1-p) := by field_simp [(sub_pos.mpr hp).ne']; ring
  rw [h]
  field_simp [(sub_pos.mpr hp).ne']

private theorem cap_rewrite {a c d u : ℝ} (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (hu : 0 < u)
    (h : a < u/c+u/d) : (a*c/u-1)*(a*d/u) < a*c/u := by
  have he : (u/c+u/d)*(c*d) = u*(c+d) := by field_simp [hc.ne',hd.ne']; ring
  have ht := mul_lt_mul_of_pos_right h (mul_pos hc hd)
  rw [he] at ht
  have he' : u^2*((a*c/u-1)*(a*d/u)-a*c/u) = a*(a*(c*d)-u*(c+d)) := by
    field_simp [hu.ne']; ring
  have hneg : u^2*((a*c/u-1)*(a*d/u)-a*c/u) < 0 := by
    rw [he']
    exact mul_neg_of_pos_of_neg ha (sub_neg.mpr ht)
  exact sub_neg.mp (neg_of_mul_neg_right hneg (sq_nonneg u))

private theorem below_cap {x t r : ℝ} (hx : 0 < x) (hr : 0 < r) (h : x*r < t) :
    ∃ y > 0, x*r*(1+y) = y*t := by
  refine ⟨x*r/(t-x*r),div_pos (mul_pos hx hr) (sub_pos.mpr h),?_⟩
  field_simp [(sub_pos.mpr h).ne']
  ring

/-- The three possibilities compare `ca/(1-ab)` with `1` and `a/b`. -/
theorem covers (x : Coordinates) (hx : ∀ i, 0 < x i) (ho : x 1 ≤ x 0)
    (h : TwoPrincipalTriangleBudget.Caps x) :
    ∃ (j : Fin 3) (z : Parameters), Domain j z ∧ Represents (chart j) (unitPoint x) z := by
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 4
  let g := x 5
  have ha : 0 < a := hx 0
  have hb : 0 < b := hx 1
  have hc : 0 < c := hx 2
  have hd : 0 < d := hx 4
  have hg : 0 < g := hx 5
  let u := 1-a*b
  have hu : 0 < u := h.slack_pos
  let p := Real.sqrt (a*b)
  have hp : 0 < p := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hp₂ : p^2 = a*b := Real.sq_sqrt (mul_nonneg ha.le hb.le)
  have hp₁ : p < 1 := (sq_lt_sq₀ hp.le zero_le_one).mp (by simpa only [hp₂,one_pow] using sub_pos.mp hu)
  let r := a/p
  have hr : 1 ≤ r := (le_div_iff₀ hp).mpr (by
    rw [one_mul, ← sq_le_sq₀ hp.le ha.le, hp₂]
    nlinarith only [mul_le_mul_of_nonneg_left ho ha.le])
  have hrp : 0 < r := zero_lt_one.trans_le hr
  have hap : a = p*r := by unfold r; field_simp [hp.ne']
  have habr : a = b*r^2 := by
    change a = b*(a/p)^2
    rw [div_pow, hp₂]
    field_simp [ha.ne',hb.ne']
  let s := r-1
  let y := p/(1-p)
  have hs : 0 ≤ s := sub_nonneg.mpr hr
  have hy : 0 < y := div_pos hp (sub_pos.mpr hp₁)
  have hyD : 0 < 1+y := by positivity
  have hrE : 1+s = r := by dsimp [s]; ring
  have hyE : p*(1+y) = y := by
    have hh := (div_eq_iff hyD.ne').mp (logistic hp₁)
    linear_combination -hh
  have haE : a*(1+y) = y*(1+s) := by rw [hrE,hap]; linear_combination r * hyE
  have hbr : b*r = p := by
    apply (mul_right_cancel₀ hrp.ne')
    calc
      b*r*r = b*r^2 := by ring
      _ = a := habr.symm
      _ = p*r := hap
  have hbE : b*((1+s)*(1+y)) = y := by
    calc
      _ = (b*r)*(1+y) := by rw [hrE]; ring
      _ = _ := by rw [hbr,hyE]
  have huE : u*(1+y)^2 = 1+2*y := by
    calc
      _ = (1-p^2)*(1+y)^2 := by rw [hp₂]
      _ = (1+y)^2-(p*(1+y))^2 := by ring
      _ = _ := by rw [hyE]; ring
  let t := a*c/u
  let D := a*d/u
  let G := b*g/u
  have ht : 0 < t := div_pos (mul_pos ha hc) hu
  have hD : 0 < D := div_pos (mul_pos ha hd) hu
  have hG : 0 < G := div_pos (mul_pos hb hg) hu
  have capD : D*(t-1) < t := by simpa only [D,t,mul_comm] using cap_rewrite ha hc hd hu h.first
  have capG : G*(t-r^2) < t := by
    have he : b*c/u*r^2 = t := calc
      _ = (b*r^2)*c/u := by ring
      _ = _ := by rw [← habr]
    calc
      _ = ((b*c/u-1)*(b*g/u))*r^2 := by rw [← he]; dsimp only [G]; ring
      _ < b*c/u*r^2 := mul_lt_mul_of_pos_right (cap_rewrite hb hc hg hu h.second) (sq_pos_of_pos hrp)
      _ = _ := he
  have coreA : ∀ x' T : ℝ, a*x'/u = T → x'*(y*((1+s)*(1+y))) = (1+2*y)*T := by
    intro x' T hT
    calc
      _ = x'*(y*(1+s))*(1+y) := by ring
      _ = _ := by rw [← haE, ← huE, ← hT]; field_simp [hu.ne']
  have coreB : g*(y*(1+y)) = (1+s)*(1+2*y)*G := by
    calc
      _ = g*(b*((1+s)*(1+y))*(1+y)) := by rw [hbE]
      _ = _ := by rw [← huE]; dsimp only [G]; field_simp [hu.ne']
  have coreC := coreA c t rfl
  have coreD := coreA d D rfl
  by_cases hlo : t ≤ 1
  · let v := 1/t-1
    have hv : 0 ≤ v := sub_nonneg.mpr ((le_div_iff₀ ht).mpr (by simpa using hlo))
    have hvE : t*(1+v) = 1 := by dsimp [v]; field_simp [ht.ne']; ring
    let z : Parameters := ![s,y,v,d,g]
    have hz : Domain 0 z := ⟨hs,hy,hv,hd,hg,fun h => (by decide : (0 : Fin 3) ≠ 1) h |>.elim,
      fun h => (by decide : (0 : Fin 3) ≠ 2) h |>.elim⟩
    refine ⟨0,z,hz,represents hz ?_⟩
    intro i
    fin_cases i <;> simp [unitPoint,numerators,denominators,factors,ratio,ratioDifference,z,Expr.value,
      coordinate_value,constant_value]
    · simpa only [a,mul_comm] using haE
    · exact hbE
    · change c * (y * ((1+s) * ((1+y) * (1+v)))) = 1+2*y
      calc
        _ = ((1+2*y)*t)*(1+v) := by linear_combination (1+v)*coreC
        _ = _ := by rw [mul_assoc,hvE,mul_one]
    · rfl
    · rfl
  · have ht1 : 1 < t := lt_of_not_ge hlo
    by_cases hm : t ≤ r^2
    · let v := (r^2-t)/(t-1)
      have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hm) (sub_pos.mpr ht1).le
      have hs' : 0 < s := by
        apply lt_of_le_of_ne hs
        intro he
        have hR : r = 1 := by linarith only [hrE,he]
        rw [hR,one_pow] at hm
        exact (not_le_of_gt ht1) hm
      have hvE : t*(1+v) = r^2+v := by dsimp [v]; field_simp [(sub_pos.mpr ht1).ne']; ring
      have hRatio : s*(s+2) = r^2-1 := by rw [← hrE]; ring
      obtain ⟨δ,hδ,hδE⟩ := below_cap hD (sub_pos.mpr ht1) capD
      let z : Parameters := ![s,y,v,δ,G]
      have hz : Domain 1 z := ⟨hs,hy,hv,hδ,hG,fun _ => hs',
        fun h => (by decide : (1 : Fin 3) ≠ 2) h |>.elim⟩
      refine ⟨1,z,hz,represents hz ?_⟩
      intro i
      fin_cases i <;> simp [unitPoint,numerators,denominators,factors,ratio,ratioDifference,z,Expr.value,
        power_value,coordinate_value,constant_value]
      · simpa only [a,mul_comm] using haE
      · exact hbE
      · change c * (y * ((1+s) * ((1+y) * (1+v)))) = (1+2*y)*((1+s)^2+v)
        rw [hrE,← hvE,← hrE]
        linear_combination (1+v)*coreC
      · change d * (y * ((1+s) * ((1+y) * ((s*(2+s))*(1+δ))))) = δ*((1+2*y)*((1+s)^2+v))
        have e : D*(s*(2+s))*(1+δ) = δ*((1+s)^2+v) := by
          have hRec : s*(2+s) = (t-1)*(1+v) := by linear_combination hRatio - hvE
          rw [hrE, ← hvE, hRec]
          linear_combination (1+v)*hδE
        linear_combination ((s*(2+s))*(1+δ))*coreD+(1+2*y)*e
      · change g * (y * (1+y)) = G*((1+s)*(1+2*y))
        linear_combination coreB
    · have htR : r^2 < t := lt_of_not_ge hm
      let v := t-r^2
      have hv : 0 < v := sub_pos.mpr htR
      have hvE : r^2+v = t := by dsimp [v]; ring
      obtain ⟨δ,hδ,hδE⟩ := below_cap hD (sub_pos.mpr ht1) capD
      obtain ⟨γ,hγ,hγE⟩ := below_cap hG hv capG
      let z : Parameters := ![s,y,v,δ,γ]
      have hz : Domain 2 z := ⟨hs,hy,hv.le,hδ,hγ,
        fun h => (by decide : (2 : Fin 3) ≠ 1) h |>.elim,fun _ => hv⟩
      refine ⟨2,z,hz,represents hz ?_⟩
      intro i
      fin_cases i <;> simp [unitPoint,numerators,denominators,factors,ratio,ratioDifference,z,Expr.value,
        power_value,coordinate_value,constant_value]
      · simpa only [a,mul_comm] using haE
      · exact hbE
      · change c * (y * ((1+s) * (1+y))) = (1+2*y)*((1+s)^2+v)
        rw [show (1+s)^2+v=t by rw [hrE,hvE]]
        exact coreC
      · change d * (y * ((1+s) * ((1+y) * ((s*(2+s)+v)*(1+δ))))) = δ*((1+2*y)*((1+s)^2+v))
        rw [show (1+s)^2+v=t by rw [hrE,hvE]]
        have e : s*(2+s)+v = t-1 := by rw [← hvE, ← hrE]; ring
        rw [e]
        linear_combination ((t-1)*(1+δ))*coreD+(1+2*y)*hδE
      · change g * (y * (v * ((1+y) * (1+γ)))) = γ*((1+s)*((1+2*y)*((1+s)^2+v)))
        rw [show (1+s)^2+v=t by rw [hrE,hvE]]
        linear_combination (v*(1+γ))*coreB+((1+s)*(1+2*y))*hγE

end OMA.MDO4.CompactTriangleDCFCharts
