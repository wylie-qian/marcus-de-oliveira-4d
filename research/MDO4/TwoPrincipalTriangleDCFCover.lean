import MDO4.TwoPrincipalTriangleDCFCoordinates
import MDO4.TwoPrincipalTriangleBudget

/-! The two reciprocal cost constraints cover all ordered coefficients by six closed charts. -/

namespace OMA.MDO4.TwoPrincipalTriangleDCFCover

open LaurentSection (Represents)
open TwoPrincipalTriangleDCFCoordinates
open TwoPrincipalTriangleDCFData (chart anchors)
open TwoPrincipalTriangleBudget (Caps slack)
open SectionExpression (Expr)
open FiveChamberCertificate (constant coordinate constant_value coordinate_value)
open FiveChamberCoordinates (power power_value)

noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 26000000

private structure ChartCase (j : Fin 3) (x : Fin 6 → ℝ) (v D G : ℝ) : Prop where
  v_nonneg : 0 ≤ v
  active_pos : 0 < D
  passive_pos : 0 < G
  v_pos : j = 2 → 0 < v
  order_strict : j = 1 → x 1 < x 0
  c_eq : x 2 * (![x 0*(1+v),x 1+x 0*v,x 1] j) = slack x * (![1,1+v,1+v] j)
  d_eq : x 4 * (![1,(x 0-x 1)*(1+D),(x 0-x 1+x 0*v)*(1+D)] j) =
    slack x * (![D,(1+v)*D,(1+v)*D] j)
  g_eq : x 5 * (![1,1,x 1*v*(1+G)] j) = slack x * (![G,G,(1+v)*G] j)

private theorem odds (z u a p : ℝ) (hz : 0 < z) (hp : p < a)
    (h : a < p+u/z) : ∃ Z : ℝ, 0 < Z ∧ z*(a-p)*(1+Z) = u*Z := by
  let m := (a-p)*z
  have hm : 0 < m := mul_pos (sub_pos.mpr hp) hz
  have hk : m < u := (lt_div_iff₀ hz).mp (by linarith only [h])
  refine ⟨m/(u-m),div_pos hm (sub_pos.mpr hk),?_⟩
  rw [mul_comm z (a-p)]
  change m*(1+m/(u-m)) = u*(m/(u-m))
  field_simp [(sub_pos.mpr hk).ne']
  ring

private theorem classify (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i)
    (hc : Caps x) : ∃ (k : Fin 3) (v D G : ℝ), ChartCase k x v D G := by
  let u := slack x
  let p := u/x 2
  have hu : 0 < u := hc.slack_pos
  have hp : 0 < p := div_pos hu (hx 2)
  have hpC : x 2*p = u := by rw [mul_comm]; exact div_mul_cancel₀ _ (hx 2).ne'
  by_cases h₀ : x 0 ≤ p
  · let v := (p-x 0)/x 0
    have hV : x 0*(1+v) = p := by
      dsimp only [v]
      field_simp [(hx 0).ne']
      ring
    refine ⟨0,v,x 4/u,x 5/u,div_nonneg (sub_nonneg.mpr h₀) (hx 0).le,
      div_pos (hx 4) hu,div_pos (hx 5) hu,by intro h; omega,by intro h; omega,?_,?_,?_⟩
    · change x 2*(x 0*(1+v)) = u*1
      rw [hV,hpC,mul_one]
    · change x 4*1 = u*(x 4/u)
      field_simp [hu.ne']
    · change x 5*1 = u*(x 5/u)
      field_simp [hu.ne']
  have ha₀ : p < x 0 := lt_of_not_ge h₀
  obtain ⟨D,hD,hDeq⟩ := odds (x 4) u (x 0) p (hx 4) ha₀ hc.first
  by_cases h₁ : x 1 ≤ p
  · let v := (p-x 1)/(x 0-p)
    have hV : (x 0-p)*v = p-x 1 := mul_div_cancel₀ _ (sub_pos.mpr ha₀).ne'
    have hcV : x 1+x 0*v = p*(1+v) := by linear_combination hV
    have hdV : x 0-x 1 = (x 0-p)*(1+v) := by linear_combination -hV
    refine ⟨1,v,D,x 5/u,div_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr ha₀.le),hD,div_pos (hx 5) hu,
      by intro h; omega,fun _ => h₁.trans_lt ha₀,?_,?_,?_⟩
    · change x 2*(x 1+x 0*v) = u*(1+v)
      rw [hcV,← mul_assoc,hpC]
    · change x 4*((x 0-x 1)*(1+D)) = u*((1+v)*D)
      rw [hdV]
      linear_combination (1+v)*hDeq
    · change x 5*1 = u*(x 5/u)
      field_simp [hu.ne']
  · have hb₀ : p < x 1 := lt_of_not_ge h₁
    obtain ⟨G,hG,hGeq⟩ := odds (x 5) u (x 1) p (hx 5) hb₀ hc.second
    let v := (x 1-p)/p
    have hpV : p*v = x 1-p := mul_div_cancel₀ _ hp.ne'
    have hcV : x 1 = p*(1+v) := by linear_combination -hpV
    have hdV : x 0-x 1+x 0*v = (x 0-p)*(1+v) := by linear_combination hpV
    have hgV : x 1*v = (x 1-p)*(1+v) := by linear_combination hpV
    have hv : 0 < v := div_pos (sub_pos.mpr hb₀) hp
    refine ⟨2,v,D,G,hv.le,hD,hG,fun _ => hv,by intro h; omega,?_,?_,?_⟩
    · change x 2*x 1 = u*(1+v)
      nth_rw 1 [hcV]
      rw [← mul_assoc,hpC]
    · change x 4*((x 0-x 1+x 0*v)*(1+D)) = u*((1+v)*D)
      rw [hdV]
      linear_combination (1+v)*hDeq
    · change x 5*(x 1*v*(1+G)) = u*((1+v)*G)
      rw [hgV]
      linear_combination (1+v)*hGeq

private def Small (k : Fin 3) : Fin 6 := k.castLE (by decide)
private def Large (k : Fin 3) : Fin 6 := k.natAdd 3

private theorem small_realizes (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (horder : x 1 ≤ x 0)
    (ha : x 0 < 1) (k : Fin 3) (v D G : ℝ)
    (hk : ChartCase k x v D G) :
    ∃ z : Fin 6 → ℝ, (∀ i, 0 ≤ z i) ∧ Represents (chart (Small k)) x z ∧ 0 < (anchors (Small k)).value z := by
  let z : Fin 6 → ℝ := ![1/x 0-1,x 0/x 1-1,v,x 3,D,G]
  have hA : A z = 1/x 0 := by change 1+(1/x 0-1) = _; ring
  have hT : T z = x 0/x 1 := by change 1+(x 0/x 1-1) = _; ring
  have hAp : 0 < A z := hA ▸ div_pos zero_lt_one (hx 0)
  have hTp : 0 < T z := hT ▸ div_pos (hx 0) (hx 1)
  have zs : 0 < z 0 := sub_pos.mpr ((lt_div_iff₀ (hx 0)).mpr (by simpa using ha))
  have zt : 0 ≤ z 1 := sub_nonneg.mpr ((le_div_iff₀ (hx 1)).mpr (by simpa using horder))
  have hV : V z = 1+v := rfl
  have hVp : 0 < V z := add_pos_of_pos_of_nonneg zero_lt_one hk.v_nonneg
  have hEp : 0 < E z := add_pos zero_lt_one hk.active_pos
  have hFp : 0 < F z := add_pos zero_lt_one hk.passive_pos
  have hSp : 0 < S z := mul_pos (sq_pos_of_pos hAp) hTp
  have hAeq : x 0*A z = 1 := by rw [hA]; field_simp [(hx 0).ne']
  have hBeq : x 1*(A z*T z) = 1 := by rw [hA,hT]; field_simp [(hx 0).ne',(hx 1).ne']
  have hUeq : slack x * S z = W z := by
    unfold W S slack
    linear_combination -hAeq - x 0*A z * hBeq
  have hT' : T z = 1+z 1 := rfl
  have hE : E z = 1+D := rfl
  have hF : F z = 1+G := rfl
  have mulS {s r : ℝ} (h : s = slack x*r) : s*(A z)^2*T z = W z*r := by
    rw [h]
    change slack x*((A z)^2*T z) = W z at hUeq
    linear_combination r*hUeq
  have hz (i : Fin 6) : 0 ≤ z i := by
    fin_cases i
    · exact zs.le
    · exact zt
    · exact hk.v_nonneg
    · exact (hx 3).le
    · exact hk.active_pos.le
    · exact hk.passive_pos.le
  refine ⟨z,hz,?_,?_⟩
  · apply represents
    · intro i
      fin_cases k
      · change 0 < denominatorValue 0 z i
        fin_cases i
        · exact hAp
        · exact mul_pos hAp hTp
        · exact mul_pos (mul_pos hAp hTp) hVp
        · exact zero_lt_one
        · exact hSp
        · exact hSp
      · change 0 < denominatorValue 1 z i
        have ht : 0 < z 1 := sub_pos.mpr ((lt_div_iff₀ (hx 1)).mpr
          (by simpa using hk.order_strict rfl))
        fin_cases i
        · exact hAp
        · exact mul_pos hAp hTp
        · exact mul_pos hAp (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hTp.le hk.v_nonneg))
        · exact zero_lt_one
        · exact mul_pos (mul_pos ht hAp) hEp
        · exact hSp
      · change 0 < denominatorValue 2 z i
        have hv : 0 < z 2 := hk.v_pos rfl
        fin_cases i
        · exact hAp
        · exact mul_pos hAp hTp
        · exact hAp
        · exact zero_lt_one
        · exact mul_pos (mul_pos hAp hEp) (add_pos_of_nonneg_of_pos zt (mul_pos hTp hv))
        · exact mul_pos (mul_pos hv hAp) hFp
    · intro i
      have Hc := mulS hk.c_eq
      have Hd := mulS hk.d_eq
      have Hg := mulS hk.g_eq
      fin_cases k <;>
        simp only [Matrix.cons_val_zero',Matrix.cons_val_succ',← hV,← hE,← hF] at Hc Hd Hg
      · change x i*denominatorValue 0 z i = numeratorValue 0 z i
        fin_cases i
        · exact hAeq
        · exact hBeq
        · change x 2*(A z*T z*V z) = W z
          linear_combination Hc - x 2*A z*T z*V z*hAeq
        · exact mul_one (x 3)
        · change x 4*((A z)^2*T z) = D*W z
          linear_combination Hd
        · change x 5*((A z)^2*T z) = G*W z
          linear_combination Hg
      · change x i*denominatorValue 1 z i = numeratorValue 1 z i
        fin_cases i
        · exact hAeq
        · exact hBeq
        · change x 2*(A z*(1+T z*v)) = V z*W z
          linear_combination Hc - x 2*A z*hBeq - x 2*A z*T z*v*hAeq
        · exact mul_one (x 3)
        · change x 4*(z 1*A z*E z) = D*V z*W z
          linear_combination Hd - x 4*E z*A z*T z*hAeq + x 4*E z*A z*hBeq - x 4*E z*A z*hT'
        · change x 5*((A z)^2*T z) = G*W z
          linear_combination Hg
      · change x i*denominatorValue 2 z i = numeratorValue 2 z i
        fin_cases i
        · exact hAeq
        · exact hBeq
        · change x 2*A z = V z*W z
          linear_combination Hc - x 2*A z*hBeq
        · exact mul_one (x 3)
        · change x 4*(A z*E z*(z 1+T z*v)) = D*V z*W z
          linear_combination Hd - x 4*E z*A z*T z*(1+v)*hAeq + x 4*E z*A z*hBeq - x 4*E z*A z*hT'
        · change x 5*(v*A z*F z) = G*V z*W z
          linear_combination Hg - x 5*A z*F z*v*hBeq
  · fin_cases k
    · change 0 < (coordinate 0 : Expr 6).value z
      simpa only [coordinate_value] using zs
    · change 0 < (Expr.mul (power (coordinate 1) 2) (coordinate 4)).value z
      simp only [Expr.value,power_value,coordinate_value]
      have ht : 0 < z 1 := sub_pos.mpr ((lt_div_iff₀ (hx 1)).mpr (by simpa using hk.order_strict rfl))
      exact mul_pos (sq_pos_of_pos ht) hk.active_pos
    · change 0 < (Expr.mul (.mul (coordinate 0) (power (coordinate 2) 3)) (coordinate 5)).value z
      simp only [Expr.value,power_value,coordinate_value]
      exact mul_pos (mul_pos zs (pow_pos (hk.v_pos rfl) _)) hk.passive_pos

private theorem large_realizes (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (ha : 1 ≤ x 0)
    (hu : 0 < slack x) (k : Fin 3) (v D G : ℝ) (hk : ChartCase k x v D G) :
    ∃ z : Fin 6 → ℝ, (∀ i, 0 ≤ z i) ∧ Represents (chart (Large k)) x z ∧ 0 < (anchors (Large k)).value z := by
  let v' := if k = 0 then x 0*v else v
  let z : Fin 6 → ℝ := ![x 0-1,x 0*x 1/slack x,v',x 3,D,G]
  have hA : A z = x 0 := by change 1+(x 0-1) = _; ring
  have hT : T z = 1/slack x := by
    change 1+x 0*x 1/slack x = _
    field_simp [hu.ne']
    unfold slack
    ring
  have hAp : 0 < A z := hA ▸ hx 0
  have hTp : 0 < T z := hT ▸ div_pos zero_lt_one hu
  have ht : 0 < z 1 := div_pos (mul_pos (hx 0) (hx 1)) hu
  have hv' : 0 ≤ v' := by
    dsimp only [v']
    split
    · exact mul_nonneg (hx 0).le hk.v_nonneg
    · exact hk.v_nonneg
  have hVp : 0 < V z := add_pos_of_pos_of_nonneg zero_lt_one hv'
  have hEp : 0 < E z := add_pos zero_lt_one hk.active_pos
  have hFp : 0 < F z := add_pos zero_lt_one hk.passive_pos
  have hSp : 0 < S z := mul_pos (sq_pos_of_pos hAp) hTp
  have hU : slack x*T z = 1 := by rw [hT]; field_simp [hu.ne']
  have hB : x 1*(A z*T z) = z 1 := by
    rw [hA,hT]
    change x 1*(x 0*(1/slack x)) = x 0*x 1/slack x
    ring
  have hS : S z = x 0*(A z*T z) := by unfold S; rw [← hA]; ring
  have hJp : 0 < J z := by
    unfold J
    have h₁ : 1 ≤ (A z)^2 := by rw [hA]; nlinarith only [sq_nonneg (x 0-1),ha]
    have h₂ : T z ≤ S z := le_mul_of_one_le_left hTp.le h₁
    have h₃ : z 1 < T z := lt_add_of_pos_left _ zero_lt_one
    exact sub_pos.mpr (h₃.trans_le h₂)
  have hE : E z = 1+D := rfl
  have hF : F z = 1+G := rfl
  have zV : 0 ≤ z 2 := hv'
  have mulT {s r : ℝ} (h : s = slack x*r) : s*T z = r := by
    rw [h]
    linear_combination r*hU
  have mulAT {s r : ℝ} (h : s = slack x*r) : s*(A z*T z) = A z*r := by
    rw [h]
    linear_combination A z*r*hU
  have hz (i : Fin 6) : 0 ≤ z i := by
    fin_cases i
    · exact sub_nonneg.mpr ha
    · exact ht.le
    · exact hv'
    · exact (hx 3).le
    · exact hk.active_pos.le
    · exact hk.passive_pos.le
  refine ⟨z,hz,?_,?_⟩
  · apply represents
    · intro i
      fin_cases k
      · change 0 < denominatorValue 3 z i
        fin_cases i
        · exact zero_lt_one
        · exact mul_pos hAp hTp
        · exact mul_pos hTp (add_pos_of_pos_of_nonneg hAp zV)
        · exact zero_lt_one
        · exact hTp
        · exact hTp
      · change 0 < denominatorValue 4 z i
        fin_cases i
        · exact zero_lt_one
        · exact mul_pos hAp hTp
        · exact add_pos_of_pos_of_nonneg ht (mul_nonneg hSp.le zV)
        · exact zero_lt_one
        · exact mul_pos hJp hEp
        · exact hTp
      · change 0 < denominatorValue 5 z i
        have hv : 0 < z 2 := hk.v_pos rfl
        fin_cases i
        · exact zero_lt_one
        · exact mul_pos hAp hTp
        · exact ht
        · exact zero_lt_one
        · exact mul_pos hEp (add_pos_of_pos_of_nonneg hJp (mul_nonneg hSp.le hv.le))
        · exact mul_pos (mul_pos ht hv) hFp
    · intro i
      fin_cases k
      · have C := mulT hk.c_eq
        have D' := mulT hk.d_eq
        have G' := mulT hk.g_eq
        change x i*denominatorValue 3 z i = numeratorValue 3 z i
        fin_cases i
        · exact (mul_one (x 0)).trans hA.symm
        · exact hB
        · change x 2*(T z*(A z+x 0*v)) = 1
          simp only [Matrix.cons_val_zero',hA] at C ⊢
          linear_combination C
        · exact mul_one (x 3)
        · change x 4*T z = D
          simpa only [Matrix.cons_val_zero',Matrix.cons_val_succ',mul_one] using D'
        · change x 5*T z = G
          simpa only [Matrix.cons_val_zero',Matrix.cons_val_succ',mul_one] using G'
      · have C := mulAT hk.c_eq
        have D' := mulAT hk.d_eq
        have G' := mulT hk.g_eq
        have hV : V z = 1+v := rfl
        change x i*denominatorValue 4 z i = numeratorValue 4 z i
        fin_cases i
        · exact (mul_one (x 0)).trans hA.symm
        · exact hB
        · change x 2*(z 1+S z*v) = A z*V z
          simp only [Matrix.cons_val_zero',Matrix.cons_val_succ',← hV] at C
          linear_combination C - x 2*hB + x 2*v*hS
        · exact mul_one (x 3)
        · change x 4*((S z-z 1)*E z) = D*A z*V z
          simp only [Matrix.cons_val_zero',Matrix.cons_val_succ',← hE,← hV] at D'
          linear_combination D' + x 4*E z*hB + x 4*E z*hS
        · change x 5*T z = G
          simpa only [Matrix.cons_val_zero',Matrix.cons_val_succ',mul_one] using G'
      · have C := mulAT hk.c_eq
        have D' := mulAT hk.d_eq
        have G' := mulAT hk.g_eq
        have hV : V z = 1+v := rfl
        change x i*denominatorValue 5 z i = numeratorValue 5 z i
        fin_cases i
        · exact (mul_one (x 0)).trans hA.symm
        · exact hB
        · change x 2*z 1 = A z*V z
          simp only [Matrix.cons_val_zero',Matrix.cons_val_succ',← hV] at C
          linear_combination C - x 2*hB
        · exact mul_one (x 3)
        · change x 4*(E z*(S z-z 1+S z*v)) = D*A z*V z
          simp only [Matrix.cons_val_zero',Matrix.cons_val_succ',← hE,← hV] at D'
          linear_combination D' + x 4*E z*hB + x 4*E z*(1+v)*hS
        · change x 5*(z 1*v*F z) = G*A z*V z
          simp only [Matrix.cons_val_zero',Matrix.cons_val_succ',← hF,← hV] at G'
          linear_combination G' - x 5*v*F z*hB
  · fin_cases k
    · change 0 < (constant 1 : Expr 6).value z
      norm_num
    · change 0 < (constant 1 : Expr 6).value z
      norm_num
    · change 0 < (Expr.mul (coordinate 4) (power (coordinate 5) 2)).value z
      simp only [Expr.value,power_value,coordinate_value]
      exact mul_pos hk.active_pos (sq_pos_of_pos hk.passive_pos)

/-- The closed endpoints (p=a), (p=b), and (a=1) belong to a reciprocal chart. -/
theorem covers (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (horder : x 1 ≤ x 0) (hc : Caps x) :
    ∃ (j : Fin 6) (z : Fin 6 → ℝ), (∀ i, 0 ≤ z i) ∧ Represents (chart j) x z ∧ 0 < (anchors j).value z := by
  obtain ⟨k,v,D,G,hk⟩ := classify x hx hc
  rcases lt_or_ge (x 0) 1 with ha|ha
  · exact ⟨Small k,small_realizes x hx horder ha k v D G hk⟩
  · exact ⟨Large k,large_realizes x hx ha hc.slack_pos k v D G hk⟩

end

end OMA.MDO4.TwoPrincipalTriangleDCFCover
