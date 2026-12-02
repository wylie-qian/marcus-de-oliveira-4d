import MDO4.TwoPrincipalCycleCertificate

/-! Checked positive charts for the two-principal, four-cycle matching section. -/

namespace OMA.MDO4.TwoPrincipalCycleCharts

open Matrix
open LaurentSection (Chart Represents scalarProduct)
open SectionExpression (Expr)
open SectionPolynomial (Term value)
open FiveChamberCertificate (constant coordinate)
open scoped BigOperators

noncomputable section

open TwoPrincipalCycleCertificate
export TwoPrincipalCycleCertificate (axes terms moving part degree_bound)

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem tested_pos {n : ℕ} (w : ℕ) (e anchor : Expr n) (h : tested w e anchor = true)
    (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) (hAnchor : 0 < anchor.value z) : 0 < e.value z := by
  have hp := SectionExpression.nonneg_of_checkNonnegative w (.add e (.neg anchor)) h z hz
  change 0 ≤ e.value z + -(anchor.value z) at hp
  linarith only [hp,hAnchor]

private theorem checked_signed_pos {n m : ℕ} (c : Chart 6 n m) (D : Fin m → ℕ) (p : List (Term 6))
    (negative : Bool) (w : ℕ) (anchor : Expr n) (hCheck : checked c D p negative w anchor = true)
    (x : Fin 6 → ℝ) (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) (hr : Represents c x z)
    (hAnchor : 0 < anchor.value z) :
    0 < if negative then -(scalarProduct c z D * value x p) else scalarProduct c z D * value x p := by
  simp only [checked, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hCheck
  have h := tested_pos w _ _ hCheck.2 z hz hAnchor
  have he := LaurentSection.cleared_value c D p x z hr hCheck.1
  cases negative <;> simpa only [signedCleared, Bool.false_eq_true, if_false, if_true, Expr.value, he] using h

private theorem checked_pos {n m : ℕ} (c : Chart 6 n m) (D : Fin m → ℕ) (w : ℕ)
    (hc : checked c D terms false w (constant 1) = true) (x : Fin 6 → ℝ) (z : Fin n → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hr : Represents c x z) (hD : 0 ≤ scalarProduct c z D) :
    0 < value x terms := by
  have h := checked_signed_pos c D terms false w (constant 1) hc x z hz hr (by simp)
  exact pos_of_mul_pos_right h hD

private theorem full_tuple (x : Fin 6 → ℝ) : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by
  funext i
  fin_cases i <;> rfl

private theorem to_ratio (x : ℝ) (hx : x < 1) : x*(1+x/(1-x)) = x/(1-x) := by
  field_simp [(sub_pos.mpr hx).ne']
  ring

private theorem small_formula (a b c d e f : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (ha₁ : a < 1) (hb₁ : b < 1) :
    0 < value ![a,b,c,d,e,f] terms := by
  let A := a/(1-a)
  let B := b/(1-b)
  let z : Fin 6 → ℝ := ![A,B,c,d,e,f]
  have hA : 0 ≤ A := div_nonneg ha (sub_nonneg.mpr ha₁.le)
  have hB : 0 ≤ B := div_nonneg hb (sub_nonneg.mpr hb₁.le)
  have hz : ∀ i, 0 ≤ z i := by
    intro i
    fin_cases i
    · exact hA
    · exact hB
    · exact hc
    · exact hd
    · exact he
    · exact hf
  have hAeq : a*(1+A) = A := to_ratio a ha₁
  have hBeq : b*(1+B) = B := to_ratio b hb₁
  apply checked_pos smallChart ![0,0,0,0,0,0,2,2] 14 check_small _ z hz
  · constructor
    · intro i
      fin_cases i <;> norm_num [smallChart, scalarProduct, Fin.prod_univ_succ, z,
        Matrix.cons_val_succ', Matrix.cons_val_zero', Expr.value] <;> positivity
    · intro i
      fin_cases i <;> norm_num [smallChart, scalarProduct, Fin.prod_univ_succ, z,
        Matrix.cons_val_succ', Matrix.cons_val_zero', Expr.value] <;> first | exact hAeq | exact hBeq | rfl
  · norm_num [smallChart, scalarProduct, Fin.prod_univ_succ, z,
      Matrix.cons_val_succ', Matrix.cons_val_zero', Expr.value]
    positivity

/-- The section factor is positive whenever both principal coefficients are below one. -/
theorem small_pos (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (ha : x 0 < 1) (hb : x 1 < 1) :
    0 < value x terms := by
  rw [← full_tuple x]
  exact small_formula _ _ _ _ _ _ (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (hx 5) ha hb

private theorem band_formula (a b c d e f : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (ha : 1 ≤ a) (hband : a < 1+e+f) (hab : a*b < 1) :
    0 < value ![a,b,c,d,e,f] terms := by
  let S := 1+e+f
  let A := (a-1)/(S-a)
  let B := (a*b)/(1-a*b)
  let z : Fin 6 → ℝ := ![A,B,c,d,e,f]
  have hA : 0 ≤ A := div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hband.le)
  have hB : 0 ≤ B := div_nonneg (mul_nonneg (zero_le_one.trans ha) hb) (sub_nonneg.mpr hab.le)
  have hS : 0 < S := by dsimp [S]; positivity
  have hz : ∀ i, 0 ≤ z i := by
    intro i
    fin_cases i
    · exact hA
    · exact hB
    · exact hc
    · exact hd
    · exact he
    · exact hf
  have hden : S-a ≠ 0 := (sub_pos.mpr hband).ne'
  have hAeq : a*(1+A) = 1 + A*S := by
    dsimp only [A]
    field_simp [hden]
    ring
  have hBeq : a*b*(1+B) = B := to_ratio _ hab
  have hbEq : b*((1+B)*(1+A*S)) = B*(1+A) := calc
    _ = (a*b*(1+B))*(1+A) := by rw [← hAeq]; ring
    _ = _ := by rw [hBeq]
  apply checked_pos bandChart ![0,0,0,0,0,0,2,2,2] 19 check_band _ z hz
  · constructor
    · intro i
      fin_cases i <;> norm_num [bandChart, scalarProduct, Fin.prod_univ_succ, z, fixed6,
        Matrix.cons_val_succ', Matrix.cons_val_zero', Expr.value] <;> positivity
    · intro i
      fin_cases i <;> norm_num [bandChart, scalarProduct, Fin.prod_univ_succ, z, fixed6,
        Matrix.cons_val_succ', Matrix.cons_val_zero', Expr.value] <;> first | exact hAeq | exact hbEq | rfl
  · norm_num [bandChart, scalarProduct, Fin.prod_univ_succ, z, fixed6,
      Matrix.cons_val_succ', Matrix.cons_val_zero', Expr.value]
    positivity

private theorem edge_formula (b c d e f : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hab : (1+e+f)*b < 1) :
    0 < value ![1+e+f,b,c,d,e,f] terms := by
  let S := 1+e+f
  let B := (S*b)/(1-S*b)
  let z : Fin 6 → ℝ := ![0,B,c,d,e,f]
  have hS : 0 < S := by dsimp [S]; positivity
  have hB : 0 ≤ B := div_nonneg (mul_nonneg hS.le hb) (sub_nonneg.mpr hab.le)
  have hz : ∀ i, 0 ≤ z i := by
    intro i
    fin_cases i
    · exact le_rfl
    · exact hB
    · exact hc
    · exact hd
    · exact he
    · exact hf
  have hBeq : b*((1+B)*S) = B := calc
    _ = (S*b)*(1+B) := by ring
    _ = _ := to_ratio _ hab
  apply checked_pos edgeChart ![0,0,0,0,0,0,2,2] 17 check_edge _ z hz
  · constructor
    · intro i
      fin_cases i
      all_goals norm_num [edgeChart, scalarProduct, Fin.prod_univ_succ, z, fixed6,
        Matrix.cons_val_succ', Matrix.cons_val_zero', Expr.value]
      all_goals positivity
    · intro i
      fin_cases i <;> norm_num [edgeChart, scalarProduct, Fin.prod_univ_succ, z, fixed6,
        Matrix.cons_val_succ', Matrix.cons_val_zero', Expr.value] <;> first | exact hBeq | rfl
  · norm_num [edgeChart, scalarProduct, Fin.prod_univ_succ, z, fixed6,
      Matrix.cons_val_succ', Matrix.cons_val_zero', Expr.value]
    positivity

/-- The bounded chart includes both endpoints (a=1) and (a=1+e+f). -/
theorem band_pos (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (ha : 1 ≤ x 0) (hab : x 0*x 1 < 1)
    (hband : x 0 ≤ 1+x 4+x 5) : 0 < value x terms := by
  rw [← full_tuple x]
  rcases lt_or_eq_of_le hband with hlt | heq
  · exact band_formula _ _ _ _ _ _ (hx 1) (hx 2) (hx 3) (hx 4) (hx 5) ha hlt hab
  · have hp := edge_formula (x 1) (x 2) (x 3) (x 4) (x 5) (hx 1) (hx 2) (hx 3) (hx 4) (hx 5)
      (by rwa [← heq])
    have hxv : ![x 0,x 1,x 2,x 3,x 4,x 5] = ![1+x 4+x 5,x 1,x 2,x 3,x 4,x 5] := by
      funext i
      fin_cases i
      · exact heq
      all_goals rfl
    rwa [hxv]

def fixed (z : Fin 5 → ℝ) : ℝ := 1+z 3+z 4

def principal (z : Fin 5 → ℝ) : ℝ := fixed z+z 0

def secondPrincipal (z : Fin 5 → ℝ) : ℝ := z 1 / (principal z * (1+z 1))

private theorem fixed_value (z : Fin 5 → ℝ) : fixed5.value z = fixed z := by simp [fixed5, Expr.value, fixed]
private theorem upper_value (z : Fin 5 → ℝ) : upper.value z = principal z := by
  simp [upper, Expr.value, fixed_value, principal]
private theorem productDen_value (z : Fin 5 → ℝ) : productDen.value z = 1+z 1 := by simp [productDen, Expr.value]

def base (z : Fin 5 → ℝ) : Fin 6 → ℝ := ![principal z,secondPrincipal z,z 2,1,z 3,z 4]

def scale (z : Fin 5 → ℝ) (t : ℝ) : Fin 6 → ℝ := CrossedScalePolynomial.scale moving (base z) t

theorem scale_eq (z : Fin 5 → ℝ) (t : ℝ) :
    scale z t = ![principal z,secondPrincipal z,t*z 2,t,z 3,z 4] := by
  funext i
  fin_cases i <;> simp [scale, base, moving, CrossedScalePolynomial.scale]

theorem principal_pos (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i) : 0 < principal z := by
  unfold principal fixed
  exact add_pos (add_pos (add_pos zero_lt_one (hz 3)) (hz 4)) (hz 0)

private theorem productDen_pos (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i) : 0 < 1+z 1 :=
  add_pos zero_lt_one (hz 1)

theorem secondPrincipal_pos (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i) : 0 < secondPrincipal z :=
  div_pos (hz 1) (mul_pos (principal_pos z hz) (productDen_pos z hz))

private theorem base_represents (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i) : Represents highChart (base z) z := by
  have hp := principal_pos z hz
  have hd := productDen_pos z hz
  have hc : secondPrincipal z * (principal z*(1+z 1)) = z 1 :=
    div_mul_cancel₀ _ (mul_pos hp hd).ne'
  constructor
  · intro i
    fin_cases i
    all_goals norm_num [highChart, scalarProduct, Fin.prod_univ_succ,
      Matrix.cons_val_succ', Matrix.cons_val_zero', upper_value, productDen_value]
    all_goals positivity
  · intro i
    fin_cases i
    all_goals norm_num [highChart, scalarProduct, Fin.prod_univ_succ, base,
      Matrix.cons_val_succ', Matrix.cons_val_zero', upper_value, productDen_value]
    all_goals exact hc

private theorem high_scale_pos (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i) :
    0 < scalarProduct highChart z ![2,0,0,0,0,2] := by
  have hp := principal_pos z hz
  have hd := productDen_pos z hz
  norm_num [highChart, scalarProduct, Fin.prod_univ_succ,
    Matrix.cons_val_succ', Matrix.cons_val_zero', upper_value, productDen_value]
  positivity

private theorem positive_high_part (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i) (j w : ℕ)
    (h : checked highChart ![2,0,0,0,0,2] (part j) false w (constant 1) = true) :
    0 < value (base z) (part j) := by
  have hp := checked_signed_pos highChart _ _ false w (constant 1) h (base z) z (fun i => (hz i).le)
    (base_represents z hz) (by simp)
  exact pos_of_mul_pos_right hp (high_scale_pos z hz).le

theorem radial_signs (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i) :
    (∀ j < 3, 0 < value (base z) (part j)) ∧ value (base z) (part 4) < 0 := by
  constructor
  · intro j hj
    interval_cases j
    · exact positive_high_part z hz 0 13 check_high0
    · exact positive_high_part z hz 1 16 check_high1
    · exact positive_high_part z hz 2 17 check_high2
  · have hp : 0 < highestAnchor.value z := by
      simpa only [highestAnchor,Expr.value,FiveChamberCertificate.coordinate_value] using
        mul_pos (hz 0) (mul_pos (hz 2) (hz 2))
    have hn := checked_signed_pos highChart _ _ true 15 highestAnchor check_high4 (base z) z (fun i => (hz i).le)
      (base_represents z hz) hp
    exact neg_of_mul_neg_right (neg_pos.mp hn) (high_scale_pos z hz).le

def cutNum (z : Fin 5 → ℝ) : ℝ := fixed z + secondPrincipal z*(1+z 0)

def cutDen (z : Fin 5 → ℝ) : ℝ := z 0 * (1+z 2)

def cut (z : Fin 5 → ℝ) : ℝ := cutNum z / cutDen z

theorem cutDen_pos (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i) : 0 < cutDen z :=
  mul_pos (hz 0) (add_pos zero_lt_one (hz 2))

theorem cut_pos (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i) : 0 < cut z := by
  have hfixed : 0 < fixed z := add_pos (add_pos zero_lt_one (hz 3)) (hz 4)
  have hn : 0 < cutNum z := add_pos hfixed (mul_pos (secondPrincipal_pos z hz) (add_pos zero_lt_one (hz 0)))
  exact div_pos hn (cutDen_pos z hz)

private theorem lightProductDen_value (w : Fin 5 → ℝ) : lightProductDen.value w = (1+w 0)*(1+w 1) := by
  simp [lightProductDen, Expr.value, productDen_value]

private theorem lightCutNum_value (w : Fin 5 → ℝ) : lightCutNum.value w = fixed w*(1+w 1)+w 1 := by
  simp [lightCutNum, Expr.value, fixed_value, productDen_value]

private theorem lightCutDen_value (w : Fin 5 → ℝ) : lightCutDen.value w = (1+w 1)*w 0*(1+w 2) := by
  simp [lightCutDen, Expr.value, productDen_value]

private theorem light_cut_pos (w : Fin 5 → ℝ) (hw : ∀ i, 0 < w i) (b t : ℝ)
    (hb : b*((1+w 0)*(1+w 1)) = w 1)
    (ht : t*((1+w 1)*w 0*(1+w 2)) = fixed w*(1+w 1)+w 1) :
    0 < value ![principal w,b,t*w 2,t,w 3,w 4] terms := by
  have hp := mul_pos (add_pos zero_lt_one (hw 0)) (productDen_pos w hw)
  have hd := mul_pos (mul_pos (productDen_pos w hw) (hw 0)) (add_pos zero_lt_one (hw 2))
  have hm : (t*w 2)*((1+w 1)*w 0*(1+w 2)) = w 2*(fixed w*(1+w 1)+w 1) := by
    rw [← ht]
    ring
  have hRepr : Represents cutChart ![principal w,b,t*w 2,t,w 3,w 4] w := by
    constructor
    · intro i
      fin_cases i <;> norm_num [cutChart, scalarProduct, Fin.prod_univ_succ,
        Matrix.cons_val_succ', Matrix.cons_val_zero', upper_value, lightProductDen_value,
        lightCutNum_value, lightCutDen_value] <;> positivity
    · intro i
      fin_cases i <;> norm_num [cutChart, scalarProduct, Fin.prod_univ_succ,
        Matrix.cons_val_succ', Matrix.cons_val_zero', upper_value, lightProductDen_value,
        lightCutNum_value, lightCutDen_value] <;> first | exact hb | exact ht | exact hm
  have hD : 0 < scalarProduct cutChart w ![0,0,0,0,0,2,0,4] := by
    norm_num [cutChart, scalarProduct, Fin.prod_univ_succ,
      Matrix.cons_val_succ', Matrix.cons_val_zero', upper_value, lightProductDen_value,
      lightCutNum_value, lightCutDen_value]
    positivity
  have hAnchor : 0 < cutAnchor.value w := by
    simpa only [cutAnchor, Expr.value, FiveChamberCertificate.coordinate_value] using mul_pos (hw 0) (hw 2)
  have h := checked_signed_pos cutChart _ _ false 26 cutAnchor check_cut _ w
    (fun i => (hw i).le) hRepr hAnchor
  exact pos_of_mul_pos_right h hD.le

/-- At the unique possible zero of the height denominator the section factor is positive. -/
theorem q_at_cut_pos (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i) : 0 < value (scale z (cut z)) terms := by
  let b := secondPrincipal z
  let t := cut z
  have hb := secondPrincipal_pos z hz
  have hp := principal_pos z hz
  have hd := productDen_pos z hz
  have hB : b * (principal z*(1+z 1)) = z 1 := div_mul_cancel₀ _ (mul_pos hp hd).ne'
  have hB' : b * principal z < 1 := by
    have h : (b*principal z)*(1+z 1) < 1*(1+z 1) := by
      rw [mul_assoc, hB, one_mul]
      linarith only
    exact lt_of_mul_lt_mul_right h hd.le
  have h₁ : b*(1+z 0) < 1 := by
    refine (mul_le_mul_of_nonneg_left ?_ hb.le).trans_lt hB'
    unfold principal fixed
    linarith only [hz 3,hz 4]
  let B := b*(1+z 0)/(1-b*(1+z 0))
  let w : Fin 5 → ℝ := ![z 0,B,z 2,z 3,z 4]
  have hw : ∀ i, 0 < w i := by
    intro i
    fin_cases i
    · exact hz 0
    · exact div_pos (mul_pos hb (add_pos zero_lt_one (hz 0))) (sub_pos.mpr h₁)
    · exact hz 2
    · exact hz 3
    · exact hz 4
  have hbEq : b*(1+z 0)*(1+B) = B := to_ratio _ h₁
  have hDen : t*cutDen z = cutNum z := div_mul_cancel₀ _ (cutDen_pos z hz).ne'
  have ht : t*((1+w 1)*w 0*(1+w 2)) = fixed w*(1+w 1)+w 1 := by
    change t*((1+B)*z 0*(1+z 2)) = fixed z*(1+B)+B
    calc
      _ = (t*cutDen z)*(1+B) := by unfold cutDen; ring
      _ = _ := by rw [hDen, cutNum, add_mul]; change _ + b*(1+z 0)*(1+B) = _; rw [hbEq]
  rw [scale_eq]
  apply light_cut_pos w hw b t _ ht
  change b*((1+z 0)*(1+B)) = B
  rwa [← mul_assoc]

end

end OMA.MDO4.TwoPrincipalCycleCharts
