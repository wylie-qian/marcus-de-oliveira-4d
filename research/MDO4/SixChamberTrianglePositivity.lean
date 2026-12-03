import MDO4.SixChamberTriangleFactors

/-! The two outer crossed coordinates give a simple radial root throughout the negative leading region. -/

namespace OMA.MDO4.SixChamberTrianglePositivity

open Matrix Polynomial
open SixChamberTriangleData SixChamberTriangleDomain SixChamberTriangleFactors
open SectionPolynomial (Term value value_nonneg)
open SectionExpression (Expr)
open FiveChamberCertificate (constant_value coordinate_value sub_value scale_value)
open FiveChamberCoordinates (power_value)
open LaurentSection (Represents scalarProduct)
open scoped BigOperators Polynomial

noncomputable section

set_option maxRecDepth 14000
set_option maxHeartbeats 18000000

private def dc (a c e : ℝ) : ℝ := c+e-a*c*e
private def cc (b c e : ℝ) : ℝ := (1+b)*(1+c)+e*(1-b*c)

private def mix (a b c e : ℝ) : ℝ :=
  (1+b+c+e+b*c)*shifted a b c e+a*((c+a*e)*cc b c e+
    e*(c*(b-c)+b+1+e*(1+(b-1)*c)))

private theorem dc_pos {a b c e : ℝ} (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (h : 0 ≤ merged a b c e) : 0 < dc a c e := by
  have h₁ : (b+c)*dc a c e = c*merged a b c e+b*e := by unfold dc merged; ring
  apply pos_of_mul_pos_right _ (add_nonneg hb.le hc.le)
  rw [h₁]
  positivity

private theorem cc_pos {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 < e)
    (h : 0 < shifted a b c e) : 0 < cc b c e := by
  by_cases hf : 0 ≤ 1+b-b*e
  · unfold cc
    nlinarith only [mul_nonneg hc hf,hb,he]
  unfold shifted at h
  unfold cc
  nlinarith only [h,mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge hf)]

private theorem mix_pos {a b c e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (h : Admissible a b c e) : 0 < mix a b c e := by
  have helper {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hle : v ≤ u)
      (ht : 0 < shifted a u v e) : 0 < mix a u v e := by
    have hc₀ := cc_pos ha.le hu.le hv.le he ht
    have hdiff := sub_nonneg.mpr hle
    have hsmall : 0 ≤ 1+(u-1)*v := by
      nlinarith only [sq_nonneg (v-1/2),mul_nonneg hdiff hv.le]
    unfold mix
    positivity
  rcases le_total c b with hb'|hc'
  · exact helper hb hc hb' h.left_pos
  · rw [show mix a b c e = mix a c b e by unfold mix shifted cc; ring]
    exact helper hc hb hc' h.right_pos

private theorem dc_val (a c e : Expr 6) (x : Coordinates) :
    (dcExpr a c e).value x = dc (a.value x) (c.value x) (e.value x) := by
  simp only [dcExpr,sub_value,Expr.value,dc]

private theorem j_val (a b c e : Expr 6) (x : Coordinates) :
    (jExpr a b c e).value x = merged (a.value x) (b.value x) (c.value x) (e.value x) := by
  simp only [jExpr,sub_value,Expr.value,merged]

private theorem cc_val (b c e : Expr 6) (x : Coordinates) :
    (ccExpr b c e).value x = cc (b.value x) (c.value x) (e.value x) := by
  simp only [ccExpr,sub_value,Expr.value,constant_value,Int.cast_one,cc]

private theorem t_val (a b c e : Expr 6) (x : Coordinates) :
    (tExpr a b c e).value x = shifted (a.value x) (b.value x) (c.value x) (e.value x) := by
  simp only [tExpr,cc_val,cc,shifted,Expr.value]
  ring

private theorem mix_val (a b c e : Expr 6) (x : Coordinates) :
    (mixExpr a b c e).value x = mix (a.value x) (b.value x) (c.value x) (e.value x) := by
  simp only [mixExpr,mix,t_val,cc_val,sub_value,combination,Expr.value,constant_value,Int.cast_one,Int.cast_zero]
  ring

theorem l_val (a b c e : Expr 6) (x : Coordinates) :
    (lExpr a b c e).value x = leading (a.value x) (b.value x) (c.value x) (e.value x) := by
  simp only [lExpr,leading,size,discriminant,sub_value,scale_value,combination,Expr.value,
    power_value,constant_value,Int.cast_one,Int.cast_zero,Int.cast_ofNat]
  ring

private theorem sq_nonneg' (a b : Expr 6) (x : Coordinates) : 0 ≤ (squareDifference a b).value x := by
  simp only [squareDifference,power_value]
  exact sq_nonneg _

private theorem remainder_nonneg (x : Coordinates) (hx : ∀ i, 0 ≤ x i) (l : List (Term 6))
    (hl : l ∈ [remainder01,remainder11,remainder12,small02,largeRemainder02]) : 0 ≤ value x l :=
  value_nonneg x hx l (remainder_positive l hl)

private theorem reflected_value (x : Coordinates) (i j : Fin 3) :
    (rc j i).value x = (rc i j).value (x ∘ swap) := by
  have h := SectionExpression.value_eq_of_check 3 _ _ (reflected i j) x
  change value x (SectionEmbedding.liftTable swap (coefficients i j)) = (rc j i).value x at h
  rw [← h,SectionEmbedding.value_lift swap swap_injective]
  rfl

private theorem mirrored_pos (x : Coordinates) (hx : ∀ i, 0 < x i) (i : Fin 6) : 0 < (x ∘ swap) i := hx (swap i)

private theorem mirrored_cost (x : Coordinates) (h : Admissible (x 0) (x 1) (x 2) (x 4)) :
    Admissible ((x ∘ swap) 0) ((x ∘ swap) 1) ((x ∘ swap) 2) ((x ∘ swap) 4) := by
  refine ⟨?_,h.right_pos,h.left_pos⟩
  change 0 ≤ merged (x 0) (x 2) (x 1) (x 4)
  rw [show merged (x 0) (x 2) (x 1) (x 4) = merged (x 0) (x 1) (x 2) (x 4) by unfold merged; ring]
  exact h.merged_nonneg

private theorem mirrored_leading (x : Coordinates) :
    leading ((x ∘ swap) 0) ((x ∘ swap) 1) ((x ∘ swap) 2) ((x ∘ swap) 4) =
    leading (x 0) (x 1) (x 2) (x 4) := by
  change leading (x 0) (x 2) (x 1) (x 4) = _
  unfold leading size discriminant
  ring

private theorem q00_pos (x : Coordinates) (hx : ∀ i, 0 < x i) (h : Admissible (x 0) (x 1) (x 2) (x 4)) :
    0 < (rc 0 0).value x := by
  have he := SectionExpression.value_eq_of_check 3 _ _ q00_checked x
  rw [he]
  simp only [q00,Expr.value,mix_val,constant_value,coordinate_value,Int.cast_one]
  exact mul_pos (mul_pos (add_pos zero_lt_one (hx 1)) (add_pos zero_lt_one (hx 2)))
    (mix_pos (hx 0) (hx 1) (hx 2) (hx 4) h)

private theorem q01_nonneg (x : Coordinates) (hx : ∀ i, 0 < x i) (h : Admissible (x 0) (x 1) (x 2) (x 4)) :
    0 ≤ (rc 0 1).value x := by
  have he := SectionExpression.value_eq_of_check 3 _ _ q01_checked x
  rw [he]
  change 0 ≤ (low01 A B C E).value x+value x remainder01
  refine add_nonneg ?_ (remainder_nonneg x (fun i => (hx i).le) _ (by simp))
  simp only [low01,dc_val,t_val,mix_val,scale_value,combination,Expr.value,
    constant_value,coordinate_value,Int.cast_one,Int.cast_zero,Int.cast_ofNat]
  have hb := hx 1
  have hc := hx 2
  have hf := hx 4
  have ht := h.left_pos
  have hd := dc_pos hb hc hf h.merged_nonneg
  have hm := mix_pos (hx 0) hb hc hf h
  positivity

private theorem q11_nonneg (x : Coordinates) (hx : ∀ i, 0 < x i) (h : Admissible (x 0) (x 1) (x 2) (x 4)) :
    0 ≤ (rc 1 1).value x := by
  have he := SectionExpression.value_eq_of_check 3 _ _ q11_checked x
  have he' : (480:ℝ)*(rc 1 1).value x = (combination (diagLower A B C E)).value x+value x remainder11 := by
    simpa only [scale_value,Int.cast_ofNat,Expr.value] using he
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ)<480 by norm_num)
  rw [he']
  refine add_nonneg (combination_nonneg _ x ?_) (remainder_nonneg x (fun i => (hx i).le) _ (by simp))
  have ha := hx 0
  have hb := hx 1
  have hc := hx 2
  have hf := hx 4
  have ht := h.right_pos
  have hj := h.merged_nonneg
  have hd := dc_pos hb hc hf hj
  have hm := mix_pos ha hb hc hf h
  intro e helem
  simp only [diagLower,List.mem_cons,List.not_mem_nil,or_false] at helem
  rcases helem with helem|helem|helem|helem|helem|helem|helem|helem|helem|helem|helem|helem|
      helem|helem|helem|helem|helem|helem|helem|helem|helem <;>
    subst e <;> simp only [scale_value,Expr.value,dc_val,j_val,t_val,mix_val,coordinate_value,Int.cast_ofNat,
      squareDifference,power_value,sub_value] <;> positivity

private theorem q12_nonneg (x : Coordinates) (hx : ∀ i, 0 < x i) (h : Admissible (x 0) (x 1) (x 2) (x 4))
    (hl : 0 ≤ leading (x 0) (x 1) (x 2) (x 4)) : 0 ≤ (rc 1 2).value x := by
  have he := SectionExpression.value_eq_of_check 3 _ _ q12_checked x
  have he' : (4:ℝ)*(rc 1 2).value x = (low12 A B C E).value x+value x remainder12 := by
    simpa only [scale_value,Int.cast_ofNat,Expr.value] using he
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ)<4 by norm_num)
  rw [he']
  refine add_nonneg ?_ (remainder_nonneg x (fun i => (hx i).le) _ (by simp))
  simp only [low12,combination,scale_value,Expr.value,t_val,l_val,coordinate_value,constant_value,
    Int.cast_ofNat,Int.cast_one,Int.cast_zero]
  have hb := hx 1
  have hf := hx 4
  have ht := h.left_pos
  have hs := sq_nonneg' A C x
  positivity

private def eUpdate (x : Coordinates) (r : ℝ) : Coordinates := Function.update x 4 r

private theorem update_nonneg (x : Coordinates) (hx : ∀ i, 0 ≤ x i) {r : ℝ} (hr : 0 ≤ r) (i : Fin 6) :
    0 ≤ eUpdate x r i := by
  by_cases hi : i=4
  · subst i
    simpa [eUpdate] using hr
  · simpa only [eUpdate,Function.update_of_ne hi] using hx i

private theorem eRep_and_scale (mode : Bool) (x z : Coordinates) (hSame : ∀ i, i ≠ 4 → x i=z i)
    (h₄ : x 4 = if mode then z 4/(1+z 4) else 1+z 4) (hz : 0 ≤ z 4) :
    Represents (eChart mode) x z ∧ 0 < scalarProduct (eChart mode) z (eWidth mode) := by
  have hPos : 0 < 1+z 4 := add_pos_of_pos_of_nonneg zero_lt_one hz
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    cases mode <;> fin_cases i <;>
      norm_num [eChart,scalarProduct,Expr.value,Fin.prod_univ_succ,Matrix.cons_val_zero',Matrix.cons_val_succ']
    exact hPos
  · intro i
    by_cases hi : i = 4
    · subst i
      cases mode
      · change x 4 = 1+z 4 at h₄
        change x 4*scalarProduct (eChart false) z 0 =
          scalarProduct (eChart false) z ![0,0,0,0,0,0,1]
        simpa [eChart,scalarProduct,Expr.value,Fin.prod_univ_succ,Matrix.cons_val_zero',Matrix.cons_val_succ'] using h₄
      · change x 4 = z 4/(1+z 4) at h₄
        have h := ((div_eq_iff hPos.ne').mp h₄.symm).symm
        change x 4*scalarProduct (eChart true) z ![0,0,0,0,0,0,1] =
          scalarProduct (eChart true) z ![0,0,0,0,1,0,0]
        simpa [eChart,scalarProduct,Expr.value,Fin.prod_univ_succ,Matrix.cons_val_zero',Matrix.cons_val_succ'] using h
    · cases mode <;> fin_cases i <;>
        norm_num [eChart,scalarProduct,Expr.value,Fin.prod_univ_succ,Matrix.cons_val_zero',
          Matrix.cons_val_succ'] <;> first | exact hSame _ hi | exact (hi rfl).elim
  · cases mode <;> norm_num [eWidth,eChart,scalarProduct,Expr.value,Fin.prod_univ_succ,
      Matrix.cons_val_zero',Matrix.cons_val_succ']
    exact sq_pos_of_pos hPos

private theorem q02_nonneg (x : Coordinates) (hx : ∀ i, 0 < x i) (h : Admissible (x 0) (x 1) (x 2) (x 4)) :
    0 ≤ (rc 0 2).value x := by
  by_cases hsmall : x 4 < 1
  · let z := eUpdate x (x 4/(1-x 4))
    have hPos := div_nonneg (hx 4).le (sub_nonneg.mpr hsmall.le)
    have hz := update_nonneg x (fun i => (hx i).le) hPos
    have hSame (i : Fin 6) (hi : i≠4) : x i = z i := by simp only [z,eUpdate,Function.update_of_ne hi]
    have h₄ : z 4 = x 4/(1-x 4) := by simp [z,eUpdate]
    have hh : x 4 = z 4/(1+z 4) := by
      rw [h₄]
      have h := (sub_pos.mpr hsmall).ne'
      field_simp [h]
      ring
    obtain ⟨hrep,hscale⟩ := eRep_and_scale true x z hSame hh (hz 4)
    have he := LaurentSection.value_eq_of_check 3 _ _ _ _ q02_small_checked x z hrep
    rw [show (rc 0 2).value x = value x (coefficients 0 2) from rfl]
    apply nonneg_of_mul_nonneg_right _ hscale
    rw [he]
    exact remainder_nonneg z hz _ (by simp)
  · let z := eUpdate x (x 4-1)
    have hz := update_nonneg x (fun i => (hx i).le) (sub_nonneg.mpr (le_of_not_gt hsmall))
    have hSame (i : Fin 6) (hi : i≠4) : x i = z i := by simp only [z,eUpdate,Function.update_of_ne hi]
    have h₄ : z 4 = x 4-1 := by simp [z,eUpdate]
    have hh : x 4 = 1+z 4 := by rw [h₄]; ring
    obtain ⟨hrep,hscale⟩ := eRep_and_scale false x z hSame hh (hz 4)
    have he := LaurentSection.scaled_value_eq_of_check 3 4 _ _ _ _ q02_large_checked x z hrep
    rw [show (rc 0 2).value x = value x (coefficients 0 2) from rfl]
    apply nonneg_of_mul_nonneg_right _ hscale
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ)<4 by norm_num)
    have he' : (4:ℝ)*(scalarProduct (eChart false) z (eWidth false)*value x (coefficients 0 2)) =
        (lowLarge02 A B C E).value z+value z largeRemainder02 := by
      simpa only [Int.cast_ofNat,Expr.value] using he
    rw [he']
    refine add_nonneg ?_ (remainder_nonneg z hz _ (by simp))
    have hT : 0 < shifted (z 0) (z 1) (z 2) (1+z 4) := by
      rw [← hSame 0 (by decide),← hSame 1 (by decide),← hSame 2 (by decide),← hh]
      exact h.left_pos
    have hb := hz 1
    have hez := hz 4
    have hs := sq_nonneg' C A z
    simp only [lowLarge02,combination,Expr.value,scale_value,t_val,coordinate_value,power_value,
      constant_value,Int.cast_ofNat,Int.cast_one,Int.cast_zero]
    positivity

private theorem component_value (x : Coordinates) (k : Fin 5) :
    value x (CrossedScalePolynomial.slice moving terms k.val) = (component k).value x :=
  SectionExpression.value_eq_of_check 3 _ _ (component_checked k) x

private theorem face_coefficient_powers : ∀ (j : Fin 3) (t : Term 6), t ∈ coefficients 0 j →
    t.powers 3 = 0 ∧ t.powers 5 = 0 := by decide +kernel

private def faceTable : List (Term 6) := terms.filter fun t => decide (t.powers 3 = 0)

private def faceExpr : Expr 6 :=
  .add (.add (rc 0 0) (.mul (FiveChamberCertificate.coordinate 5) (rc 0 1)))
    (.mul (FiveChamberCoordinates.power (FiveChamberCertificate.coordinate 5) 2) (rc 0 2))

private theorem face_checked : SectionExpression.check 3 (.table faceTable) faceExpr = true := by decide +kernel

private theorem eval_faceTable (x : Coordinates) (hx : x 3 = 0) (l : List (Term 6)) :
    value x l = value x (l.filter fun t => decide (t.powers 3 = 0)) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    by_cases h : t.powers 3 = 0
    · simp only [List.filter_cons,decide_eq_true h,if_true,value,ih]
    · have hz : ∏ i, x i ^ t.powers i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (3 : Fin 6)) (by rw [hx,zero_pow h])
      simp only [List.filter_cons,decide_eq_false h,Bool.false_eq_true,if_false,value,hz,mul_zero,zero_add,ih]

/-- The face with the first outer crossed coordinate zero stays positive on the projected budget. -/
theorem left_face_pos (a b c e f : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : 0 < e) (hf : 0 ≤ f) (h : Admissible a b c e) : 0 < value ![a,b,c,0,e,f] terms := by
  let x : Coordinates := ![a,b,c,0,e,f]
  let y : Coordinates := ![a,b,c,1,e,1]
  have hy : ∀ i, 0 < y i := by
    intro i
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact he | exact zero_lt_one
  have hyCost : Admissible (y 0) (y 1) (y 2) (y 4) := h
  have same (j : Fin 3) : (rc 0 j).value x = (rc 0 j).value y := by
    change value x (coefficients 0 j) = value y (coefficients 0 j)
    have aux (l : List (Term 6)) (hn : ∀ t ∈ l, t.powers 3 = 0 ∧ t.powers 5 = 0) :
        value x l = value y l := by
      induction l with
      | nil => rfl
      | cons t l ih =>
        obtain ⟨h₃,h₅⟩ := hn t List.mem_cons_self
        simp only [value, ih (fun u hu => hn u (List.mem_cons_of_mem _ hu))]
        congr 2
        apply Finset.prod_congr rfl
        intro i _
        fin_cases i <;> first | rfl | simp [h₃,h₅]
    exact aux _ (face_coefficient_powers j)
  have heq : value x terms = (rc 0 0).value y + f*(rc 0 1).value y + f^2*(rc 0 2).value y := by
    have hface := SectionExpression.value_eq_of_check 3 _ _ face_checked x
    change value x faceTable = faceExpr.value x at hface
    rw [eval_faceTable x rfl terms]
    change value x faceTable = _
    rw [hface]
    simp only [faceExpr,Expr.value,power_value,coordinate_value,show x 5 = f by rfl,same]
  change 0 < value x terms
  rw [heq]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (q00_pos y hy hyCost)
    (mul_nonneg hf (q01_nonneg y hy hyCost))) (mul_nonneg (sq_nonneg f) (q02_nonneg y hy hyCost))

private theorem rc22_value (x : Coordinates) : (rc 2 2).value x = leading (x 0) (x 1) (x 2) (x 4) := by
  have h := SectionExpression.value_eq_of_check 2 _ _ leading_checked x
  simpa only [l_val,coordinate_value] using h

private theorem lower_components (x : Coordinates) (hx : ∀ i, 0 < x i) (h : Admissible (x 0) (x 1) (x 2) (x 4)) :
    0 < (component 0).value x ∧ 0 ≤ (component 1).value x ∧ 0 ≤ (component 2).value x := by
  have h00 := q00_pos x hx h
  have h01 := q01_nonneg x hx h
  have h02 := q02_nonneg x hx h
  have h11 := q11_nonneg x hx h
  have h10 : 0 ≤ (rc 1 0).value x := by
    rw [reflected_value x 0 1]
    exact q01_nonneg _ (mirrored_pos x hx) (mirrored_cost x h)
  have h20 : 0 ≤ (rc 2 0).value x := by
    rw [reflected_value x 0 2]
    exact q02_nonneg _ (mirrored_pos x hx) (mirrored_cost x h)
  have hd := hx 3
  have hf := hx 5
  refine ⟨h00,?_,?_⟩
  · change 0 ≤ (Expr.add (.mul (FiveChamberCertificate.coordinate 5) (rc 0 1))
      (.mul (FiveChamberCertificate.coordinate 3) (rc 1 0))).value x
    simp only [Expr.value,coordinate_value]
    positivity
  · change 0 ≤ (combination [.mul (FiveChamberCoordinates.power (FiveChamberCertificate.coordinate 5) 2) (rc 0 2),
      .mul (.mul (FiveChamberCertificate.coordinate 3) (FiveChamberCertificate.coordinate 5)) (rc 1 1),
      .mul (FiveChamberCoordinates.power (FiveChamberCertificate.coordinate 3) 2) (rc 2 0)]).value x
    simp only [combination,Expr.value,coordinate_value,power_value,constant_value,Int.cast_zero]
    positivity

private theorem top_component (x : Coordinates) :
    (component 4).value x = (x 3)^2*(x 5)^2*leading (x 0) (x 1) (x 2) (x 4) := by
  change (Expr.mul (.mul (FiveChamberCoordinates.power (FiveChamberCertificate.coordinate 3) 2)
    (FiveChamberCoordinates.power (FiveChamberCertificate.coordinate 5) 2)) (rc 2 2)).value x = _
  simp only [Expr.value,power_value,coordinate_value,rc22_value]

private theorem component3_nonneg (x : Coordinates) (hx : ∀ i, 0 < x i) (h : Admissible (x 0) (x 1) (x 2) (x 4))
    (hl : 0 ≤ leading (x 0) (x 1) (x 2) (x 4)) : 0 ≤ (component 3).value x := by
  have h12 := q12_nonneg x hx h hl
  have h21 : 0 ≤ (rc 2 1).value x := by
    rw [reflected_value x 1 2]
    exact q12_nonneg _ (mirrored_pos x hx) (mirrored_cost x h) ((mirrored_leading x).symm ▸ hl)
  have hd := hx 3
  have hf := hx 5
  change 0 ≤ (Expr.add (.mul (.mul (FiveChamberCertificate.coordinate 3)
    (FiveChamberCoordinates.power (FiveChamberCertificate.coordinate 5) 2)) (rc 1 2))
    (.mul (.mul (FiveChamberCoordinates.power (FiveChamberCertificate.coordinate 3) 2)
      (FiveChamberCertificate.coordinate 5)) (rc 2 1))).value x
  simp only [Expr.value,power_value,coordinate_value]
  positivity

theorem leading_neg_of_root (x : Coordinates) (hx : ∀ i, 0 < x i) (h : Admissible (x 0) (x 1) (x 2) (x 4))
    (hzero : value x terms = 0) : leading (x 0) (x 1) (x 2) (x 4) < 0 := by
  by_contra! hl
  let p := CrossedScalePolynomial.polynomial moving terms x
  have hd : p.natDegree < 5 :=
    Nat.lt_succ_of_le (CrossedScalePolynomial.natDegree_le moving terms x 4 degree_bound)
  have hcoeff (i : Fin 5) : p.coeff i.val = (component i).value x := by
    dsimp only [p]
    rw [CrossedScalePolynomial.coeff_polynomial,component_value]
  have hval : p.eval 1 = value x terms := by
    dsimp only [p]
    rw [CrossedScalePolynomial.eval_polynomial,CrossedScalePolynomial.scale_one]
  rw [← hval,Polynomial.eval_eq_sum_range' hd,← Fin.sum_univ_eq_sum_range] at hzero
  simp only [one_pow,mul_one,hcoeff,Fin.sum_univ_five] at hzero
  have ⟨h0,h1,h2⟩ := lower_components x hx h
  have h3 := component3_nonneg x hx h hl
  have h4 : 0 ≤ (component 4).value x := by rw [top_component]; positivity
  linarith only [hzero,h0,h1,h2,h3,h4]

theorem shape (z : Parameters) : SignedRadialRoot.Shape (CrossedScalePolynomial.polynomial moving terms
    (input z.val)) 3 := by
  let x := input z.val
  let p := CrossedScalePolynomial.polynomial moving terms x
  have hx (i : Fin 6) : 0 < x i := input_pos z i
  have hh : Admissible (x 0) (x 1) (x 2) (x 4) := z.property.admissible
  have hC (k : Fin 5) : p.coeff k.val = (component k).value x := by
    dsimp only [p]
    rw [CrossedScalePolynomial.coeff_polynomial,component_value]
  have ⟨h0,h1,h2⟩ := lower_components x hx hh
  have h4 : p.coeff 4 < 0 := by
    rw [show p.coeff 4 = (component 4).value x from hC 4,top_component]
    exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos (hx 3)) (sq_pos_of_pos (hx 5))) (leading_neg z)
  have hd : p.natDegree = 4 := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (CrossedScalePolynomial.natDegree_le moving terms x 4 degree_bound) h4.ne
  refine ⟨(hC 0).symm ▸ h0,by rw [hd]; decide,by rw [leadingCoeff,hd]; exact h4,?_,?_⟩
  · intro i hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl|rfl|rfl
    · exact (hC 0).symm ▸ h0.le
    · exact (hC 1).symm ▸ h1
    · exact (hC 2).symm ▸ h2
  · intro i hi
    rcases eq_or_lt_of_le (show 4 ≤ i by omega) with rfl|hlt
    · exact h4.le
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [hd])]

end

end OMA.MDO4.SixChamberTrianglePositivity
