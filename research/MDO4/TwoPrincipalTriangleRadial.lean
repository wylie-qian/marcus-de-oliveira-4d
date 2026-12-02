import MDO4.TwoPrincipalTriangleParameters

/-! The signed section has exactly one positive radial root on every ordered triangular ray. -/

namespace OMA.MDO4.TwoPrincipalTriangleRadial

open TwoPrincipalTriangleCertificate TwoPrincipalTriangleParameters
open TwoPrincipalTriangleCoefficients
open SectionPolynomial (Term value)
open SectionExpression (Expr)
open LaurentSection (Chart Represents scalarProduct)
open FiveChamberCertificate (constant_value coordinate_value)
open FiveChamberCoordinates (power_value)
open Matrix Polynomial
open scoped BigOperators Polynomial

noncomputable section

set_option maxRecDepth 11000
set_option maxHeartbeats 15000000

/-- The packed coefficient test gives the anchor bound at every represented real point. -/
theorem anchor_le {m : ℕ} (chart : Chart 6 6 m) (D : Fin m → ℕ) (p : List (Term 6))
    (anchor : Expr 6) (w : ℕ) (h : check chart D p anchor w = true)
    (x z : Coordinates) (hz : ∀ i, 0 ≤ z i) (hr : Represents chart x z) :
    anchor.value z ≤ scalarProduct chart z D * value x p := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have hs := SectionExpression.nonneg_of_checkNonnegative w _ h.2 z hz
  simp only [Expr.value,LaurentSection.cleared_value chart D p x z hr h.1] at hs
  linarith only [hs]

private theorem tri_anchor (mode : Fin 3) (z : Coordinates) (hz : ∀ i, 0 ≤ z i) (s t u : ℕ)
    (p : List (Term 6)) (anchor : Expr 6) (w : ℕ)
    (h : check (triangle mode) ![s,0,t,u,0,0,0,0] p anchor w = true) :
    anchor.value z ≤ scalarProduct (triangle mode) z ![s,0,t,u,0,0,0,0] * value (input (replaceV mode z)) p :=
  anchor_le _ _ _ _ _ h _ z hz (triangle_rep mode z hz)

private theorem left_pos (z : Parameters) : 0 < value (input z.val) left := by
  have h := tri_anchor 0 z.val (nonneg z) 2 4 2 left _ 12 left_checked
  rw [replaceV_zero] at h
  simp only [constant_value,Int.cast_one] at h
  exact pos_of_mul_pos_right (zero_lt_one.trans_le h) (triangle_scale_pos 0 z.val (nonneg z) 2 4 2).le

private theorem right_nonneg (z : Parameters) : 0 ≤ value (input z.val) right := by
  have h := tri_anchor 0 z.val (nonneg z) 3 4 2 right _ 12 right_checked
  rw [replaceV_zero] at h
  simp only [constant_value,Int.cast_one] at h
  exact (pos_of_mul_pos_right (zero_lt_one.trans_le h) (triangle_scale_pos 0 z.val (nonneg z) 3 4 2).le).le

private theorem lowerMix_nonneg (z : Parameters) : 0 ≤ value (input z.val) lowerMix := by
  have h := tri_anchor 0 z.val (nonneg z) 3 5 3 lowerMix _ 17 lowerMix_sign
  rw [replaceV_zero] at h
  simp only [constant_value,Int.cast_zero] at h
  exact nonneg_of_mul_nonneg_right h (triangle_scale_pos 0 z.val (nonneg z) 3 5 3)

private theorem upperMix_nonneg (z : Parameters) (hv : z.val 2 < 1) : 0 ≤ value (input z.val) upperMix := by
  let w : Coordinates := ![z.val 0,z.val 1,z.val 2/(1-z.val 2),z.val 3,z.val 4,z.val 5]
  have hw (i : Fin 6) : 0 ≤ w i := by
    fin_cases i
    · exact nonneg z 0
    · exact nonneg z 1
    · exact div_nonneg (nonneg z 2) (sub_pos.mpr hv).le
    · exact nonneg z 3
    · exact nonneg z 4
    · exact nonneg z 5
  have hh := tri_anchor 1 w hw 3 5 3 upperMix _ 18 upperMix_sign
  have he : replaceV 1 w = z.val := replaceV_small z.val hv
  rw [he] at hh
  simp only [constant_value,Int.cast_zero] at hh
  exact nonneg_of_mul_nonneg_right hh (triangle_scale_pos 1 w hw 3 5 3)

private theorem discriminant_nonneg (z : Parameters) (hv : 1 ≤ z.val 2) : 0 ≤ value (input z.val) discriminant := by
  let w : Coordinates := ![z.val 0,z.val 1,z.val 2-1,z.val 3,z.val 4,z.val 5]
  have hw (i : Fin 6) : 0 ≤ w i := by
    fin_cases i
    · exact nonneg z 0
    · exact nonneg z 1
    · exact sub_nonneg.mpr hv
    · exact nonneg z 3
    · exact nonneg z 4
    · exact nonneg z 5
  have hh := tri_anchor 2 w hw 6 8 6 discriminant _ 34 discriminant_sign
  have he : replaceV 2 w = z.val := replaceV_large z.val
  rw [he] at hh
  simp only [constant_value,Int.cast_zero] at hh
  exact nonneg_of_mul_nonneg_right hh (triangle_scale_pos 2 w hw 6 8 6)

private theorem quartic_nonneg (z : Parameters) : 0 ≤ quartic.value (input z.val) := by
  let x := input z.val
  let L := value x left
  let M := value x middle
  let N := value x right
  have hL : 0 < L := left_pos z
  have hN : 0 ≤ N := right_nonneg z
  have hx (i : Fin 6) : 0 < x i := input_pos z i
  have h₁ : 0 ≤ M+2*x 0*L := by
    have he := SectionExpression.value_eq_of_check 4 _ _ lowerMix_checked x
    have hh := lowerMix_nonneg z
    simp only [Expr.value,constant_value,coordinate_value,Int.cast_ofNat] at he
    change 0 ≤ value x lowerMix at hh
    dsimp only [L,M]
    nlinarith only [he,hh]
  have hQ : 0 ≤ L*(x 4)^2+M*x 4*x 5+N*(x 5)^2 := by
    by_cases hM : 0 ≤ M
    · exact add_nonneg (add_nonneg (mul_nonneg hL.le (sq_nonneg _))
        (mul_nonneg (mul_nonneg hM (hx 4).le) (hx 5).le)) (mul_nonneg hN (sq_nonneg _))
    rcases lt_or_ge (z.val 2) 1 with hv | hv
    · have h₂ : 0 ≤ x 0*M+2*N := by
        have he := SectionExpression.value_eq_of_check 4 _ _ upperMix_checked x
        have hh := upperMix_nonneg z hv
        simp only [Expr.value,constant_value,coordinate_value,Int.cast_ofNat] at he
        change 0 ≤ value x upperMix at hh
        dsimp only [M,N]
        linarith only [he,hh]
      let D := -M/(2*x 0)
      have hs : 0 < 2*x 0 := mul_pos (by norm_num) (hx 0)
      have hD : 0 ≤ D := div_nonneg (neg_nonneg.mpr (le_of_not_ge hM)) hs.le
      have hdl : D ≤ L := (div_le_iff₀ hs).mpr (by linarith only [h₁])
      have hdEq : 2*x 0*D = -M := by
        rw [mul_comm]
        exact div_mul_cancel₀ _ hs.ne'
      have hdn : (x 0)^2*D ≤ N := by
        nlinarith only [h₂,congrArg (fun v : ℝ => x 0*v) hdEq]
      calc
        0 ≤ D*(x 4-x 0*x 5)^2 := mul_nonneg hD (sq_nonneg _)
        _ = D*(x 4)^2+M*x 4*x 5+((x 0)^2*D)*(x 5)^2 := by
          linear_combination -x 4*x 5 * hdEq
        _ ≤ _ := by gcongr
    · have hd : 0 ≤ 4*L*N-M^2 := by
        have he := SectionExpression.value_eq_of_check 6 _ _ discriminant_checked x
        have hh := discriminant_nonneg z hv
        simp only [FiveChamberCertificate.sub_value,Expr.value,constant_value,power_value,Int.cast_ofNat] at he
        change 0 ≤ value x discriminant at hh
        dsimp only [L,M,N]
        linarith only [he,hh]
      apply nonneg_of_mul_nonneg_right _ (show 0 < 4*L by positivity)
      calc
        0 ≤ (2*L*x 4+M*x 5)^2+(4*L*N-M^2)*(x 5)^2 :=
          add_nonneg (sq_nonneg _) (mul_nonneg hd (sq_nonneg _))
        _ = 4*L*(L*(x 4)^2+M*x 4*x 5+N*(x 5)^2) := by ring
  change 0 ≤ quartic.value x
  simp only [quartic,table,Expr.value,power_value,coordinate_value]
  apply mul_nonneg (sq_nonneg _)
  simpa only [L,M,N,mul_assoc,add_assoc] using hQ

private theorem radial_anchor (z : Parameters) (j : Fin 5) :
    (if j = 0 then (1:ℝ) else 0) ≤ scalarProduct (triangle 0) z.val (triWidths j) * value (input z.val) (remainder j.val) := by
  have h := anchor_le _ _ _ _ 22 (radial_checked j) (input (replaceV 0 z.val)) z.val (nonneg z)
    (triangle_rep 0 z.val (nonneg z))
  rw [replaceV_zero] at h
  by_cases hj : j=0
  · simpa only [if_pos hj,constant_value,Int.cast_one] using h
  · simpa only [if_neg hj,constant_value,Int.cast_zero] using h

private theorem width_pos (z : Parameters) (j : Fin 5) : 0 < scalarProduct (triangle 0) z.val (triWidths j) := by
  fin_cases j
  · exact triangle_scale_pos 0 z.val (nonneg z) 4 6 3
  · exact triangle_scale_pos 0 z.val (nonneg z) 4 6 3
  · exact triangle_scale_pos 0 z.val (nonneg z) 4 6 3
  · exact triangle_scale_pos 0 z.val (nonneg z) 4 5 3
  · exact triangle_scale_pos 0 z.val (nonneg z) 3 3 2

private theorem remainder_eq_of_lt (j : ℕ) (hj : j < 4) : remainder j = part j :=
  List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp (remainder_eq ⟨j,hj⟩))

theorem lower_signs (z : Parameters) : 0 < value (input z.val) (part 0) ∧
    ∀ j < 5, 0 ≤ value (input z.val) (part j) := by
  have h := radial_anchor z 0
  change ((if (0:Fin 5) = 0 then (1:ℝ) else 0) ≤ _ * value (input z.val) (remainder 0)) at h
  rw [remainder_eq_of_lt 0 (by decide)] at h
  refine ⟨pos_of_mul_pos_right (zero_lt_one.trans_le h) (width_pos z 0).le,?_⟩
  intro j hj
  let i : Fin 5 := ⟨j,hj⟩
  have ha := radial_anchor z i
  have hA : 0 ≤ (if i = 0 then (1:ℝ) else 0) := by split <;> norm_num
  have hn := nonneg_of_mul_nonneg_right (hA.trans ha) (width_pos z i)
  change 0 ≤ value (input z.val) (remainder j) at hn
  rcases lt_or_eq_of_le (show j ≤ 4 by omega) with hlt | heq
  · rwa [remainder_eq_of_lt j hlt] at hn
  · subst j
    have hq := SectionExpression.value_eq_of_check 3 _ _ quartic_checked (input z.val)
    change value (input z.val) (part 4) = value (input z.val) (remainder 4)+quartic.value (input z.val) at hq
    rw [hq]
    exact add_nonneg hn (quartic_nonneg z)

theorem leading (x : Coordinates) : value x (part 5) =
    x 3*x 4*x 5*(x 3*x 4+x 3*x 5+x 4*x 5)*gapDiscriminant x := by
  rw [show value x (part 5) = PrincipalTriangleCertificate.leadingExpr.value x from
    SectionExpression.value_eq_of_check 2 _ _ leading_checked x]
  simp [PrincipalTriangleCertificate.leadingExpr,PrincipalTriangleCertificate.square,
    PrincipalTriangleCertificate.prod,gapDiscriminant,Expr.value]
  ring

set_option maxRecDepth 60000 in
private theorem split_checked : SectionExpression.check 3 (.table terms) (.add (.table lower) (.table (part 5))) = true := by
  decide +kernel

theorem value_split (x : Coordinates) : value x terms = value x lower + value x (part 5) :=
  SectionExpression.value_eq_of_check 3 _ _ split_checked x

theorem swap_value (x : Coordinates) : value (x ∘ swap) terms = value x terms := by
  rw [← SectionEmbedding.value_lift swap swap_injective]
  exact SectionExpression.value_eq_of_check 3 _ _ swap_checked x

theorem shape (z : Parameters) : SignedRadialRoot.Shape (CrossedScalePolynomial.polynomial moving terms (input z.val)) 5 := by
  let p := CrossedScalePolynomial.polynomial moving terms (input z.val)
  have hlo := lower_signs z
  have h₀ : 0 < p.coeff 0 := by dsimp only [p]; rw [CrossedScalePolynomial.coeff_polynomial]; exact hlo.1
  have hlow (j : ℕ) (hj : j < 5) : 0 ≤ p.coeff j := by
    dsimp only [p]
    rw [CrossedScalePolynomial.coeff_polynomial]
    exact hlo.2 j hj
  have h₅ : p.coeff 5 < 0 := by
    dsimp only [p]
    rw [CrossedScalePolynomial.coeff_polynomial,leading]
    have h3 := input_pos z 3
    have h4 := input_pos z 4
    have h5 := input_pos z 5
    exact mul_neg_of_pos_of_neg (by positivity) (input_discriminant_neg z)
  have hd : p.natDegree = 5 := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (CrossedScalePolynomial.natDegree_le moving terms _ 5 degree_bound) h₅.ne
  change SignedRadialRoot.Shape p 5
  refine ⟨h₀,by rw [hd]; decide,by rw [leadingCoeff,hd]; exact h₅,hlow,?_⟩
  intro j hj
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [hd])]

end

end OMA.MDO4.TwoPrincipalTriangleRadial
