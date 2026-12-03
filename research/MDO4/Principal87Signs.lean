import MDO4.Principal87Scalar
import MDO4.Principal87Forms

/-! The two fixed paired signs on the exact roots of the principal section. -/
namespace OMA.MDO4.Principal87Signs

open Matrix
open Principal87Forms
open SectionExpression (Expr nonneg_of_checkNonnegativeAt)
open FiveChamberCertificate (constant coordinate sub constant_value coordinate_value sub_value)
open FiveChamberCoordinates (power power_value)
open MixedPrincipalData (coefficient q k₀ crossSum)
open MixedSingletonPolynomial (P₀)

private theorem value_height (u : Fin 5 → ℝ) : (height coordinate).value u = k₀ u := by
  simp [height,coord,Expr.value,constant_value,coordinate_value,k₀]

/-- The constant part of the cubic height on this section. -/
theorem P₀_formula (u : Fin 5 → ℝ) : P₀ u = k₀ u+u 0*u 1*(1+u 2+u 3+u 4)+
    u 2*u 3*(1+u 0+u 1+u 4)+u 0*u 2*u 4+u 1*u 3*u 4 := by
  change SectionPolynomial.value u
    [⟨1, ![0,0,0,0,0]⟩, ⟨1, ![1,0,0,0,0]⟩, ⟨1, ![0,1,0,0,0]⟩, ⟨1, ![0,0,1,0,0]⟩,
     ⟨1, ![0,0,0,1,0]⟩, ⟨1, ![0,0,0,0,1]⟩, ⟨1, ![1,1,0,0,0]⟩, ⟨1, ![1,0,1,0,0]⟩,
     ⟨1, ![1,0,0,1,0]⟩, ⟨1, ![1,0,0,0,1]⟩, ⟨1, ![0,1,1,0,0]⟩, ⟨1, ![0,1,0,1,0]⟩,
     ⟨1, ![0,1,0,0,1]⟩, ⟨1, ![0,0,1,1,0]⟩, ⟨1, ![0,0,1,0,1]⟩, ⟨1, ![0,0,0,1,1]⟩,
     ⟨1, ![1,1,1,0,0]⟩, ⟨1, ![1,1,0,1,0]⟩, ⟨1, ![1,1,0,0,1]⟩, ⟨1, ![1,0,1,1,0]⟩,
     ⟨1, ![1,0,1,0,1]⟩, ⟨1, ![0,1,1,1,0]⟩, ⟨1, ![0,1,0,1,1]⟩, ⟨1, ![0,0,1,1,1]⟩] = _
  simp [SectionPolynomial.value,Fin.prod_univ_succ,k₀]
  ring

private theorem value_heightNumerator (u : Fin 5 → ℝ) : (heightNumerator coordinate).value u = P₀ u := by
  rw [P₀_formula]
  simp [heightNumerator,value_height,Expr.value,constant_value,coordinate_value]

private theorem qt_val (j : ℕ) (u : Fin 5 → ℝ) : (qt j).value u = coefficient j u := rfl

private noncomputable def cutoff (u : Fin 5 → ℝ) : ℝ := u 0*u 4/((1+u 0)*(1+u 4))

private theorem qAtCutoff_value (u : Fin 5 → ℝ) :
    qAtCutoff.value u = ((1+u 0)*(1+u 4))^2*coefficient 0 u+
      (u 0*u 4)*((1+u 0)*(1+u 4))*coefficient 1 u+(u 0*u 4)^2*coefficient 2 u := by
  simp only [qAtCutoff,cutoffDen,cutoffNum,tail,Expr.value,constant_value,coordinate_value,
    power_value,Int.cast_one,qt_val]

private theorem q_cutoff_pos (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) : 0 < q u (cutoff u) := by
  have hn := nonneg_of_checkNonnegativeAt ![4,2,2,2,4] 32 (sub qAtCutoff (constant 1))
    cutoff_checked u (fun i => (hu i).le)
  have hv : 0 < (1+u 0)*(1+u 4) := by
    have := hu 0
    have := hu 4
    positivity
  have hmul : cutoff u*((1+u 0)*(1+u 4)) = u 0*u 4 := div_mul_cancel₀ _ hv.ne'
  have h : qAtCutoff.value u = ((1+u 0)*(1+u 4))^2 * q u (cutoff u) := by
    rw [qAtCutoff_value, q, ← hmul]
    ring
  simp only [sub_value,constant_value,Int.cast_one,h] at hn
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (sub_nonneg.mp hn)) (sq_nonneg _)

private theorem low_conditions (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) {a : ℝ}
    (ha : 0 ≤ a) (ha₁ : a < 1) (hq : q u a = 0) :
    a < cutoff u ∧ 0 ≤ 4*(u 0*u 1*u 2*u 3*u 4) - P₀ u := by
  have hb := hu 0
  have hf := hu 4
  have ht₀ : 0 ≤ cutoff u := by unfold cutoff; positivity
  have ht₁ : cutoff u < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < (1+u 0)*(1+u 4))).mpr
    nlinarith only [hb,hf]
  obtain ⟨hh,hC⟩ := Principal87Scalar.lower (coefficient 0 u) (coefficient 1 u) (coefficient 2 u) a (cutoff u)
    (MixedPrincipalData.coeff_one_pos u hu).le ha ha₁ ht₀ ht₁ (MixedPrincipalData.q_at_one_pos u hu) (q_cutoff_pos u hu) hq
  rw [MixedPrincipalData.coeff_zero] at hC
  have h := nonpos_of_mul_nonpos_right hC (MixedSingletonPolynomial.P₀_pos u (fun i => (hu i).le))
  refine ⟨hh, sub_nonneg.mpr ?_⟩
  simpa [Fin.prod_univ_succ,mul_assoc] using sub_nonpos.mp h

private theorem high_conditions (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) {a : ℝ}
    (ha : 1 < a) (hq : q u a = 0) : coefficient 2 u < 0 ∧ k₀ u < a*crossSum u := by
  have hc := MixedPrincipalData.crossSum_pos u hu
  have ht : 1 < k₀ u/crossSum u := (lt_div_iff₀ hc).mpr (by
    simpa only [one_mul] using MixedPrincipalData.crossSum_lt_k u hu)
  obtain ⟨h₁,h₂⟩ := Principal87Scalar.higher (coefficient 0 u) (coefficient 1 u) (coefficient 2 u) a _
    (MixedPrincipalData.coeff_one_pos u hu).le ha ht (MixedPrincipalData.q_at_one_pos u hu)
    (MixedPrincipalData.q_at_height_cut_pos u hu) hq
  exact ⟨h₁,(div_lt_iff₀ hc).mp h₂⟩

private def lowTriple (u : Fin 5 → ℝ) (v n : ℝ) : Fin 3 → ℝ :=
  ![aLow u v n, bLow v n (u 0) (u 3) (u 4), cLow v n (u 1) (u 2) (u 4)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 15000000 in
private theorem low_margin_value (u : Fin 5 → ℝ) (t : ℝ) :
    let v := (1+u 0)*(1+u 4)*(1+t)
    let n := u 0*u 4*t
    lowMargin.value (Fin.cases t u) = -discriminant (lowTriple u v n) -
      t^2*(u 0)^3*u 2*(u 4)^2*(1+u 4)*(4*(u 0*u 1*u 2*u 3*u 4)-P₀ u) := by
  simp only [lowMargin,lowTail,Expr.value,constant_value,coordinate_value,power_value,sub_value,
    Matrix.cons_val,Function.comp_apply,Fin.cases_zero,Fin.cases_succ,
    height,heightNumerator,coord,k₀,P₀_formula,aLow,bLow,cLow,crossSum,lowTriple,discriminant,
    Int.cast_ofNat,Int.cast_one]
  ring

private theorem low_homogeneous (u : Fin 5 → ℝ) (v a : ℝ) :
    discriminant (lowTriple u v (a*v)) = v^2*discriminant (lowProducts u a) := by
  simp only [lowTriple,lowProducts,discriminant,aLow,bLow,cLow,Matrix.cons_val]
  ring

/-- The lower root window has a strictly negative fixed paired discriminant. -/
theorem low_neg (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) {a : ℝ}
    (ha : 0 ≤ a) (ha₁ : a < 1) (hq : q u a = 0) : discriminant (lowProducts u a) < 0 := by
  obtain ⟨hc,hh⟩ := low_conditions u hu ha ha₁ hq
  let v := (1+u 0)*(1+u 4)
  let n := u 0*u 4
  have hb := hu 0
  have he := hu 3
  have hf := hu 4
  have hd := hu 2
  have hv : 0 < v := by dsimp [v]; positivity
  have hn : 0 < n-a*v := sub_pos.mpr ((lt_div_iff₀ hv).mp hc)
  let t := a*v/(n-a*v)
  have ht : 0 ≤ t := div_nonneg (mul_nonneg ha hv.le) hn.le
  have ht' : t*(n-a*v) = a*v := div_mul_cancel₀ _ hn.ne'
  have hat : a*(v*(1+t)) = n*t := by linear_combination -ht'
  have hvec (i : Fin 6) : 0 ≤ (Fin.cases t u : Fin 6 → ℝ) i := Fin.cases ht (fun j => (hu j).le) i
  have h := nonneg_of_checkNonnegativeAt ![2,6,4,4,4,6] 34 (sub lowMargin lowAnchor) low_checked _ hvec
  simp only [sub_value,lowAnchor,lowTail,Expr.value,coordinate_value,Function.comp_apply,Fin.cases_succ] at h
  have hs : 0 < lowMargin.value (Fin.cases t u) :=
    lt_of_lt_of_le (by positivity : 0 < u 0*u 3*u 4) (sub_nonneg.mp h)
  rw [low_margin_value] at hs
  change 0 < -discriminant (lowTriple u (v*(1+t)) (n*t)) -
    t^2*(u 0)^3*u 2*(u 4)^2*(1+u 4)*(4*(u 0*u 1*u 2*u 3*u 4)-P₀ u) at hs
  rw [← hat,low_homogeneous] at hs
  have hfee : 0 ≤ t^2*(u 0)^3*u 2*(u 4)^2*(1+u 4)*(4*(u 0*u 1*u 2*u 3*u 4)-P₀ u) := by
    positivity
  have hp : 0 < -((v*(1+t))^2)*discriminant (lowProducts u a) := by
    simpa only [neg_mul] using lt_of_le_of_lt hfee (sub_pos.mp hs)
  exact neg_of_mul_pos_right hp (neg_nonpos.mpr (sq_nonneg _))

set_option maxRecDepth 15000 in
set_option maxHeartbeats 18000000 in
private theorem high_value (u : Fin 5 → ℝ) (a : ℝ) :
    discriminant (highProducts u a) = Principal87Scalar.value
      ((highCoefficients 0).value u) ((highCoefficients 1).value u) ((highCoefficients 2).value u) a := by
  simp only [highCoefficients,discriminant,highProducts,Expr.value,constant_value,coordinate_value,
    power_value,sub_value,Matrix.cons_val,tail,value_height,value_heightNumerator,coord,crossSum,k₀,
    Principal87Scalar.value,Int.cast_one,Int.cast_ofNat]
  ring

private theorem residual_value (j : Fin 2) (u : Fin 5 → ℝ) : (residual j).value u =
    coefficient 2 u*(highCoefficients j.castSucc).value u-(highCoefficients 2).value u*coefficient j.val u := by
  simp only [Principal87Forms.residual,sub_value,Expr.value,qt_val]

/-- The higher root window has a strictly negative fixed paired discriminant. -/
theorem high_neg (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) {a : ℝ}
    (ha : 1 < a) (hq : q u a = 0) : discriminant (highProducts u a) < 0 := by
  obtain ⟨hq₂,hheight⟩ := high_conditions u hu ha hq
  have hs := nonneg_of_checkNonnegativeAt ![4,4,6,6,4] 34
    (sub (residual 1) (Expr.mul (tail 2) (tail 3))) high_slope_checked u (fun i => (hu i).le)
  have hb := nonneg_of_checkNonnegativeAt ![5,5,7,7,5] 36
    (sub highAtCut (power (tail 3) 2)) high_cut_checked u (fun i => (hu i).le)
  simp only [sub_value,Expr.value,tail,coordinate_value] at hs
  simp only [sub_value,Expr.value,tail,coordinate_value,power_value,highAtCut,
    value_height,coord] at hb
  have hs' : 0 < (residual 1).value u :=
    lt_of_lt_of_le (mul_pos (hu 2) (hu 3)) (sub_nonneg.mp hs)
  have ht' : 0 < crossSum u*(residual 0).value u + k₀ u*(residual 1).value u :=
    lt_of_lt_of_le (sq_pos_of_pos (hu 3)) (sub_nonneg.mp hb)
  rw [residual_value] at hs'
  rw [residual_value,residual_value] at ht'
  rw [high_value]
  exact Principal87Scalar.residual_neg _ _ _ _ _ _ a (k₀ u) (crossSum u) hq hq₂
    (MixedPrincipalData.crossSum_pos u hu) hheight hs' ht'

end OMA.MDO4.Principal87Signs
