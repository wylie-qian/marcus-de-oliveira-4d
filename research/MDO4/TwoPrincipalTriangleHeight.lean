import MDO4.TwoPrincipalTriangleRadial
import MDO4.HessianRadialFamily

/-! The entire positive radial root family has positive height denominator. -/

namespace OMA.MDO4.TwoPrincipalTriangleHeight

open Matrix SpectralCubic
open TwoPrincipalTriangleCertificate TwoPrincipalTriangleParameters
open TwoPrincipalTriangleRadial (shape anchor_le)
open HessianRadialFamily (gap)
open SectionPolynomial (value)
open SectionExpression (Expr)
open LaurentSection (Represents scalarProduct)
open BlockGapCoordinates (exceptionalInt ordinaryInt)
open SpectralMatching (basisIndex hessian sum14)
open FiveChamberCertificate (constant_value coordinate_value)
open FiveChamberCoordinates (power_value)
open scoped BigOperators

noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

abbrev scaleAt (z : Parameters) (t : ℝ) : Coordinates :=
  CrossedScalePolynomial.scale moving (input z.val) t

def root (z : Parameters) : ℝ := SignedRadialRoot.root (shape z)

theorem root_eq_of_value_zero (z : Parameters) (t : ℝ) (ht : 0 < t) (hz : value (scaleAt z t) terms = 0) :
    root z = t := by
  apply SignedRadialRoot.root_eq (shape z) (by decide) ht
  rwa [CrossedScalePolynomial.eval_polynomial]

private theorem root_zero (z : Parameters) : value (scaleAt z (root z)) terms = 0 := by
  rw [← CrossedScalePolynomial.eval_polynomial]
  exact SignedRadialRoot.eval_root (shape z)

private def basisRows : Matrix (Fin 7) (Fin 14) ℤ :=
  ![![2,1,1,1,0,1,0,0,0,0,1,0,0,0],
    ![1,1,0,0,0,1,1,0,0,0,0,0,0,0],
    ![1,0,0,0,0,0,0,0,0,0,0,0,1,0],
    ![1,1,1,1,1,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    ![0,1,0,1,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,1,0,0,0,0,1,0,0,0,0,0]]

set_option maxRecDepth 50000 in
private theorem basis_rows : ∀ i : Fin 14,
    exceptionalInt (basisIndex i) = basisRows 0 i ∧
    ∀ j : Fin 6, ordinaryInt (axes j) (basisIndex i) = basisRows j.succ i := by decide +kernel

private theorem gap_formula (a b c f d g : ℝ) :
    gap axes ![a,b,c,f,d,g] = ![2+a+b+c,1+a+c+d,1+c,1+c+d+g,c,1+a,a,0,g,f,1,0,b,0] := by
  funext i
  obtain ⟨h₀,h⟩ := basis_rows i
  simp only [gap,h₀,h,Fin.sum_univ_succ,Fin.sum_univ_zero,basisRows,
    Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
  fin_cases i <;> norm_num only [Matrix.cons_val_zero',Matrix.cons_val_succ',
    Int.cast_zero,Int.cast_one,Int.cast_ofNat,mul_one,mul_zero,zero_add,add_zero] <;> ring

private theorem quadratic_exact (a b c f d g : ℝ) :
    quadratic (gap axes ![a,b,c,f,d,g]) =
      2*(1+a*b+(1-b)*g+f*g+f+d*(1-a+f+g)) := by
  rw [gap_formula]
  simp [quadratic,polar,hessian,ones,Matrix.mulVec,dotProduct,sum14]
  ring

theorem quadratic_formula (x : Coordinates) :
    quadratic (gap axes x) = 2*(1+x 0*x 1+(1-x 1)*x 5+x 3*x 5+x 3+x 4*(1-x 0+x 3+x 5)) := by
  have e : (![x 0,x 1,x 2,x 3,x 4,x 5] : Coordinates) = x := by
    funext i
    fin_cases i <;> rfl
  simpa only [e] using quadratic_exact (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

private theorem moved_pos (z : Parameters) {t : ℝ} (ht : 0 < t) (i : Fin 6) :
    0 < scaleAt z t i := by
  unfold scaleAt CrossedScalePolynomial.scale
  split
  · exact mul_pos ht (input_pos z i)
  · exact input_pos z i

private theorem b_lt_one (z : Parameters) {t : ℝ} : scaleAt z t 1 < 1 := by
  have hy := z.property.2 1 (by decide)
  have hp : prProduct z.val < 1 := by
    dsimp only [prProduct]
    exact (div_lt_one (add_pos zero_lt_one hy)).mpr (by linarith only)
  have hU : 1 ≤ ratio z.val := by
    dsimp only [ratio]
    linarith only [nonneg z 0]
  change prProduct z.val / ratio z.val < 1
  exact (div_lt_one (ratio_pos z)).mpr (hp.trans_le hU)

private theorem saturated_positive (z : Parameters) {t : ℝ} (ht : 0 < t)
    (hcut : scaleAt z t 3+scaleAt z t 5 < scaleAt z t 0-1) :
    0 < value (scaleAt z t) terms := by
  let x := scaleAt z t
  let u := z.val 0
  let y := z.val 1
  let v := z.val 2
  have hY : 0 < 1+y := add_pos zero_lt_one (z.property.2 1 (by decide))
  have hA : 0 < 1+u := ratio_pos z
  have hV : 0 < 1+v := add_pos zero_lt_one (z.property.2 2 (by decide))
  have hp (i : Fin 6) : 0 < x i := moved_pos z ht i
  have hk : 0 < x 0-1-x 3-x 5 := by linarith only [hcut]
  have hcap : 0 < x 0-1 := by linarith only [hk,hp 3,hp 5]
  have h₀ : x 0 * (1+y) = (1+u)*y := by
    change y/(1+y)*(1+u)*(1+y) = _
    field_simp [hY.ne']
  have hr : 0 < u*y-1 := by
    have hh := mul_pos hcap hY
    nlinarith only [hh,h₀]
  have hu : 0 < u := by
    by_contra! h
    linarith only [hr,mul_nonpos_of_nonpos_of_nonneg h (nonneg z 1)]
  let w : Coordinates := ![u,u*y-1,v,x 3/(x 0-1-x 3-x 5),x 4,x 5/(x 0-1-x 3-x 5)]
  let R := 1+w 1
  let Q := w 0+R
  let D := 1+w 3+w 5
  have hR : R = u*y := by change 1+(u*y-1) = _; ring
  have hQ : Q = u*(1+y) := by change u+(1+(u*y-1)) = _; ring
  have hD : D = (x 0-1)/(x 0-1-x 3-x 5) := by
    change 1+x 3/(x 0-1-x 3-x 5)+x 5/(x 0-1-x 3-x 5) = _
    field_simp [hk.ne']
    ring
  have hQp : 0 < Q := hQ ▸ mul_pos hu hY
  have hDp : 0 < D := hD ▸ div_pos hcap hk
  have hw (i : Fin 6) : 0 ≤ w i := by
    fin_cases i
    · exact hu.le
    · exact hr.le
    · exact nonneg z 2
    · exact (div_pos (hp 3) hk).le
    · exact (hp 4).le
    · exact (div_pos (hp 5) hk).le
  have hcapEq : (x 0-1)*Q = u*(u*y-1) := by
    rw [hQ]
    linear_combination u * h₀
  have ha : x 0*Q = (1+u)*R := by
    rw [hQ,hR]
    linear_combination u * h₀
  have hb : x 1*((1+u)*Q) = R := by
    rw [hQ,hR]
    change y/(1+y)/(1+u)*((1+u)*(u*(1+y))) = _
    field_simp [hY.ne',hA.ne']
  have hc : x 2*((1+u)*(Q*(1+v))) = R*(u^2*(1+v)+4*((1+u)*v)) := by
    rw [hQ,hR]
    change y/(1+y)*(u^2/(1+u)+4*v/(1+v))*((1+u)*(u*(1+y)*(1+v))) = _
    field_simp [hY.ne',hA.ne',hV.ne']
  have hcross (F : ℝ) : F*(Q*D) = (u*(u*y-1))*(F/(x 0-1-x 3-x 5)) := by
    rw [← hcapEq,hD]
    field_simp [hk.ne']
  have hVw : (vSum 0).value w = 1+v := by
    norm_num [vSum,vNum,vDen,Expr.value,show (0:Fin 3) ≠ 2 by decide,show (0:Fin 3) ≠ 1 by decide]
    change v+1 = 1+v
    ring
  have hZw : (triangleNum 0).value w = u^2*(1+v)+4*((1+u)*v) := by
    rw [triangleNum]
    norm_num [Expr.value,hVw,semiaxis,vNum,power_value,show (0:Fin 3) ≠ 2 by decide]
    rfl
  have hrep : Represents heightChart x w := by
    constructor
    · intro i
      fin_cases i <;> norm_num [heightChart,scalarProduct,semiaxis,heightSum,heightCrossedDen,productDen,
        hVw,Expr.value,Fin.prod_univ_succ,Matrix.cons_val_succ',Matrix.cons_val_zero'] <;>
        first | exact hQp | exact mul_pos hA hQp | exact mul_pos hA (mul_pos hQp hV) | exact mul_pos hQp hDp
    · intro i
      fin_cases i <;> norm_num [heightChart,scalarProduct,semiaxis,heightSum,heightCrossedDen,productDen,heightCap,
        hVw,hZw,Expr.value,Fin.prod_univ_succ,Matrix.cons_val_succ',Matrix.cons_val_zero'] <;>
        first | exact ha | exact hb | exact hc | rfl | exact hcross (x 3) | exact hcross (x 5)
  have h := anchor_le _ _ _ _ _ height_checked x w hw hrep
  simp only [coordinate_value] at h
  change x 4 ≤ _ at h
  have hS : 0 ≤ scalarProduct heightChart w heightWidth := by
    norm_num [heightChart,heightWidth,scalarProduct,semiaxis,heightSum,heightCrossedDen,productDen,
      hVw,Expr.value,Fin.prod_univ_succ,Matrix.cons_val_succ',Matrix.cons_val_zero']
    positivity
  exact pos_of_mul_pos_right ((hp 4).trans_le h) hS

theorem quadratic_root_pos (z : Parameters) : 0 < quadratic (gap axes (scaleAt z (root z))) := by
  have ht : 0 < root z := SignedRadialRoot.root_pos (shape z)
  let x := scaleAt z (root z)
  have hx (i : Fin 6) : 0 < x i := moved_pos z ht i
  have hb : x 1 < 1 := b_lt_one z
  have hcut : x 0-1 ≤ x 3+x 5 := by
    by_contra! hh
    exact (saturated_positive z ht hh).ne' (root_zero z)
  have h4 : 0 ≤ 1-x 0+x 3+x 5 := by linarith only [hcut]
  change 0 < quadratic (gap axes x)
  rw [quadratic_formula]
  have h01 : 0 ≤ x 0*x 1 := mul_nonneg (hx 0).le (hx 1).le
  have h15 : 0 ≤ (1-x 1)*x 5 := mul_nonneg (sub_nonneg.mpr hb.le) (hx 5).le
  have h35 : 0 ≤ x 3*x 5 := mul_nonneg (hx 3).le (hx 5).le
  have h45 : 0 ≤ x 4*(1-x 0+x 3+x 5) := mul_nonneg (hx 4).le h4
  linarith only [h01,h15,h35,h45,hx 3]

end

end OMA.MDO4.TwoPrincipalTriangleHeight
