import MDO4.CompactTriangleRadial
import MDO4.TwoPrincipalTriangleHeight

/-! Clipping just one crossed coefficient gives a positive height denominator on the root graph. -/
namespace OMA.MDO4.CompactTriangleHeight

open Matrix Polynomial SpectralCubic
open LaurentSection (Chart Represents scalarProduct termBound)
open SectionPolynomial (value)
open SectionExpression (Expr)
open FiveChamberCertificate (constant coordinate constant_value coordinate_value)
open FiveChamberCoordinates (power power_value)
open TwoPrincipalTriangleCertificate (axes terms moving)
open TwoPrincipalTriangleParameters (Parameters Coordinates ratio prProduct input input_pos nonneg)
open scoped BigOperators Polynomial

noncomputable section

private def chart : Chart 6 6 12 where
  factor :=
    let s := coordinate 0
    let t := coordinate 1
    let v := coordinate 2
    let f := coordinate 3
    let R := Expr.add (constant 1) s
    let V := Expr.add (constant 1) v
    ![s,t,v,f,coordinate 4,coordinate 5,R,.add (constant 1) t,.add R t,V,
      .add (.mul (power s 2) V) (.mul (constant 4) (.mul R v)),.add (constant 1) f]
  numerator := ![![0,0,0,0,0,0,1,1,0,0,0,0],![0,0,0,0,0,0,0,1,0,0,0,0],
    ![0,0,0,0,0,0,0,1,0,0,1,0],![1,1,0,1,0,0,0,0,0,0,0,0],
    ![0,0,0,0,1,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0,0,0,0]]
  denominator := ![![0,0,0,0,0,0,0,0,1,0,0,0],![0,0,0,0,0,0,1,0,1,0,0,0],
    ![0,0,0,0,0,0,1,0,1,1,0,0],![0,0,0,0,0,0,0,0,1,0,0,1],0,0]

private def width : Fin 12 → ℕ := ![0,0,0,0,0,0,4,0,8,3,0,2]

private def correction : Expr 6 :=
  let s := coordinate 0
  let t := coordinate 1
  let v := coordinate 2
  let F := coordinate 3
  let d := coordinate 4
  let g := coordinate 5
  .mul (power s 3) (.mul (power t 8) (.mul (power F 2) (.mul (power d 2) (.mul (power g 2)
    (.mul (.add (constant 8) (.mul (constant 3) s)) (power (.add v (constant (-1))) 2))))))

private def remainder : Expr 6 :=
  .add (LaurentSection.cleared chart width terms) (.neg (.add (coordinate 4) correction))

set_option maxRecDepth 85000 in
private theorem bounded : ∀ t ∈ terms, termBound chart width t := by
  have h : terms.all (fun t => decide (termBound chart width t)) = true := by decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using h

set_option maxRecDepth 85000 in
set_option maxHeartbeats 280000000 in
set_option Elab.async false in
private theorem signs : SectionExpression.checkNonnegative 37 remainder = true := by decide +kernel

private theorem chart_eq (z : Parameters) (hf : input z.val 3 < input z.val 0 - 1) :
    ∃ w : Coordinates, (∀ i, 0 ≤ w i) ∧ 0 < w 4 ∧ Represents chart (input z.val) w := by
  let x := input z.val
  let s := z.val 0
  let y := z.val 1
  let v := z.val 2
  let f := x 3
  have hs : 0 ≤ s := nonneg z 0
  have hy : 0 ≤ y := nonneg z 1
  have hv : 0 ≤ v := nonneg z 2
  have hfpos : 0 < f := input_pos z 3
  have hd : 0 < x 4 := input_pos z 4
  have hg : 0 < x 5 := input_pos z 5
  have hyD : 0 < 1+y := by positivity
  have hsD : 0 < 1+s := by positivity
  have hvD : 0 < 1+v := by positivity
  have ha : x 0 * (1+y) = y*(1+s) := by
    change y/(1+y)*(1+s)*(1+y) = y*(1+s)
    field_simp [hyD.ne']
  let t := s*y-1
  have hta : t = (x 0-1)*(1+y) := by dsimp only [t]; linear_combination -ha
  have ht : 0 < t := by rw [hta]; exact mul_pos (hfpos.trans hf) hyD
  have hh : 1+t = s*y := by dsimp only [t]; ring
  have hm : 1+s+t = s*(1+y) := by dsimp only [t]; ring
  let F := f/(x 0-1-f)
  have hF : 0 < F := div_pos hfpos (sub_pos.mpr hf)
  have hFE : f*(1+F) = (x 0-1)*F := by
    have hcross : F*(x 0-1-f) = f := div_mul_cancel₀ _ (sub_pos.mpr hf).ne'
    linear_combination -hcross
  let w : Coordinates := ![s,t,v,F,x 4,x 5]
  have hw (i : Fin 6) : 0 ≤ w i := by
    fin_cases i
    · exact hs
    · exact ht.le
    · exact hv
    · exact hF.le
    · exact hd.le
    · exact hg.le
  refine ⟨w,hw,hd,⟨?_,?_⟩⟩
  · intro i
    fin_cases i <;> norm_num [chart,scalarProduct,Fin.prod_univ_succ,Expr.value,constant_value,
      coordinate_value,power_value,w] <;> positivity
  · intro i
    fin_cases i <;> norm_num [chart,scalarProduct,Fin.prod_univ_succ,Expr.value,constant_value,
      coordinate_value,power_value,w]
    · change x 0*(1+s+t) = (1+s)*(1+t)
      rw [hh,hm]
      linear_combination s*ha
    · change x 1*((1+s)*(1+s+t)) = 1+t
      rw [hh,hm]
      have hb : x 1*((1+s)*(1+y)) = y := by
        change (y/(1+y)/(1+s))*((1+s)*(1+y)) = y
        field_simp [hyD.ne',hsD.ne']
      linear_combination s*hb
    · change x 2*((1+s)*((1+s+t)*(1+v))) = (1+t)*(s^2*(1+v)+4*((1+s)*v))
      rw [hh,hm]
      have hc : x 2*((1+s)*((1+y)*(1+v))) = y*(s^2*(1+v)+4*((1+s)*v)) := by
        change (y/(1+y)*(s^2/(1+s)+4*v/(1+v)))*((1+s)*((1+y)*(1+v))) = _
        field_simp [hyD.ne',hsD.ne',hvD.ne']
      linear_combination s*hc
    · change f*((1+s+t)*(1+F)) = s*(t*F)
      rw [hm]
      linear_combination s*(1+y)*hFE-s*F*hta
    · rfl
    · rfl

private theorem clipped_pos (z : Parameters) (hf : input z.val 3 < input z.val 0 - 1) :
    0 < value (input z.val) terms := by
  obtain ⟨w,hw,hd,hr⟩ := chart_eq z hf
  have hS : 0 < scalarProduct chart w width := by
    have hs := hw 0
    have ht := hw 1
    have hv := hw 2
    have hF := hw 3
    norm_num [chart,scalarProduct,width,Fin.prod_univ_succ,Expr.value,constant_value,coordinate_value]
    positivity
  have hc : 0 ≤ correction.value w := by
    have hs := hw 0
    have ht := hw 1
    have hv := hw 2
    have hF := hw 3
    have hg := hw 5
    norm_num [correction,Expr.value,constant_value,coordinate_value,power_value]
    positivity
  have hn := SectionExpression.nonneg_of_checkNonnegative 37 remainder signs w hw
  simp only [remainder,Expr.value,coordinate_value,LaurentSection.cleared_value _ _ _ _ _ hr bounded] at hn
  exact pos_of_mul_pos_right (by linarith only [hn,hc,hd]) hS.le

/-- The quadratic height denominator is positive at every zero on the ordered triangle. -/
theorem quadratic_pos_of_zero (z : Parameters) (hzero : value (input z.val) terms = 0) :
    0 < quadratic (HessianRadialFamily.gap axes (input z.val)) := by
  let x := input z.val
  have hf : x 0-1 ≤ x 3 := by
    by_contra! h
    exact (clipped_pos z h).ne' hzero
  have hb : x 1 < 1 := by
    let y := z.val 1
    have hy : 0 < y := z.property.2 1 (by decide)
    have hP : y/(1+y) < 1 := (div_lt_one (by positivity : 0 < 1+y)).mpr (by linarith only)
    have hR : 1 ≤ ratio z.val := by dsimp only [ratio]; linarith only [nonneg z 0]
    change (y/(1+y))/ratio z.val < 1
    exact (div_lt_one (zero_lt_one.trans_le hR)).mpr (hP.trans_le hR)
  have ha := input_pos z 0
  have hbp := input_pos z 1
  have h₃ := input_pos z 3
  have h₄ := input_pos z 4
  have h₅ := input_pos z 5
  have hg : 0 < 1-x 0+x 3+x 5 := by linarith only [hf,h₅]
  have hbl : 0 < 1-x 1 := sub_pos.mpr hb
  rw [TwoPrincipalTriangleHeight.quadratic_formula]
  change 0 < 2*(1+x 0*x 1+(1-x 1)*x 5+x 3*x 5+x 3+x 4*(1-x 0+x 3+x 5))
  positivity

abbrev scaleAt (z : Parameters) (t : ℝ) : Coordinates :=
  CrossedScalePolynomial.scale moving (input z.val) t

def root (z : Parameters) : ℝ := SignedRadialRoot.root (CompactTriangleRadial.shape z)

theorem root_eq_of_value_zero (z : Parameters) (t : ℝ) (ht : 0 < t)
    (hz : value (scaleAt z t) terms = 0) : root z = t := by
  apply SignedRadialRoot.root_eq (CompactTriangleRadial.shape z) (by decide) ht
  rwa [CrossedScalePolynomial.eval_polynomial]

theorem quadratic_root_pos (z : Parameters) :
    0 < quadratic (HessianRadialFamily.gap axes (scaleAt z (root z))) := by
  have hz : value (scaleAt z (root z)) terms = 0 := by
    rw [← CrossedScalePolynomial.eval_polynomial]
    exact SignedRadialRoot.eval_root (CompactTriangleRadial.shape z)
  let w : Parameters := ⟨![z.val 0,z.val 1,z.val 2,root z*z.val 3,root z*z.val 4,root z*z.val 5], by
    have hr : 0 < root z := SignedRadialRoot.root_pos (CompactTriangleRadial.shape z)
    refine ⟨nonneg z 0,?_⟩
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact z.property.2 1 (by decide)
    · exact z.property.2 2 (by decide)
    · exact mul_pos hr (z.property.2 3 (by decide))
    · exact mul_pos hr (z.property.2 4 (by decide))
    · exact mul_pos hr (z.property.2 5 (by decide))⟩
  have he : input w.val = scaleAt z (root z) := by
    funext i
    fin_cases i <;> rfl
  rw [← he]
  exact quadratic_pos_of_zero w (by rw [he]; exact hz)

end

end OMA.MDO4.CompactTriangleHeight
