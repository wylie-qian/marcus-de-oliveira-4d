import MDO4.HessianSectionBudget
import MDO4.SixChamberTriangleCosts
import MDO4.SixChamberTriangleHeight
import MDO4.SixChamberTrianglePositivity
import MDO4.SixChamberTriangleSeed
import MDO4.SixKroneckerBatch59
import MDO4.SixKroneckerSquare

/-! The principal, two-singleton, crossed triangle passes the original unitary budget. -/

namespace OMA.MDO4.SixChamberTriangle

open Matrix QuadraticForm SpectralCubic Set
open SixChamberTriangleDomain
open SixChamberTriangleFactors (axes terms moving degree_bound)
open SixChamberTrianglePositivity (shape leading_neg_of_root)
open HessianRadialFamily (gap clearedReal)
open SpectralTangent (heightScore)
open SectionPolynomial (value)
open scoped BigOperators Matrix

noncomputable section

set_option maxRecDepth 14000
set_option maxHeartbeats 10000000

theorem section_square : SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes) =
    -(432 : MvPolynomial (Fin 6) ℤ) * (SectionPolynomial.polynomial terms)^2 :=
  SixKroneckerSquare.square_of_checked 63 (fun i => SixKroneckerBatch59.checked 4 i)

abbrev scaleAt (z : Parameters) (t : ℝ) : Coordinates :=
  CrossedScalePolynomial.scale moving (input z.val) t

def root (z : Parameters) : ℝ := SignedRadialRoot.root (shape z)

theorem root_eq_of_value_zero (z : Parameters) (t : ℝ) (ht : 0 < t) (hz : value (scaleAt z t) terms = 0) :
    root z = t := by
  apply SignedRadialRoot.root_eq (shape z) (by decide) ht
  rwa [CrossedScalePolynomial.eval_polynomial]

private theorem same_fixed (z : Parameters) (t : ℝ) :
    scaleAt z t 0 = input z.val 0 ∧ scaleAt z t 1 = input z.val 1 ∧
      scaleAt z t 2 = input z.val 2 ∧ scaleAt z t 4 = input z.val 4 := by
  unfold scaleAt CrossedScalePolynomial.scale
  simp only [if_neg (by decide : (0:Fin 6) ∉ moving),
    if_neg (by decide : (1:Fin 6) ∉ moving),if_neg (by decide : (2:Fin 6) ∉ moving),
    if_neg (by decide : (4:Fin 6) ∉ moving),and_self]

theorem quadratic_root_ne (z : Parameters) : quadratic (gap axes (scaleAt z (root z))) ≠ 0 := by
  apply SixChamberTriangleHeight.quadratic_ne_of_root
  · intro i
    have ht := SignedRadialRoot.root_pos (shape z)
    unfold scaleAt CrossedScalePolynomial.scale
    split
    · exact mul_pos ht (input_pos z i)
    · exact input_pos z i
  · obtain ⟨ha,hb,hc,he⟩ := same_fixed z (root z)
    rw [ha,hb,hc,he]
    exact z.property.admissible.merged_nonneg
  · rw [← CrossedScalePolynomial.eval_polynomial]
    exact SignedRadialRoot.eval_root (shape z)

private def refInput : Coordinates := ![1/2,1/2,1/2,1,361,1]

private theorem reference_parameters : ∃ z : Parameters, input z.val = refInput := by
  apply present
  · intro i
    fin_cases i <;> norm_num [refInput,Matrix.cons_val_zero',Matrix.cons_val_succ']
  · change Admissible (1/2) (1/2) (1/2) 361
    constructor <;> norm_num [merged,shifted]
  · change leading (1/2) (1/2) (1/2) 361 < 0
    norm_num [leading,size,discriminant]

private def ref : Parameters := Classical.choose reference_parameters
private theorem ref_input : input ref.val = refInput := Classical.choose_spec reference_parameters

private theorem ref_scale (t : ℝ) : scaleAt ref t = ![1/2,1/2,1/2,t,361,t] := by
  rw [scaleAt,ref_input]
  funext i
  fin_cases i
  · change (if (0:Fin 6) ∈ moving then t*(1/2) else 1/2) = 1/2
    rw [if_neg (by decide)]
  · change (if (1:Fin 6) ∈ moving then t*(1/2) else 1/2) = 1/2
    rw [if_neg (by decide)]
  · change (if (2:Fin 6) ∈ moving then t*(1/2) else 1/2) = 1/2
    rw [if_neg (by decide)]
  · change (if (3:Fin 6) ∈ moving then t*1 else 1) = t
    rw [if_pos (by decide),mul_one]
  · change (if (4:Fin 6) ∈ moving then t*361 else 361) = 361
    rw [if_neg (by decide)]
  · change (if (5:Fin 6) ∈ moving then t*1 else 1) = t
    rw [if_pos (by decide),mul_one]

private theorem ref_root : root ref = 8 := by
  apply root_eq_of_value_zero ref 8 (by norm_num)
  rw [ref_scale]
  exact SixChamberTriangleSeed.reference_zero

private theorem ref_K (t : ℝ) (ht : 0 < t) : quadratic (gap axes (scaleAt ref t)) ≠ 0 := by
  rw [ref_scale,SixChamberTriangleHeight.quadratic_formula]
  change (2:ℝ)*((1+t)*(1+t)+361*(1+t+t-1/2)) ≠ 0
  exact ne_of_gt (by nlinarith only [ht,sq_nonneg (1+t)])

theorem no_lift (z : Parameters) :
    ¬ ∃ v : Fin 14 → ℂ, (fun i => (v i).re) = heightScore (gap axes (scaleAt z (root z))) ∧
      SpectralMatching.hessian v *ᵥ v = 0 := by
  apply HessianRadialFamily.no_matching_lift axes moving terms 4 3 degree_bound
    (by decide) section_square (fun u : Parameters => input u.val) continuous_input shape
    quadratic_root_ne ref _ 2 1 (by norm_num) _ _
    7 5 (Or.inr rfl) _ _ z
  · change (SpectralMatching.hessian (heightScore (gap axes (scaleAt ref (root ref))))).charpoly.coeff 2 < 0
    rw [ref_root,ref_scale]
    exact SixChamberTriangleSeed.reference_hessian_sign
  · change (2:ℝ) ≤ root ref
    rw [ref_root]
    norm_num
  · intro t ht
    change quadratic (gap axes (scaleAt ref (root ref+t))) ≠ 0
    rw [ref_root]
    exact ref_K _ (by linarith only [(abs_lt.mp ht).1])
  · change sigNeg (clearedReal (gap axes (scaleAt ref (root ref-1)))).toQuadraticForm' = 7
    rw [ref_root,ref_scale,show (8:ℝ)-1=7 by norm_num]
    exact SixChamberTriangleSeed.index 0
  · change sigNeg (clearedReal (gap axes (scaleAt ref (root ref+1)))).toQuadraticForm' = 5
    rw [ref_root,ref_scale,show (8:ℝ)+1=9 by norm_num]
    exact SixChamberTriangleSeed.index 1

theorem budgetOn : BudgetSymmetry.BudgetOn ({0,3,4,7,9,12} : Finset (Fin 13)) := by
  have hs : ({0,3,4,7,9,12} : Finset (Fin 13)) = Finset.univ.map axes := by decide +kernel
  rw [hs]
  intro U A M μ x hr hμ hx hg hs _
  by_contra! hf
  apply HessianSectionBudget.contradiction_of_root_exclusion axes (SectionPolynomial.polynomial terms)
    section_square U A M μ x hr hμ hx hg hs hf
  intro y _ hy hc hzero
  have hB := SixChamberTriangleCosts.admissible_of_unitary U y (fun i => (hy i).le) hc
  change MvPolynomial.eval₂Hom (Int.castRingHom ℝ) y (SectionPolynomial.polynomial terms) = 0 at hzero
  rw [SectionPolynomial.eval₂_polynomial] at hzero
  have hLead := leading_neg_of_root y hy hB hzero
  obtain ⟨z,hz⟩ := present y hy hB hLead
  have hr : root z = 1 := by
    apply root_eq_of_value_zero z 1 zero_lt_one
    rw [scaleAt,CrossedScalePolynomial.scale_one,hz]
    exact hzero
  have he : scaleAt z (root z) = y := by
    rw [hr,scaleAt,CrossedScalePolynomial.scale_one,hz]
  have hv : SectionBudget.evaluate y ∘ SpectralCoefficientBound.sectionGap axes = gap axes y :=
    HessianRadialFamily.eval_section_gap axes y
  change quadratic (SectionBudget.evaluate y ∘ SpectralCoefficientBound.sectionGap axes) ≠ 0 ∧
    ¬ ∃ v : Fin 14 → ℂ,
      (fun i => (v i).re) = heightScore (SectionBudget.evaluate y ∘ SpectralCoefficientBound.sectionGap axes) ∧
      SpectralMatching.hessian v *ᵥ v = 0
  rw [hv,← he]
  exact ⟨quadratic_root_ne z,no_lift z⟩

end

end OMA.MDO4.SixChamberTriangle
