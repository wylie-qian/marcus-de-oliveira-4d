import MDO4.HessianReferenceData
import MDO4.HessianSectionBudget
import MDO4.PrincipalTriangleRoots
import MDO4.PrincipalTriangleSeed
import MDO4.SixKroneckerBatch7
import MDO4.SixKroneckerSquare

/-! The three-principal triangle support passes the canonical unitary budget. -/

namespace OMA.MDO4.PrincipalTriangle

open Matrix Set QuadraticForm SpectralCubic
open PrincipalTriangleCertificate (axes terms moving principalIndex)
open PrincipalTriangleDomain (Feasible Triangle domain sum_complement)
open PrincipalTriangleRoots (Parameters input shape root scaleAt root_eq_of_value_zero)
open HessianRadialFamily (gap clearedReal)
open SpectralTangent (heightScore)
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open SectionPolynomial (value)
open scoped BigOperators Matrix

noncomputable section

set_option maxRecDepth 8500
set_option maxHeartbeats 5000000

theorem section_square : SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes) =
    -(432 : MvPolynomial (Fin 6) ℤ) * (SectionPolynomial.polynomial terms)^2 :=
  SixKroneckerSquare.square_of_checked 10 (fun i => SixKroneckerBatch7.checked 3 i)

private def side : ℝ := Real.sqrt (1/2)

private theorem side_pos : 0 < side := Real.sqrt_pos.mpr (by norm_num)

private theorem side_square : side^2 = 1/2 := Real.sq_sqrt (by norm_num)

private def ref : Parameters :=
  (⟨fun _ => side,by
    constructor
    · intro i
      refine ⟨side_pos,?_⟩
      have hCard : (Finset.univ.erase i).card = 2 := by simp [Finset.card_erase_of_mem,Fintype.card_fin]
      have hs : (∑ j ∈ Finset.univ.erase i, side) = 2*side := by simp [hCard,two_mul]
      rw [hs]
      linarith only [side_pos]
    · refine ⟨fun _ => 1,fun _ => zero_lt_one,fun _ _ _ => by norm_num,?_⟩
      norm_num [side_square]⟩,
   ⟨fun _ => 1,fun _ => zero_lt_one⟩)

private theorem ref_input : input ref = ![1/2,1/2,1/2,1,1,1] := by
  funext i
  fin_cases i <;> first | exact side_square | rfl

private theorem ref_scale (t : ℝ) : scaleAt ref t = ![1/2,1/2,1/2,t,t,t] := by
  rw [scaleAt,ref_input]
  funext i
  fin_cases i <;> first | rfl | exact mul_one _

private theorem ref_root : root ref = 12 := by
  apply root_eq_of_value_zero ref 12 (by norm_num)
  rw [ref_scale]
  exact PrincipalTriangleSeed.reference_zero

private theorem ref_gap : gap axes (scaleAt ref (root ref)) = HessianReferenceData.gap 3 := by
  have ha : (axes : Fin 6 → Fin 13) = HessianReferenceData.axes 3 := by decide +kernel
  have hd : HessianReferenceData.denominator 3 = 26 := by decide +kernel
  have hn : HessianReferenceData.numerators 3 = ![13,13,13,312,312,312] := by decide +kernel
  have he : (![1/2,1/2,1/2,12,12,12] : Fin 6 → ℝ) =
      fun i => (HessianReferenceData.numerators 3 i : ℝ)/(HessianReferenceData.denominator 3 : ℝ) := by
    rw [hd,hn]
    funext i
    fin_cases i <;> norm_num [Matrix.cons_val_succ',Matrix.cons_val_zero']
  rw [ref_root,ref_scale,he]
  funext i
  rw [gap,HessianReferenceData.gap_apply,ha]

private theorem ref_K (t : ℝ) : quadratic (gap axes (scaleAt ref t)) = 7/2+3*t+6*t^2 := by
  rw [ref_scale,PrincipalTriangleRoots.quadratic_formula]
  change 2*(1+(1/2)*(1/2)+(1/2)*(1/2)+(1/2)*(1/2)+(1-1/2)*t+(1-1/2)*t+(1-1/2)*t+t*t+t*t+t*t) = _
  ring

private theorem no_lift (z : Parameters) :
    ¬ ∃ v : Fin 14 → ℂ, (fun i => (v i).re) = heightScore (gap axes (scaleAt z (root z))) ∧
      SpectralMatching.hessian v *ᵥ v = 0 := by
  apply HessianRadialFamily.no_matching_lift axes moving terms 5 5 PrincipalTriangleCertificate.degree_bound
    (by decide) section_square input PrincipalTriangleRoots.continuous_input shape
    (fun u => (PrincipalTriangleRoots.quadratic_root_pos u).ne') ref _ 2 1 (by norm_num) _ _
    7 5 (Or.inr rfl) _ _ z
  · change (SpectralMatching.hessian (heightScore (gap axes (scaleAt ref (root ref))))).charpoly.coeff 2 < 0
    rw [ref_gap]
    exact (HessianReferenceData.rank_and_sign 3).2
  · change (2 : ℝ) ≤ root ref
    rw [ref_root]
    norm_num
  · intro t ht
    change quadratic (gap axes (scaleAt ref (root ref+t))) ≠ 0
    rw [ref_root,ref_K]
    exact ne_of_gt (by nlinarith only [(abs_lt.mp ht).1,sq_nonneg ((12 : ℝ)+t)])
  · change sigNeg (clearedReal (gap axes (scaleAt ref (root ref-1)))).toQuadraticForm' = 7
    rw [ref_root,ref_scale,show (12 : ℝ)-1 = 11 by norm_num]
    exact PrincipalTriangleSeed.index 0
  · change sigNeg (clearedReal (gap axes (scaleAt ref (root ref+1)))).toQuadraticForm' = 5
    rw [ref_root,ref_scale,show (12 : ℝ)+1 = 13 by norm_num]
    exact PrincipalTriangleSeed.index 1

private def principalEmbedding : Fin 3 ↪ Fin 6 := ⟨principalIndex, Fin.castAdd_injective 3 3⟩

private theorem projected_budget (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    Feasible (x ∘ principalIndex) := by
  have he : ∀ i, ContactOrbitData.axis 0 (PrincipalCharts.firstThree i) = axes (principalEmbedding i) := by decide +kernel
  apply PrincipalTriangleDomain.feasible_of_unitary (BudgetSymmetry.stabilizerUnitary 0 U) (x ∘ principalIndex)
    (fun i => hx (principalIndex i))
  exact SectionEmbedding.restrict_budget U 0 PrincipalCharts.firstThree axes principalEmbedding he x hx hc

/-- The six axes of the three-principal triangle pass the original unitary budget. -/
theorem budgetOn : BudgetSymmetry.BudgetOn ({0,1,2,7,9,12} : Finset (Fin 13)) := by
  have hs : ({0,1,2,7,9,12} : Finset (Fin 13)) = Finset.univ.map axes := by decide +kernel
  rw [hs]
  intro U A M μ x hr hμ hx hgap hs _
  by_contra! hf
  apply HessianSectionBudget.contradiction_of_root_exclusion axes (SectionPolynomial.polynomial terms)
    section_square U A M μ x hr hμ hx hgap hs hf
  intro y _ hy hc hq
  have hProj := projected_budget U y (fun i => (hy i).le) hc
  change MvPolynomial.eval₂Hom (Int.castRingHom ℝ) y (SectionPolynomial.polynomial terms) = 0 at hq
  rw [SectionPolynomial.eval₂_polynomial] at hq
  obtain ⟨z,hInput,hRoot⟩ := PrincipalTriangleRoots.parameter_of_root y hy hProj hq
  have hY : scaleAt z (root z) = y := by rw [scaleAt,hRoot,CrossedScalePolynomial.scale_one,hInput]
  have he : SectionBudget.evaluate y ∘ SpectralCoefficientBound.sectionGap axes = gap axes y :=
    HessianRadialFamily.eval_section_gap axes y
  change quadratic (SectionBudget.evaluate y ∘ SpectralCoefficientBound.sectionGap axes) ≠ 0 ∧
    ¬ ∃ v : Fin 14 → ℂ,
      (fun i => (v i).re) = heightScore (SectionBudget.evaluate y ∘ SpectralCoefficientBound.sectionGap axes) ∧
      SpectralMatching.hessian v *ᵥ v = 0
  rw [he,← hY]
  exact ⟨(PrincipalTriangleRoots.quadratic_root_pos z).ne', no_lift z⟩

end

end OMA.MDO4.PrincipalTriangle
