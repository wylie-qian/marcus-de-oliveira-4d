import MDO4.HessianReferenceData
import MDO4.HessianSectionBudget
import MDO4.SixKroneckerBatch37
import MDO4.SixKroneckerSquare
import MDO4.CompactTriangleDCFSigns
import MDO4.CompactTriangleRadial
import MDO4.CompactTriangleHeight
import MDO4.TwoPrincipalTriangleSeed

/-! The two-principal triangle support passes the canonical unitary budget. -/

namespace OMA.MDO4.TwoPrincipalTriangle

open Matrix Set QuadraticForm SpectralCubic
open TwoPrincipalTriangleCertificate (axes terms moving)
open TwoPrincipalTriangleParameters (Parameters input continuous_input present)
open CompactTriangleRadial (shape)
open CompactTriangleHeight (root scaleAt root_eq_of_value_zero quadratic_root_pos)
open HessianRadialFamily (gap clearedReal)
open SpectralTangent (heightScore)
open BlockGapCoordinates (ordinary ordinaryCost expectation exceptional)
open SectionPolynomial (value)
open SpectralOrbit (Unitary4)
open BlockGapRelabel (Mat rankTwoGap)
open SevenContactTarget (positiveSupport)
open ContactOrbitData (axis vertex ordinary_vertex exceptional_vertex)
open scoped BigOperators Matrix

noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 8500000

theorem section_square : SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes) =
    -(432 : MvPolynomial (Fin 6) ℤ) * (SectionPolynomial.polynomial terms)^2 :=
  SixKroneckerSquare.square_of_checked 38 (fun i => SixKroneckerBatch37.checked 1 i)

private def ref : Parameters := ⟨![0,1,1/3,777/55,12,12], by
  refine ⟨le_refl 0,?_⟩
  intro i hi
  fin_cases i
  · exact (hi rfl).elim
  all_goals norm_num [Matrix.cons_val_succ',Matrix.cons_val_zero']⟩

private theorem ref_input : input ref.val = ![1/2,1/2,1/2,777/55,12,12] := by
  funext i
  fin_cases i
  · change (1:ℝ)/(1+1)*(1+0) = 1/2
    norm_num
  · change (1:ℝ)/(1+1)/(1+0) = 1/2
    norm_num
  · change (1:ℝ)/(1+1)*((0:ℝ)^2/(1+0)+4*(1/3)/(1+1/3)) = 1/2
    norm_num
  · rfl
  · rfl
  · rfl

private theorem ref_scale (t : ℝ) : scaleAt ref t = ![1/2,1/2,1/2,t*(777/55),t*12,t*12] := by
  rw [scaleAt,ref_input]
  funext i
  fin_cases i
  · change (if (0:Fin 6) ∈ moving then t*(1/2) else 1/2) = 1/2
    rw [if_neg (by decide)]
  · change (if (1:Fin 6) ∈ moving then t*(1/2) else 1/2) = 1/2
    rw [if_neg (by decide)]
  · change (if (2:Fin 6) ∈ moving then t*(1/2) else 1/2) = 1/2
    rw [if_neg (by decide)]
  · change (if (3:Fin 6) ∈ moving then t*(777/55) else 777/55) = t*(777/55)
    rw [if_pos (by decide)]
  · change (if (4:Fin 6) ∈ moving then t*12 else 12) = t*12
    rw [if_pos (by decide)]
  · change (if (5:Fin 6) ∈ moving then t*12 else 12) = t*12
    rw [if_pos (by decide)]

private theorem ref_root : root ref = 1 := by
  apply root_eq_of_value_zero ref 1 zero_lt_one
  rw [ref_scale]
  simpa only [one_mul,TwoPrincipalTriangleSeed.reference] using TwoPrincipalTriangleSeed.reference_zero

private theorem ref_gap : gap axes (scaleAt ref (root ref)) = HessianReferenceData.gap 5 := by
  have ha : (axes : Fin 6 → Fin 13) = HessianReferenceData.axes 5 := by decide +kernel
  have hd : HessianReferenceData.denominator 5 = 4070 := by decide +kernel
  have hn : HessianReferenceData.numerators 5 = ![2035,2035,2035,57498,48840,48840] := by decide +kernel
  have he : (![1/2,1/2,1/2,777/55,12,12] : Fin 6 → ℝ) =
      fun i => (HessianReferenceData.numerators 5 i : ℝ)/(HessianReferenceData.denominator 5 : ℝ) := by
    rw [hd,hn]
    funext i
    fin_cases i <;> norm_num [Matrix.cons_val_succ',Matrix.cons_val_zero']
  rw [ref_root,ref_scale]
  simp only [one_mul]
  rw [he]
  funext i
  rw [gap,HessianReferenceData.gap_apply,ha]

private theorem ref_K (t : ℝ) : quadratic (gap axes (scaleAt ref t)) =
    5/2+(2874/55)*t+(53136/55)*t^2 := by
  rw [ref_scale,TwoPrincipalTriangleHeight.quadratic_formula]
  change 2*(1+(1/2)*(1/2)+(1-1/2)*(t*12)+(t*(777/55))*(t*12)+
    t*(777/55)+(t*12)*(1-1/2+t*(777/55)+t*12)) = _
  ring

private theorem no_lift (z : Parameters) :
    ¬ ∃ v : Fin 14 → ℂ, (fun i => (v i).re) = heightScore (gap axes (scaleAt z (root z))) ∧
      SpectralMatching.hessian v *ᵥ v = 0 := by
  apply HessianRadialFamily.no_matching_lift axes moving terms 5 5 TwoPrincipalTriangleCertificate.degree_bound
    (by decide) section_square (fun u : Parameters => input u.val) continuous_input shape
    (fun u => (quadratic_root_pos u).ne') ref _ (3/4) (1/2) (by norm_num) _ _
    7 5 (Or.inr rfl) _ _ z
  · change (SpectralMatching.hessian (heightScore (gap axes (scaleAt ref (root ref))))).charpoly.coeff 2 < 0
    rw [ref_gap]
    exact (HessianReferenceData.rank_and_sign 5).2
  · change (3/4 : ℝ) ≤ root ref
    rw [ref_root]
    norm_num
  · intro t ht
    change quadratic (gap axes (scaleAt ref (root ref+t))) ≠ 0
    rw [ref_root,ref_K]
    exact ne_of_gt (by nlinarith only [(abs_lt.mp ht).1,sq_nonneg ((1:ℝ)+t)])
  · change sigNeg (clearedReal (gap axes (scaleAt ref (root ref-1/2)))).toQuadraticForm' = 7
    rw [ref_root,ref_scale,show (1 : ℝ)-1/2 = 1/2 by norm_num]
    exact TwoPrincipalTriangleSeed.index 0
  · change sigNeg (clearedReal (gap axes (scaleAt ref (root ref+1/2)))).toQuadraticForm' = 5
    rw [ref_root,ref_scale,show (1 : ℝ)+1/2 = 3/2 by norm_num]
    exact TwoPrincipalTriangleSeed.index 1

private def support : Finset (Fin 13) := {0,1,3,8,9,11}

private theorem support_eq : support = Finset.univ.map axes := by decide +kernel

private theorem contradiction_ordered (U : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hr : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ p, rankTwoGap A M p = μ * (exceptional p + ∑ i, x i * ordinary i p))
    (hs : positiveSupport x = support) (horder : x 1 ≤ x 0)
    (hf : (∑ i, x i * ordinaryCost (weight U) i) < -expectation (weight U) exceptional) : False := by
  apply HessianSectionBudget.contradiction_of_root_exclusion axes (SectionPolynomial.polynomial terms)
    section_square U A M μ x hr hμ hx hg (hs.trans support_eq) hf
  intro y hyEq hy hc hq
  have hOrder : y 1 ≤ y 0 := by rw [hyEq]; exact horder
  change MvPolynomial.eval₂Hom (Int.castRingHom ℝ) y (SectionPolynomial.polynomial terms) = 0 at hq
  rw [SectionPolynomial.eval₂_polynomial] at hq
  have hC := TwoPrincipalTriangleBudget.caps U y hy hc
  have hdisc := CompactTriangleDCFSigns.discriminant_neg y hy hOrder hC hq
  obtain ⟨z,hz⟩ := present y hy hOrder (sub_pos.mp hC.slack_pos) hdisc
  have hR : root z = 1 := by
    apply root_eq_of_value_zero z 1 zero_lt_one
    rw [scaleAt,CrossedScalePolynomial.scale_one,hz]
    exact hq
  have hY : scaleAt z (root z) = y := by rw [hR,scaleAt,CrossedScalePolynomial.scale_one,hz]
  have he : SectionBudget.evaluate y ∘ SpectralCoefficientBound.sectionGap axes = gap axes y :=
    HessianRadialFamily.eval_section_gap axes y
  change quadratic (SectionBudget.evaluate y ∘ SpectralCoefficientBound.sectionGap axes) ≠ 0 ∧
    ¬ ∃ v : Fin 14 → ℂ,
      (fun i => (v i).re) = heightScore (SectionBudget.evaluate y ∘ SpectralCoefficientBound.sectionGap axes) ∧
      SpectralMatching.hessian v *ᵥ v = 0
  rw [he,← hY]
  exact ⟨(quadratic_root_pos z).ne',no_lift z⟩

private theorem swap_axes : axis 2 0 = 1 ∧ axis 2 1 = 0 := by decide +kernel
private theorem swap_support : ∀ i : Fin 13, axis 2 i ∈ support ↔ i ∈ support := by decide +kernel

/-- Both orders of the principal coefficients pass the actual unitary budget. -/
theorem budgetOn : BudgetSymmetry.BudgetOn ({0,1,3,8,9,11} : Finset (Fin 13)) := by
  change BudgetSymmetry.BudgetOn support
  intro U A M μ x hA hμ hx hg hs _
  by_contra! hf
  by_cases hOrder : x 1 ≤ x 0
  · exact contradiction_ordered U A M μ x hA hμ hx hg hs hOrder hf
  let Y := x ∘ axis 2
  let V := BudgetSymmetry.stabilizerUnitary 2 U
  let B := BudgetSymmetry.stabilizerMatrix 2 A
  have hB : B.rank ≤ 2 := (BudgetSymmetry.rank_stabilizerMatrix 2 A).trans_le hA
  have hY (i : Fin 13) : 0 ≤ Y i := hx (axis 2 i)
  have hsY : positiveSupport Y = support := by
    ext i
    have he : i ∈ positiveSupport Y ↔ axis 2 i ∈ positiveSupport x := by simp [positiveSupport,Y]
    rw [he,hs]
    exact swap_support i
  have hgY (p : Fin 24) : rankTwoGap B M p = μ * (exceptional p + ∑ i, Y i * ordinary i p) := by
    rw [BudgetSymmetry.gap_stabilizer 2 A M p,hg,exceptional_vertex]
    rw [← Equiv.sum_comp (axis 2) (fun i => x i*ordinary i (vertex 2 p))]
    simp only [ordinary_vertex]
    rfl
  have hfY : (∑ i, Y i * ordinaryCost (weight V) i) < -expectation (weight V) exceptional := by
    simp only [V,BudgetSymmetry.ordinaryCost_stabilizer,BudgetSymmetry.exceptional_stabilizer,
      Y,Function.comp_apply]
    exact (Equiv.sum_comp (axis 2) (fun i => x i * ordinaryCost (weight U) i)).trans_lt hf
  have hOrderY : Y 1 ≤ Y 0 := by
    simpa only [Y,Function.comp_apply,swap_axes.1,swap_axes.2] using (lt_of_not_ge hOrder).le
  exact contradiction_ordered V B M μ Y hB hμ hY hgY hsY hOrderY hfY

end

end OMA.MDO4.TwoPrincipalTriangle
