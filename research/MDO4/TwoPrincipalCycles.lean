import MDO4.HessianReferenceData
import MDO4.HessianSectionBudget
import MDO4.PrincipalSectionPositivity
import MDO4.SixKroneckerBatch42
import MDO4.SixKroneckerSquare
import MDO4.TwoPrincipalCycleRoots
import MDO4.TwoPrincipalCycleSeed

/-! The two-principal, four-cycle support passes the original unitary budget. -/

namespace OMA.MDO4.TwoPrincipalCycles

open Matrix Set QuadraticForm SpectralCubic
open TwoPrincipalCycleCharts (axes terms moving scale base small_pos band_pos cutNum cutDen principal fixed secondPrincipal)
open TwoPrincipalCycleRoots (Parameters ref root shape root_eq_of_value_zero ref_scale)
open HessianRadialFamily (gap clearedReal)
open SpectralTangent (heightScore)
open BlockGapCoordinates (ordinary exceptional expectation ordinaryCost)
open BlockGapRelabel (Mat rankTwoGap)
open SpectralOrbit (Unitary4)
open SevenContactTarget (positiveSupport)
open ContactOrbitData (axis vertex ordinary_vertex exceptional_vertex)
open scoped BigOperators Matrix

set_option maxRecDepth 8500
set_option maxHeartbeats 5000000

/-- The exact matching square from the three integer determinant checks for section 46. -/
theorem section_square : SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes) =
    -(432 : MvPolynomial (Fin 6) ℤ) * (SectionPolynomial.polynomial terms)^2 :=
  SixKroneckerSquare.square_of_checked 46 (fun i => SixKroneckerBatch42.checked 4 i)

private theorem ref_root : root ref = 10 := by
  apply root_eq_of_value_zero ref 10 (by norm_num)
  rw [ref_scale]
  exact TwoPrincipalCycleSeed.reference_zero

private theorem ref_gap : gap axes (scale ref.val (root ref)) = HessianReferenceData.gap 2 := by
  have ha : (axes : Fin 6 → Fin 13) = HessianReferenceData.axes 2 := by decide +kernel
  have hd : HessianReferenceData.denominator 2 = 536 := by decide +kernel
  have hn : HessianReferenceData.numerators 2 = ![2144,67,5360,5360,536,536] := by decide +kernel
  have he : (![4,1/8,10,10,1,1] : Fin 6 → ℝ) =
      fun i => (HessianReferenceData.numerators 2 i : ℝ)/(HessianReferenceData.denominator 2 : ℝ) := by
    rw [hd,hn]
    funext i
    fin_cases i <;> norm_num [Matrix.cons_val_succ', Matrix.cons_val_zero']
  rw [ref_root, ref_scale, he]
  funext i
  rw [gap, HessianReferenceData.gap_apply, ha]

private theorem ref_K (t : ℝ) : quadratic (gap axes (scale ref.val t)) = 13/2-4*t := by
  have hN : cutNum ref.val = 13/4 := by norm_num [ref,cutNum,secondPrincipal,principal,fixed]
  have hD : cutDen ref.val = 2 := by norm_num [ref,cutDen]
  rw [TwoPrincipalCycleRoots.quadratic_scale,hN,hD]
  ring

private theorem no_lift (z : Parameters) :
    ¬ ∃ v : Fin 14 → ℂ, (fun i => (v i).re) = heightScore (gap axes (scale z.val (root z))) ∧
      SpectralMatching.hessian v *ᵥ v = 0 := by
  apply HessianRadialFamily.no_matching_lift axes moving terms 4 3 TwoPrincipalCycleCharts.degree_bound
    (by decide) section_square (fun u : Parameters => base u.val) TwoPrincipalCycleRoots.continuous_base shape
    (fun u => (TwoPrincipalCycleRoots.quadratic_neg_at_root u).ne) ref _ 2 1 (by norm_num) _ _
    7 5 (Or.inr rfl) _ _ z
  · change (SpectralMatching.hessian (heightScore (gap axes (scale ref.val (root ref))))).charpoly.coeff 2 < 0
    rw [ref_gap]
    exact (HessianReferenceData.rank_and_sign 2).2
  · change (2 : ℝ) ≤ root ref
    rw [ref_root]
    norm_num
  · intro t ht
    change quadratic (gap axes (scale ref.val (root ref+t))) ≠ 0
    rw [ref_root,ref_K]
    exact ne_of_lt (by linarith only [(abs_lt.mp ht).1])
  · change sigNeg (clearedReal (gap axes (scale ref.val (root ref-1)))).toQuadraticForm' = 7
    rw [ref_root,ref_scale,show (10 : ℝ)-1 = 9 by norm_num]
    exact TwoPrincipalCycleSeed.index 0
  · change sigNeg (clearedReal (gap axes (scale ref.val (root ref+1)))).toQuadraticForm' = 5
    rw [ref_root,ref_scale,show (10 : ℝ)+1 = 11 by norm_num]
    exact TwoPrincipalCycleSeed.index 1

private def support : Finset (Fin 13) := {0,1,9,10,11,12}

private theorem support_eq : support = Finset.univ.map axes := by decide +kernel

private theorem principalProduct (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    x 0*x 1 < 1 := by
  have h := PrincipalSectionPositivity.unitary_slack_pos U axes 0 {1}
    (by decide +kernel) (by decide +kernel) (by decide) x hx hcost
  simpa only [Finset.sum_singleton] using sub_pos.mp h

private theorem contradiction_ordered (U : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hr : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ p, rankTwoGap A M p = μ * (exceptional p + ∑ i, x i * ordinary i p))
    (hs : positiveSupport x = support) (horder : x 1 ≤ x 0)
    (hf : (∑ i, x i * ordinaryCost (weight U) i) < -expectation (weight U) exceptional) : False := by
  apply HessianSectionBudget.contradiction_of_root_exclusion axes (SectionPolynomial.polynomial terms)
    section_square U A M μ x hr hμ hx hg (hs.trans support_eq) hf
  intro y hyEq hy hc hq
  have hy₀ (i : Fin 6) : 0 ≤ y i := (hy i).le
  have hOrder : y 1 ≤ y 0 := by rw [hyEq]; exact horder
  have hab := principalProduct U y hy₀ hc
  change MvPolynomial.eval₂Hom (Int.castRingHom ℝ) y (SectionPolynomial.polynomial terms) = 0 at hq
  rw [SectionPolynomial.eval₂_polynomial] at hq
  have hLarge : 1+y 4+y 5 < y 0 := by
    by_contra! h
    rcases lt_or_ge (y 0) 1 with hlt | hge
    · exact (small_pos y hy₀ hlt (hOrder.trans_lt hlt)).ne' hq
    · exact (band_pos y hy₀ hge hab h).ne' hq
  obtain ⟨z, hz⟩ := TwoPrincipalCycleRoots.scaled_form y hy hab hLarge
  have hR : root z = y 3 := root_eq_of_value_zero z _ (hy 3) (by rwa [hz])
  have hY : scale z.val (root z) = y := by rwa [hR]
  have he : SectionBudget.evaluate y ∘ SpectralCoefficientBound.sectionGap axes = gap axes y :=
    HessianRadialFamily.eval_section_gap axes y
  change quadratic (SectionBudget.evaluate y ∘ SpectralCoefficientBound.sectionGap axes) ≠ 0 ∧
    ¬ ∃ v : Fin 14 → ℂ,
      (fun i => (v i).re) = heightScore (SectionBudget.evaluate y ∘ SpectralCoefficientBound.sectionGap axes) ∧
      SpectralMatching.hessian v *ᵥ v = 0
  rw [he,← hY]
  exact ⟨(TwoPrincipalCycleRoots.quadratic_neg_at_root z).ne, no_lift z⟩

private theorem swap_axes : axis 2 0 = 1 ∧ axis 2 1 = 0 := by decide +kernel

private theorem swap_support : ∀ i : Fin 13, axis 2 i ∈ support ↔ i ∈ support := by decide +kernel

/-- Both orders of the two principal coefficients pass the canonical unitary budget. -/
theorem budgetOn : BudgetSymmetry.BudgetOn ({0,1,9,10,11,12} : Finset (Fin 13)) := by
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
    rw [BudgetSymmetry.gap_stabilizer 2 A M p, hg, exceptional_vertex]
    rw [← Equiv.sum_comp (axis 2) (fun i => x i * ordinary i (vertex 2 p))]
    simp only [ordinary_vertex]
    rfl
  have hfY : (∑ i, Y i * ordinaryCost (weight V) i) < -expectation (weight V) exceptional := by
    simp only [V, BudgetSymmetry.ordinaryCost_stabilizer, BudgetSymmetry.exceptional_stabilizer,
      Y, Function.comp_apply]
    exact (Equiv.sum_comp (axis 2) (fun i => x i * ordinaryCost (weight U) i)).trans_lt hf
  have hOrderY : Y 1 ≤ Y 0 := by
    simpa only [Y,Function.comp_apply,swap_axes.1,swap_axes.2] using (lt_of_not_ge hOrder).le
  exact contradiction_ordered V B M μ Y hB hμ hY hgY hsY hOrderY hfY

end OMA.MDO4.TwoPrincipalCycles
