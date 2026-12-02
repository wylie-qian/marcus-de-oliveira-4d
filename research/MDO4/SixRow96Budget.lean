import MDO4.SixRow96Scalar
import MDO4.SixRow96Tail
import MDO4.SixRow96InertiaParity
import MDO4.HessianSectionBudget

/-! A strict-budget root of section 96 has incompatible matching quadrics. -/
namespace OMA.MDO4.SixRow96Budget

open scoped BigOperators Matrix Polynomial Topology
open Set Filter Matrix Polynomial QuadraticForm SpectralCubic
open SixRow96Radial (axes terms moving radial wTable coeff_zero coeff_five chi crossedMass)
open SixRow96Spectrum (along curve shifted eval_curve eval_hessian along_symm continuous_along det_ne_zero quadratic_pos)
open SixRow96Tail (far far_index start_index continuous_path)
open SpectralTangent (heightScore)
open SpectralMatching (hessian)
open SpectralRootOrder (clearedHessian)
open SectionPolynomial (value)
open CrossedScalePolynomial (scale)
open SixRow96ChartGeometry (Vec Capped)

set_option maxRecDepth 14000
set_option maxHeartbeats 2500000

private theorem chi_negative (x : Vec) (hx : ∀ i, 0 < x i) (hz : (radial x).eval 1 = 0)
    (h : 0 < value x (wTable 4)) : chi x < 0 := by
  have h5 := SixRow96Radial.leading_at_root x hz
  rw [coeff_five] at h5
  have hcross : 0 ≤ crossedMass x := by
    unfold crossedMass
    exact mul_nonneg (mul_nonneg (mul_nonneg (hx 3).le (hx 4).le) (hx 5).le)
      (add_nonneg (add_nonneg (mul_nonneg (hx 3).le (hx 4).le) (mul_nonneg (hx 3).le (hx 5).le))
        (mul_nonneg (hx 4).le (hx 5).le))
  exact neg_of_mul_neg_right (h5.trans_lt (neg_lt_zero.mpr h)) hcross

private theorem left_index (x : Vec) (hx : ∀ i, 0 ≤ x i)
    (hP : ∀ t : ℝ, 0 < t → t < 1 → 0 < (radial x).eval t) {t : ℝ} (ht : t ∈ Ico 0 1) :
    sigNeg (along x t).toQuadraticForm' = 7 := by
  have hA : Continuous (along x) := continuous_path (fun _ => x) id continuous_const continuous_id
  have hn (u : ℝ) (hu : u ∈ Ico 0 1) : (along x u).det ≠ 0 := by
    apply det_ne_zero x hu.1 hx
    rcases hu.1.eq_or_lt with h | h
    · rw [← h,← Polynomial.coeff_zero_eq_eval_zero,coeff_zero]
      have hPos (i : Fin 6) : 0 < 1+x i := zero_lt_one.trans_le (le_add_of_nonneg_right (hx i))
      exact (pow_pos (mul_pos (mul_pos (hPos 0) (hPos 1)) (hPos 2)) 3).ne'
    · exact (hP u h hu.2).ne'
  exact (SpectralInertia.sigNeg_eq_on_preconnected _ hA isPreconnected_Ico (fun u _ => along_symm x u)
    hn ht (by norm_num : (0:ℝ) ∈ Ico 0 1)).trans (start_index x hx)

private theorem right_index (x : Vec) (hx : ∀ i, 0 < x i) (hchi : chi x < 0)
    (hN : ∀ t : ℝ, 1 < t → (radial x).eval t < 0) {t : ℝ} (ht : t ∈ Ioi 1) :
    sigNeg (along x t).toQuadraticForm' = 5 := by
  have hA : Continuous (along x) := continuous_path (fun _ => x) id continuous_const continuous_id
  have hn (u : ℝ) (hu : u ∈ Ioi 1) : (along x u).det ≠ 0 :=
    det_ne_zero x (zero_le_one.trans (mem_Ioi.mp hu).le) (fun i => (hx i).le) (hN u hu).ne
  have hf : far x ∈ Ioi 1 := (by norm_num : (1:ℝ)<14).trans_le (SixRow96Tail.far_lower x hx hchi)
  exact (SpectralInertia.sigNeg_eq_on_preconnected _ hA isPreconnected_Ioi (fun u _ => along_symm x u)
    hn ht hf).trans (far_index x hx hchi)

set_option maxHeartbeats 4000000 in
private theorem no_lift (x : Vec) (hx : ∀ i, 0 < x i) (hz : (radial x).eval 1 = 0)
    (hSigns : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ k, 0 < value (scale moving x t) (wTable k)) :
    ¬ ∃ z : Fin 14 → ℂ, (fun i => (z i).re) = heightScore (HessianRadialFamily.gap axes x) ∧
      hessian z *ᵥ z = 0 := by
  let g := curve x
  let q := shifted x
  let A (t : ℝ) := (clearedHessian g).map (evalRingHom t)
  obtain ⟨hDer,hL,hR⟩ := SixRow96Radial.simple_unique x hz hSigns
  have hχ : chi x < 0 := chi_negative x hx hz (by simpa [CrossedScalePolynomial.scale_one] using hSigns 1 zero_lt_one le_rfl 4)
  have hCoe₀ : q.coeff 0 = 0 := by
    change (shifted x).coeff 0 = 0
    rw [shifted,Polynomial.coeff_C_mul,SignedRadialRoot.shifted_coeff_zero,hz,mul_zero]
  have hCoe₁ : q.coeff 1 ≠ 0 := by
    change (shifted x).coeff 1 ≠ 0
    rw [shifted,Polynomial.coeff_C_mul,SignedRadialRoot.shifted_coeff_one]
    exact mul_ne_zero (by norm_num) hDer.ne
  have hG₀ : evalRingHom 0 ∘ g = HessianRadialFamily.gap axes x := by
    change evalRingHom 0 ∘ curve x = _
    rw [eval_curve,add_zero,CrossedScalePolynomial.scale_one]
  have hK : 0 < quadratic (evalRingHom 0 ∘ g) := by
    rw [hG₀]
    exact quadratic_pos x (fun i => (hx i).le)
  have hA : Continuous A := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact Polynomial.continuous _
  have hA₀ : A 0 = (3*quadratic (evalRingHom 0 ∘ g)) • hessian (heightScore (evalRingHom 0 ∘ g)) :=
    SpectralRootOrder.eval_clearedHessian g 0 hK.ne'
  have hP : (0:ℝ) ∈ closure (Ioi 0) := by simp [closure_Ioi]
  have hN : (0:ℝ) ∈ closure (Ioo (-1) 0) := by
    rw [closure_Ioo ((by norm_num : (-1:ℝ)<0).ne)]
    exact ⟨by norm_num,le_rfl⟩
  have h5 : ∃ᶠ t in 𝓝 (0:ℝ), sigNeg (A t).toQuadraticForm' = 5 := by
    apply (mem_closure_iff_frequently.mp hP).mono
    intro t ht
    change sigNeg ((clearedHessian (curve x)).map (evalRingHom t)).toQuadraticForm' = 5
    rw [eval_hessian]
    exact right_index x hx hχ hR (t := 1+t) (mem_Ioi.mpr (lt_add_of_pos_right _ (mem_Ioi.mp ht)))
  have h7 : ∃ᶠ t in 𝓝 (0:ℝ), sigNeg (A t).toQuadraticForm' = 5+2 := by
    apply (mem_closure_iff_frequently.mp hN).mono
    intro t ht
    change sigNeg ((clearedHessian (curve x)).map (evalRingHom t)).toQuadraticForm' = 7
    rw [eval_hessian]
    exact left_index x (fun i => (hx i).le) hL (t := 1+t) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hD := SixRow96Spectrum.curve_determinant x
  let H := hessian (heightScore (evalRingHom 0 ∘ g))
  have hr : H.rank = 12 := SpectralRootOrder.rank_hessian_at_simple_matching_root g q hD hCoe₀ hCoe₁ hK.ne' 5 h5 h7
  have hs : 0 < 3*quadratic (evalRingHom 0 ∘ g) := mul_pos (by norm_num) hK
  have hrA : (A 0).rank = 12 := by
    rw [hA₀,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr hs.ne')]
    exact hr
  have hSym : (A 0).IsSymm := by
    change (((clearedHessian (curve x)).map (evalRingHom 0)) : Matrix (Fin 14) (Fin 14) ℝ).IsSymm
    rw [eval_hessian]
    exact along_symm _ _
  have hi := SixRow96InertiaParity.junction_index A hA hSym hrA h5 h7
  rw [hA₀,HessianDiagonalCertificate.sigNeg_pos_smul _ hs] at hi
  obtain ⟨e,he⟩ := SixRow96InertiaParity.negative_minor H (hessian_transpose _) hr hi
  have hb := SpectralTangent.no_matching_lift_of_simple_matching_root g q e hD hCoe₀ hCoe₁ hK.ne' 5 h5 h7 he
  rwa [hG₀] at hb

/-- The five exact coefficient charts exclude every matching root on the genuine budget. -/
theorem budgetOn_of_checked (hCheck : SixRow96Scalar.ChartLower) :
    BudgetSymmetry.BudgetOn ({3,4,5,8,9,11} : Finset (Fin 13)) := by
  rw [show ({3,4,5,8,9,11} : Finset (Fin 13)) = Finset.univ.map axes by decide +kernel]
  intro U A M μ x hr hμ hx hgap hs _
  by_contra! hf
  apply HessianSectionBudget.contradiction_of_root_exclusion axes (SectionPolynomial.polynomial terms)
    SixRow96Spectrum.section_square U A M μ x hr hμ hx hgap hs hf
  intro y _ hy hc hq
  have hCap := SixRow96Scalar.caps_of_budget U y (fun i => (hy i).le) hc
  have hZ : (radial y).eval 1 = 0 := by
    change MvPolynomial.eval₂Hom (Int.castRingHom ℝ) y (SectionPolynomial.polynomial terms) = 0 at hq
    rw [SectionPolynomial.eval₂_polynomial] at hq
    simpa only [SixRow96Radial.eval_radial,CrossedScalePolynomial.scale_one] using hq
  have hSigns (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) (k : Fin 5) :
      0 < value (scale moving y t) (wTable k) :=
    SixRow96Scalar.extrapolator_pos hCheck _ (SixRow96Scalar.scale_positive y hy ht)
      (SixRow96Scalar.caps_scale y (fun i => (hy i).le) hCap ht ht₁) k
  have hGap : SectionBudget.evaluate y ∘ SpectralCoefficientBound.sectionGap axes = HessianRadialFamily.gap axes y :=
    HessianRadialFamily.eval_section_gap axes y
  change quadratic (SectionBudget.evaluate y ∘ SpectralCoefficientBound.sectionGap axes) ≠ 0 ∧
    ¬ ∃ v : Fin 14 → ℂ, (fun i => (v i).re) =
      heightScore (SectionBudget.evaluate y ∘ SpectralCoefficientBound.sectionGap axes) ∧ hessian v *ᵥ v = 0
  rw [hGap]
  exact ⟨(quadratic_pos y (fun i => (hy i).le)).ne',no_lift y hy hZ hSigns⟩

end OMA.MDO4.SixRow96Budget
