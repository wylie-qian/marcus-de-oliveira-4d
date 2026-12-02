import MDO4.HessianMatchingFamily
import MDO4.HessianReferenceData
import MDO4.HessianSectionBudget
import MDO4.MixedPrincipalRoots
import MDO4.MixedPrincipalSeed
import MDO4.SixKroneckerBatch87
import MDO4.SixKroneckerSquare

/-! The principal and five four-cycle section has no real matching lifts on its positive roots. -/

namespace OMA.MDO4.MixedPrincipal

open Filter Set Matrix Polynomial SpectralCubic QuadraticForm
open MixedPrincipalData (axes terms gap q coefficient coefficientTable crossSum k₀)
open MixedPrincipalRoots
open MixedPrincipalThreshold (Crossed)
open SpectralRootOrder (clearedHessian)
open SpectralTangent (heightScore)
open scoped BigOperators Matrix Polynomial Topology

noncomputable section

set_option maxRecDepth 4500
set_option maxHeartbeats 1800000

attribute [local irreducible] MixedPrincipalData.coefficient

private abbrev Mat := Matrix (Fin 14) (Fin 14) ℝ

/-- The exact matching square for this six-axis section. -/
theorem section_square :
    SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes) =
      -(432 : MvPolynomial (Fin 6) ℤ) * (SectionPolynomial.polynomial terms)^2 :=
  SixKroneckerSquare.square_of_checked 87 SixKroneckerBatch87.checked

private def line (u : Crossed) (r : ℝ) : Fin 6 → ℝ[X] := Fin.cases (C r - X) (C ∘ u)

private def curve (u : Crossed) (r : ℝ) : Fin 14 → ℝ[X] := gap (line u r)

private def lineFactor (u : Crossed) (r : ℝ) : ℝ[X] :=
  4 * (C (-coefficient 1 u - 2*r*coefficient 2 u) + X*C (coefficient 2 u))

private def matching (u : Crossed) (r : ℝ) : ℝ[X] := X * lineFactor u r

private theorem matching_eq (u : Crossed) (r : ℝ) (hr : q u r = 0) :
    matching u r = 4 * SectionPolynomial.value (line u r) terms := by
  have hc (n : ℕ) : coefficient n (C ∘ u) = C (coefficient n u) := by
    simpa only [MixedPrincipalData.coefficient] using (SectionFactorization.map_value C u (coefficientTable n)).symm
  have hz := congrArg (C : ℝ →+* ℝ[X]) hr
  simp only [q, map_add, map_mul, map_pow, map_zero] at hz
  unfold line
  rw [MixedPrincipalData.value_eq]
  simp only [q, hc, matching, lineFactor, map_sub, map_neg, map_mul, map_ofNat]
  linear_combination -4 * hz

private theorem determinant_eq (u : Crossed) (r : ℝ) (hr : q u r = 0) :
    (clearedHessian (curve u r)).det =
      (matching u r)^2 * (-(3 : ℝ[X])^14 * (quadratic (curve u r))^12) := by
  apply SpectralTangent.cleared_det_of_eliminant_square
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom ℝ[X]) (line u r)) section_square
  rw [SpectralEliminant.map_eliminant, MixedPrincipalData.eval_section_gap,
    map_mul, map_neg, map_ofNat, map_pow, SectionPolynomial.eval₂_polynomial] at h
  change SpectralEliminant.eliminant (curve u r) = _ at h
  rw [h, matching_eq u r hr]
  ring

private theorem eval_curve (u : Crossed) (r t : ℝ) :
    evalRingHom t ∘ curve u r = gap (Fin.cases (r - t) u) := by
  rw [curve, MixedPrincipalData.map_gap]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [line, Function.comp_apply]

private theorem eval_quadratic (u : Crossed) (r t : ℝ) :
    evalRingHom t (quadratic (curve u r)) = 2 * (k₀ u - (r-t)*crossSum u) := by
  have he : evalRingHom t (quadratic (curve u r)) = quadratic (evalRingHom t ∘ curve u r) := by
    rw [quadratic, SpectralEliminant.map_polar]
    congr 1
    funext i
    simp [ones]
  rw [he, eval_curve, MixedPrincipalData.quadratic_gap]

private theorem matching_zero (u : Crossed) (r : ℝ) : (matching u r).coeff 0 = 0 := by
  rw [matching, Polynomial.coeff_X_mul_zero]

private theorem matching_divX (u : Crossed) (r : ℝ) : (matching u r).divX = lineFactor u r := by
  have h := Polynomial.divX_mul_X_add (matching u r)
  rw [matching_zero, map_zero, add_zero] at h
  apply mul_right_cancel₀ Polynomial.X_ne_zero
  exact h.trans (mul_comm _ _)

private theorem matching_simple (u : Crossed) (r : ℝ)
    (h : coefficient 1 u + 2*r*coefficient 2 u ≠ 0) : (matching u r).coeff 1 ≠ 0 := by
  rw [matching, show (1 : ℕ) = 0 + 1 from rfl, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
  have he : (lineFactor u r).eval 0 = -(4 * (coefficient 1 u + 2*r*coefficient 2 u)) := by
    simp [lineFactor]
    ring
  rw [he]
  exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) h)

private def moved (u : Crossed) (r t : ℝ) : Mat := (clearedHessian (curve u r)).map (evalRingHom t)

private theorem moved_symm (u : Crossed) (r t : ℝ) : (moved u r t).IsSymm := by
  rw [moved, HessianMatchingFamily.eval_cleared]
  exact SpectralCubic.hessian_transpose _

private theorem continuous_moved (u : Crossed) (r : ℝ) : Continuous (moved u r) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact Polynomial.continuous _

private theorem moved_det_ne (u : Crossed) (r t : ℝ) (hr : q u r = 0) (ht : t ≠ 0)
    (hq : -coefficient 1 u - 2*r*coefficient 2 u + t*coefficient 2 u ≠ 0)
    (hk : k₀ u - (r-t)*crossSum u ≠ 0) : (moved u r t).det ≠ 0 := by
  have hM : evalRingHom t (matching u r) ≠ 0 := by
    change (matching u r).eval t ≠ 0
    simp only [matching, lineFactor, eval_mul, eval_add, eval_C, eval_X, eval_ofNat]
    exact mul_ne_zero ht (mul_ne_zero (by norm_num) hq)
  have hK : evalRingHom t (quadratic (curve u r)) ≠ 0 := by
    rw [eval_quadratic]
    exact mul_ne_zero (by norm_num) hk
  change ((evalRingHom t).mapMatrix (clearedHessian (curve u r))).det ≠ 0
  rw [← RingHom.map_det, determinant_eq u r hr]
  simp only [map_mul, map_pow, map_neg, map_ofNat]
  exact mul_ne_zero (pow_ne_zero _ hM) (mul_ne_zero (by norm_num) (pow_ne_zero _ hK))

private theorem no_lift_family {B : Type*} [TopologicalSpace B] [PreconnectedSpace B]
    (u : B → Crossed) (r : B → ℝ) (hu : Continuous u) (hr : Continuous r)
    (h₀ : ∀ b, q (u b) (r b) = 0)
    (hs : ∀ b, coefficient 1 (u b) + 2*r b*coefficient 2 (u b) ≠ 0)
    (hk : ∀ b, k₀ (u b) - r b*crossSum (u b) ≠ 0)
    (ref : B)
    (hSign : (SpectralMatching.hessian (heightScore (gap (Fin.cases (r ref) (u ref))))).charpoly.coeff 2 < 0)
    (hNearby : ∀ t : ℝ, |t| < 1 →
      (-coefficient 1 (u ref) - 2*r ref*coefficient 2 (u ref) + t*coefficient 2 (u ref) ≠ 0) ∧
      (k₀ (u ref) - (r ref-t)*crossSum (u ref) ≠ 0))
    (m : ℕ) (hLeft : sigNeg (moved (u ref) (r ref) (-1/2)).toQuadraticForm' = m)
    (hRight : sigNeg (moved (u ref) (r ref) (1/2)).toQuadraticForm' = m+2) (b : B) :
    ¬ ∃ z : Fin 14 → ℂ, (fun i => (z i).re) = heightScore (gap (Fin.cases (r b) (u b))) ∧
      SpectralMatching.hessian z *ᵥ z = 0 := by
  have hc : Continuous (fun p : B × ℝ => evalRingHom p.2 ∘ curve (u p.1) (r p.1)) := by
    simp_rw [eval_curve]
    have hinputs : Continuous (fun p : B × ℝ => (Fin.cases (r p.1 - p.2) (u p.1) : Fin 6 → ℝ)) := by
      apply continuous_pi
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · exact (hr.comp continuous_fst).sub continuous_snd
      · exact (continuous_apply i).comp (hu.comp continuous_fst)
    apply continuous_pi
    intro j
    exact continuous_const.add (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hinputs).mul continuous_const)
  have hq : Continuous (fun p : B × ℝ => (matching (u p.1) (r p.1)).divX.eval p.2) := by
    simp_rw [matching_divX, lineFactor]
    simp only [eval_mul, eval_add, eval_C, eval_X, eval_ofNat]
    have hr' : Continuous (fun p : B × ℝ => r p.1) := hr.comp continuous_fst
    have hcoeff (j : ℕ) : Continuous (fun p : B × ℝ => coefficient j (u p.1)) :=
      (MixedPrincipalData.continuous_coeff j).comp (hu.comp continuous_fst)
    fun_prop
  have hK (a : B) : quadratic (evalRingHom 0 ∘ curve (u a) (r a)) ≠ 0 := by
    rw [eval_curve, sub_zero, MixedPrincipalData.quadratic_gap]
    exact mul_ne_zero (by norm_num) (hk a)
  have hRef : (SpectralMatching.hessian (heightScore (evalRingHom 0 ∘ curve (u ref) (r ref)))).charpoly.coeff 2 < 0 := by
    rwa [eval_curve, sub_zero]
  let mref := moved (u ref) (r ref)
  have hsym (t : ℝ) : (mref t).IsSymm := moved_symm _ _ _
  have hdet (t : ℝ) (ht : t ≠ 0) (hlt : |t| < 1) : (mref t).det ≠ 0 :=
    moved_det_ne _ _ t (h₀ ref) ht (hNearby t hlt).1 (hNearby t hlt).2
  have left : ∃ᶠ t in 𝓝[>] (0 : ℝ), sigNeg (mref (-t)).toQuadraticForm' = m := by
    apply HessianMatchingFamily.frequently_of_seed (fun t => mref (-t))
      ((continuous_moved _ _).comp continuous_neg) (fun t => hsym (-t)) (δ := 1) (s := 1/2)
      (by norm_num) (by norm_num)
    · intro t ht
      exact hdet (-t) (neg_ne_zero.mpr ht.1.ne') (by rw [abs_neg, abs_of_pos ht.1]; exact ht.2)
    · have he : -(1/2 : ℝ) = -1/2 := by ring
      simpa only [he] using hLeft
  have right : ∃ᶠ t in 𝓝[>] (0 : ℝ), sigNeg (mref t).toQuadraticForm' = m+2 := by
    apply HessianMatchingFamily.frequently_of_seed mref (continuous_moved _ _) hsym
      (δ := 1) (s := 1/2) (by norm_num) (by norm_num)
    · intro t ht
      exact hdet t ht.1.ne' (by rw [abs_of_pos ht.1]; exact ht.2)
    · exact hRight
  have h := HessianMatchingFamily.no_matching_lift (fun a => curve (u a) (r a))
    (fun a => matching (u a) (r a)) hc hq (fun a => determinant_eq _ _ (h₀ a))
    (fun a => matching_zero _ _) (fun a => matching_simple _ _ (hs a)) hK ref hRef m left right b
  rwa [eval_curve, sub_zero] at h

private def lowRef : Low := MixedSingletonRoot.ref

private def highRef : High := ⟨MixedPrincipalSeed.high, by
  refine ⟨?_, MixedPrincipalSeed.coefficients_high.2.2.trans_lt (by norm_num)⟩
  intro i
  fin_cases i <;> norm_num [MixedPrincipalSeed.high]⟩

private theorem low_ref_root : lowRoot lowRef = 0 := by
  apply low_eq lowRef (by exact ⟨le_rfl, zero_lt_one⟩)
  change q MixedPrincipalSeed.low 0 = 0
  simp [q, MixedPrincipalSeed.coefficients_low.1]

private theorem high_ref_root : highRoot highRef = 176/7 := by
  apply high_eq highRef (by norm_num)
  change q MixedPrincipalSeed.high (176/7) = 0
  obtain ⟨h₀,h₁,h₂⟩ := MixedPrincipalSeed.coefficients_high
  norm_num [q,h₀,h₁,h₂]

private theorem low_ref_gap : gap (Fin.cases (lowRoot lowRef) lowRef.val) = HessianReferenceData.gap 9 := by
  have ha : (axes : Fin 6 → Fin 13) = HessianReferenceData.axes 9 := by decide +kernel
  have hd : HessianReferenceData.denominator 9 = 3 := by decide +kernel
  have hn : HessianReferenceData.numerators 9 = ![0,6,6,6,6,5] := by decide +kernel
  have h : Fin.cases (lowRoot lowRef) lowRef.val =
      (fun j : Fin 6 => (HessianReferenceData.numerators 9 j : ℝ) / (HessianReferenceData.denominator 9 : ℝ)) := by
    rw [low_ref_root, hd, hn]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · norm_num
    · simp only [Fin.cases_succ, Matrix.cons_val_succ]
      fin_cases j <;> norm_num [lowRef, MixedSingletonRoot.ref, MixedSingletonPolynomial.reference]
  funext i
  rw [h, gap, HessianReferenceData.gap_apply, ha]

private theorem high_ref_gap : gap (Fin.cases (highRoot highRef) highRef.val) = HessianReferenceData.gap 10 := by
  have ha : (axes : Fin 6 → Fin 13) = HessianReferenceData.axes 10 := by decide +kernel
  have hd : HessianReferenceData.denominator 10 = 2961 := by decide +kernel
  have hn : HessianReferenceData.numerators 10 = ![74448,2961,2961,8883,8883,2961] := by decide +kernel
  have h : Fin.cases (highRoot highRef) highRef.val =
      (fun j : Fin 6 => (HessianReferenceData.numerators 10 j : ℝ) / (HessianReferenceData.denominator 10 : ℝ)) := by
    rw [high_ref_root, hd, hn]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · norm_num
    · simp only [Fin.cases_succ, Matrix.cons_val_succ]
      fin_cases j <;> norm_num [highRef, MixedPrincipalSeed.high]
  funext i
  rw [h, gap, HessianReferenceData.gap_apply, ha]

private theorem seed_index (j : Fin 4) (r : ℝ) :
    sigNeg (moved (MixedPrincipalSeed.crossed j) r (r - MixedPrincipalSeed.principal j)).toQuadraticForm' =
      (![7,9,5,7] j : ℕ) := by
  rw [moved, HessianMatchingFamily.eval_cleared, eval_curve, sub_sub_cancel]
  exact MixedPrincipalSeed.index j

private theorem low_left : sigNeg (moved lowRef.val (lowRoot lowRef) (-1/2)).toQuadraticForm' = 7 := by
  rw [low_ref_root]
  have h : (0 : ℝ) - MixedPrincipalSeed.principal 0 = -1/2 := by norm_num [MixedPrincipalSeed.principal]
  rw [← h]
  exact seed_index 0 0

private theorem low_right : sigNeg (moved lowRef.val (lowRoot lowRef) (1/2)).toQuadraticForm' = 9 := by
  rw [low_ref_root]
  have h : (0 : ℝ) - MixedPrincipalSeed.principal 1 = 1/2 := by norm_num [MixedPrincipalSeed.principal]
  rw [← h]
  exact seed_index 1 0

private theorem high_left : sigNeg (moved highRef.val (highRoot highRef) (-1/2)).toQuadraticForm' = 5 := by
  rw [high_ref_root]
  have h : (176/7 : ℝ) - MixedPrincipalSeed.principal 2 = -1/2 := by
    change (176/7 : ℝ) - 359/14 = -1/2
    norm_num
  rw [← h]
  exact seed_index 2 (176/7)

private theorem high_right : sigNeg (moved highRef.val (highRoot highRef) (1/2)).toQuadraticForm' = 7 := by
  rw [high_ref_root]
  have h : (176/7 : ℝ) - MixedPrincipalSeed.principal 3 = 1/2 := by
    change (176/7 : ℝ) - 345/14 = 1/2
    norm_num
  rw [← h]
  exact seed_index 3 (176/7)

private theorem low_exclude (u : Low) :
    ¬ ∃ z : Fin 14 → ℂ, (fun i => (z i).re) = heightScore (gap (Fin.cases (lowRoot u) u.val)) ∧
      SpectralMatching.hessian z *ᵥ z = 0 := by
  apply no_lift_family Subtype.val lowRoot continuous_subtype_val continuous_lowRoot low_zero low_simple
    (fun v => (low_height_pos v).ne') lowRef _ _ 7 low_left low_right u
  · rw [low_ref_gap]
    exact (HessianReferenceData.rank_and_sign 9).2
  · intro t ht
    have ⟨hl,hr⟩ := abs_lt.mp ht
    have h₁ : coefficient 1 lowRef.val = 416000/9 := MixedPrincipalSeed.coefficients_low.2.1
    have h₂ : coefficient 2 lowRef.val = 14000/3 := MixedPrincipalSeed.coefficients_low.2.2
    rw [h₁, h₂, low_ref_root]
    constructor
    · apply ne_of_lt
      linarith only [hr]
    · have hD : crossSum lowRef.val = 4 := by
        change (2 : ℝ) + 2 = 4
        norm_num
      have hk : k₀ lowRef.val = 40 := by
        change (1+2+2 : ℝ)*(1+2+2+5/3)+(2+2)*(5/3) = 40
        norm_num
      rw [hD, hk]
      exact ne_of_gt (by linarith only [hl])

private theorem high_exclude (u : High) :
    ¬ ∃ z : Fin 14 → ℂ, (fun i => (z i).re) = heightScore (gap (Fin.cases (highRoot u) u.val)) ∧
      SpectralMatching.hessian z *ᵥ z = 0 := by
  apply no_lift_family Subtype.val highRoot continuous_subtype_val continuous_highRoot high_zero high_simple
    (fun v => (high_height_neg v).ne) highRef _ _ 5 high_left high_right u
  · rw [high_ref_gap]
    exact (HessianReferenceData.rank_and_sign 10).2
  · intro t ht
    have ⟨hl,hr⟩ := abs_lt.mp ht
    have h₁ : coefficient 1 highRef.val = 22564 := MixedPrincipalSeed.coefficients_high.2.1
    have h₂ : coefficient 2 highRef.val = -903 := MixedPrincipalSeed.coefficients_high.2.2
    rw [h₁, h₂, high_ref_root]
    constructor
    · apply ne_of_gt
      linarith only [hr]
    · have hD : crossSum highRef.val = 6 := by change (3 : ℝ) + 3 = 6; norm_num
      have hk : k₀ highRef.val = 30 := by change (1+1+1 : ℝ)*(1+3+3+1)+(3+3)*1 = 30; norm_num
      rw [hD, hk]
      exact ne_of_lt (by linarith only [hr])

/-- The principal and five four-cycles pass the canonical budget on their exact support. -/
theorem budgetOn : BudgetSymmetry.BudgetOn ({0,7,8,9,10,11} : Finset (Fin 13)) := by
  have hs : ({0,7,8,9,10,11} : Finset (Fin 13)) = Finset.univ.map axes := by decide +kernel
  rw [hs]
  apply HessianSectionBudget.budgetOn_of_root_exclusion axes (SectionPolynomial.polynomial terms) section_square
  intro y hy hq
  let v : Crossed := y ∘ Fin.succ
  have hv (i : Fin 5) : 0 < v i := hy i.succ
  have hsplit : Fin.cases (y 0) v = y := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  have hz : q v (y 0) = 0 := by
    change MvPolynomial.eval₂Hom (Int.castRingHom ℝ) y (SectionPolynomial.polynomial terms) = 0 at hq
    rw [SectionPolynomial.eval₂_polynomial, ← hsplit, MixedPrincipalData.value_eq] at hq
    exact hq
  have he : SectionBudget.evaluate y ∘ SpectralCoefficientBound.sectionGap axes = gap y :=
    MixedPrincipalData.eval_section_gap y
  change quadratic (SectionBudget.evaluate y ∘ SpectralCoefficientBound.sectionGap axes) ≠ 0 ∧
    ¬ ∃ z : Fin 14 → ℂ,
      (fun i => (z i).re) = heightScore (SectionBudget.evaluate y ∘ SpectralCoefficientBound.sectionGap axes) ∧
      SpectralMatching.hessian z *ᵥ z = 0
  rw [he]
  rcases lt_trichotomy (y 0) 1 with ha | ha | ha
  · let u : Low := ⟨v, low_mem_of_root v hv ⟨(hy 0).le, ha⟩ hz⟩
    have hr : lowRoot u = y 0 := low_eq u ⟨(hy 0).le, ha⟩ hz
    have hg : gap (Fin.cases (lowRoot u) u.val) = gap y := by rw [hr]; exact congrArg gap hsplit
    rw [← hg, MixedPrincipalData.quadratic_gap]
    exact ⟨mul_ne_zero (by norm_num) (low_height_pos u).ne', low_exclude u⟩
  · rw [ha] at hz
    exact ((MixedPrincipalData.q_at_one_pos v hv).ne' hz).elim
  · let u : High := ⟨v, hv, high_mem_of_root v hv ha hz⟩
    have hr : highRoot u = y 0 := high_eq u ha hz
    have hg : gap (Fin.cases (highRoot u) u.val) = gap y := by rw [hr]; exact congrArg gap hsplit
    rw [← hg, MixedPrincipalData.quadratic_gap]
    exact ⟨mul_ne_zero (by norm_num) (high_height_neg u).ne, high_exclude u⟩

end

end OMA.MDO4.MixedPrincipal
