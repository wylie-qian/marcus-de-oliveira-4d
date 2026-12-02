import MDO4.HessianMatchingFamily
import MDO4.HessianReferenceData
import MDO4.MixedSingletonRoot
import MDO4.MixedSingletonSeed
import MDO4.MixedSingletonValues
import MDO4.SectionBudget
import MDO4.SixKroneckerSquare

/-! The mixed singleton and five four-cycle support passes the canonical unitary budget. -/

namespace OMA.MDO4.MixedSingleton

open Matrix Filter QuadraticForm SpectralCubic
open MixedSingletonPolynomial (axes terms gap coeffAt reference)
open MixedSingletonRoot (Parameters ref root root_zero root_nonneg root_ref continuous_root)
open SpectralTangent (heightScore)
open SpectralRootOrder (clearedHessian)
open scoped Matrix Polynomial Topology BigOperators

set_option maxRecDepth 14000
set_option maxHeartbeats 6000000

private abbrev Crossed := Fin 5 → ℝ
private abbrev Vec := Fin 14 → ℝ
private abbrev Mat := Matrix (Fin 14) (Fin 14) ℝ

/-- The signed square identity for the actual sparse integer factor. -/
theorem section_square :
    SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes) =
      -(432 : MvPolynomial (Fin 6) ℤ) * (SectionPolynomial.polynomial terms)^2 :=
  SixKroneckerSquare.square_of_checked 101 MixedSingletonValues.checked

private noncomputable def line (u : Parameters) : Fin 6 → ℝ[X] :=
  Fin.cases (Polynomial.C (root u) - Polynomial.X) (Polynomial.C ∘ (u : Crossed))

private noncomputable def curve (u : Parameters) : Fin 14 → ℝ[X] := gap (line u)

private noncomputable def lineFactor (u : Parameters) : ℝ[X] :=
  4 * (Polynomial.C (-coeffAt 1 u - 2*root u*coeffAt 2 u - 3*(root u)^2*coeffAt 3 u) +
    Polynomial.X * Polynomial.C (coeffAt 2 u + 3*root u*coeffAt 3 u) -
    Polynomial.X^2 * Polynomial.C (coeffAt 3 u))

private noncomputable def matching (u : Parameters) : ℝ[X] := Polynomial.X * lineFactor u

private theorem matching_eq (u : Parameters) : matching u = 4 * SectionPolynomial.value (line u) terms := by
  have h (n : ℕ) : coeffAt n (Polynomial.C ∘ (u : Crossed)) = Polynomial.C (coeffAt n (u : Crossed)) :=
    (MixedSingletonPolynomial.map_coeffAt Polynomial.C n (u : Crossed)).symm
  have hz := congrArg (Polynomial.C : ℝ →+* ℝ[X]) (root_zero u)
  rw [MixedSingletonRoot.atCost, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_pow,
    map_pow, map_zero] at hz
  unfold line
  rw [MixedSingletonPolynomial.value_expansion]
  simp only [h]
  simp only [matching, lineFactor, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
  linear_combination -4 * hz

private theorem determinant_eq (u : Parameters) :
    (clearedHessian (curve u)).det = (matching u)^2 * (-(3 : ℝ[X])^14 * (quadratic (curve u))^12) := by
  apply SpectralTangent.cleared_det_of_eliminant_square
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom ℝ[X]) (line u)) section_square
  rw [SpectralEliminant.map_eliminant, MixedSingletonPolynomial.eval_section_gap,
    map_mul, map_neg, map_ofNat, map_pow, SectionPolynomial.eval₂_polynomial] at h
  change SpectralEliminant.eliminant (curve u) = _ at h
  rw [h, matching_eq]
  ring

private theorem eval_curve (u : Parameters) (t : ℝ) :
    Polynomial.evalRingHom t ∘ curve u = gap (Fin.cases (root u - t) (u : Crossed)) := by
  rw [curve, MixedSingletonPolynomial.map_gap]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [line, Function.comp_apply]
  · simp [line, Function.comp_apply]

private theorem continuous_eval_curve :
    Continuous (fun z : Parameters × ℝ => Polynomial.evalRingHom z.2 ∘ curve z.1) := by
  simp_rw [eval_curve]
  have hc : Continuous (fun z : Parameters × ℝ =>
      (Fin.cases (root z.1 - z.2) (z.1 : Crossed) : Fin 6 → ℝ)) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cases_zero]
      exact (continuous_root.comp continuous_fst).sub continuous_snd
    · simp only [Fin.cases_succ]
      exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
  apply continuous_pi
  intro i
  exact continuous_const.add (continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp hc).mul continuous_const)

private theorem matching_zero (u : Parameters) : (matching u).coeff 0 = 0 := by
  rw [matching, Polynomial.coeff_X_mul_zero]

private theorem matching_divX (u : Parameters) : (matching u).divX = lineFactor u := by
  have h := Polynomial.divX_mul_X_add (matching u)
  rw [matching_zero, map_zero, add_zero] at h
  apply mul_right_cancel₀ Polynomial.X_ne_zero
  exact h.trans (mul_comm _ _)

private theorem matching_simple (u : Parameters) : (matching u).coeff 1 ≠ 0 := by
  have h₁ := MixedSingletonPolynomial.positive_coeff_at (0 : Fin 3) (u : Crossed) (fun i => (u.property.1 i).le)
  have h₂ := MixedSingletonPolynomial.positive_coeff_at (1 : Fin 3) (u : Crossed) (fun i => (u.property.1 i).le)
  have h₃ := MixedSingletonPolynomial.positive_coeff_at (2 : Fin 3) (u : Crossed) (fun i => (u.property.1 i).le)
  rw [matching, show (1 : ℕ) = 0 + 1 from rfl, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
  have he : (lineFactor u).eval 0 = 4 * (-coeffAt 1 u - 2*root u*coeffAt 2 u - 3*(root u)^2*coeffAt 3 u) := by
    simp [lineFactor]
  rw [he]
  have ha := root_nonneg u
  apply ne_of_lt
  change 0 < coeffAt 1 (u : Crossed) at h₁
  change 0 < coeffAt 2 (u : Crossed) at h₂
  change 0 < coeffAt 3 (u : Crossed) at h₃
  nlinarith only [h₁, show 0 ≤ 2*root u*coeffAt 2 u by positivity,
    show 0 ≤ 3*(root u)^2*coeffAt 3 u by positivity]

private theorem continuous_matching_divX :
    Continuous (fun z : Parameters × ℝ => (matching z.1).divX.eval z.2) := by
  simp_rw [matching_divX, lineFactor]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_X]
  have hr : Continuous (fun z : Parameters × ℝ => root z.1) := continuous_root.comp continuous_fst
  have hc (i : ℕ) : Continuous (fun z : Parameters × ℝ => coeffAt i (z.1 : Crossed)) :=
    (MixedSingletonPolynomial.continuous_coeffAt i).comp (continuous_subtype_val.comp continuous_fst)
  fun_prop

private theorem quadratic_pos (u : Parameters) (t : ℝ) :
    0 < quadratic (Polynomial.evalRingHom t ∘ curve u) := by
  rw [eval_curve]
  have he : Fin.cases (root u - t) (u : Crossed) =
      ![root u - t, u.val 0, u.val 1, u.val 2, u.val 3, u.val 4] := by
    funext i
    fin_cases i <;> rfl
  rw [he, MixedSingletonPolynomial.quadratic_gap]
  have h₀ := u.property.1 (0 : Fin 5)
  have h₁ := u.property.1 (1 : Fin 5)
  have h₂ := u.property.1 (2 : Fin 5)
  have h₃ := u.property.1 (3 : Fin 5)
  have h₄ := u.property.1 (4 : Fin 5)
  positivity

private theorem reference_gap :
    Polynomial.evalRingHom 0 ∘ curve ref = HessianReferenceData.gap 6 := by
  rw [eval_curve, root_ref, sub_zero]
  funext i
  have ha : (axes : Fin 6 → Fin 13) = HessianReferenceData.axes 6 := by decide +kernel
  have hcost : Fin.cases (0 : ℝ) (ref : Crossed) =
      fun j => (HessianReferenceData.numerators 6 j : ℝ) / (HessianReferenceData.denominator 6 : ℝ) := by
    have hd : HessianReferenceData.denominator 6 = 3 := by decide +kernel
    have hn : HessianReferenceData.numerators 6 = ![0,6,6,6,6,5] := by decide +kernel
    rw [hd, hn]
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · norm_num
    · simp only [Fin.cases_succ, Matrix.cons_val_succ]
      fin_cases k <;> norm_num [ref, reference]
  rw [hcost, HessianReferenceData.gap_apply, gap, ha]

private noncomputable def movedMatrix (t : ℝ) : Mat :=
  (clearedHessian (curve ref)).map (Polynomial.evalRingHom t)

private theorem continuous_moved : Continuous movedMatrix := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact Polynomial.continuous _

private theorem moved_symm (t : ℝ) : (movedMatrix t).IsSymm := by
  rw [movedMatrix, HessianMatchingFamily.eval_cleared]
  exact SpectralCubic.hessian_transpose _

private theorem moved_index (j : Fin 2) :
    sigNeg (movedMatrix (-MixedSingletonSeed.cost j)).toQuadraticForm' = (![7,9] j : ℕ) := by
  rw [movedMatrix, HessianMatchingFamily.eval_cleared, eval_curve, root_ref, zero_sub, neg_neg]
  exact MixedSingletonSeed.index j

private theorem moved_det_ne (t : ℝ) (ht : t ≠ 0) (hb : |t| < 1) : (movedMatrix t).det ≠ 0 := by
  have hq : Polynomial.evalRingHom t (matching ref) ≠ 0 := by
    rw [matching, map_mul]
    apply mul_ne_zero (by simpa using ht)
    change (lineFactor ref).eval t ≠ 0
    have ho : coeffAt 0 (ref : Crossed) = 0 ∧ coeffAt 1 (ref : Crossed) = 328640/9 ∧
        coeffAt 2 (ref : Crossed) = 11881 ∧ coeffAt 3 (ref : Crossed) = 945 :=
      MixedSingletonPolynomial.reference_coeffs
    have he : (lineFactor ref).eval t = 4 * (-(328640/9 : ℝ) + t*11881 - t^2*945) := by
      simp [lineFactor, root_ref, ho.2.1, ho.2.2.1, ho.2.2.2]
      ring
    rw [he]
    apply ne_of_lt
    nlinarith only [(abs_lt.mp hb).2, sq_nonneg t]
  have hk : Polynomial.evalRingHom t (quadratic (curve ref)) ≠ 0 := by
    have he : Polynomial.evalRingHom t (quadratic (curve ref)) =
        quadratic (Polynomial.evalRingHom t ∘ curve ref) := by
      rw [quadratic, SpectralEliminant.map_polar]
      congr 1
      funext i
      simp [ones]
    rw [he]
    exact (quadratic_pos ref t).ne'
  change ((Polynomial.evalRingHom t).mapMatrix (clearedHessian (curve ref))).det ≠ 0
  rw [← RingHom.map_det, determinant_eq, map_mul, map_mul, map_pow, map_pow, map_neg, map_pow, map_ofNat]
  exact mul_ne_zero (pow_ne_zero _ hq) (mul_ne_zero (by norm_num) (pow_ne_zero _ hk))

private theorem left_seed :
    ∃ᶠ t in 𝓝[>] (0 : ℝ), sigNeg (movedMatrix (-t)).toQuadraticForm' = 7 := by
  apply HessianMatchingFamily.frequently_of_seed (fun t => movedMatrix (-t))
    (continuous_moved.comp continuous_neg) (fun t => moved_symm (-t))
    (δ := 1) (s := (1/2 : ℝ)) (by norm_num) (by norm_num)
  · intro t ht
    exact moved_det_ne (-t) (neg_ne_zero.mpr ht.1.ne') (by rw [abs_neg, abs_of_pos ht.1]; exact ht.2)
  · simpa [MixedSingletonSeed.cost] using moved_index 0

private theorem right_seed :
    ∃ᶠ t in 𝓝[>] (0 : ℝ), sigNeg (movedMatrix t).toQuadraticForm' = 9 := by
  apply HessianMatchingFamily.frequently_of_seed movedMatrix continuous_moved moved_symm
    (δ := 1) (s := (1/2 : ℝ)) (by norm_num) (by norm_num)
  · intro t ht
    exact moved_det_ne t ht.1.ne' (by rw [abs_of_pos ht.1]; exact ht.2)
  · have he : -(MixedSingletonSeed.cost 1 : ℝ) = 1/2 := by norm_num [MixedSingletonSeed.cost]
    simpa [he] using moved_index 1

private theorem no_lift (u : Parameters) :
    ¬ ∃ z : Fin 14 → ℂ,
      (fun i => (z i).re) = heightScore (Polynomial.evalRingHom 0 ∘ curve u) ∧
      SpectralMatching.hessian z *ᵥ z = 0 := by
  apply HessianMatchingFamily.no_matching_lift curve matching continuous_eval_curve
    continuous_matching_divX determinant_eq matching_zero matching_simple
    (fun x => (quadratic_pos x 0).ne') ref _ 7 left_seed right_seed u
  rw [reference_gap]
  exact (HessianReferenceData.rank_and_sign 6).2

/-- The ordinary support of the mixed singleton and five four-cycles. -/
def support : Finset (Fin 13) := {3,7,8,9,10,11}

private theorem support_eq : support = Finset.univ.map axes := by decide +kernel

private theorem cubic_scale (a : ℝ) (g : Vec) : cubic (a • g) = a^3 * cubic g := by
  simp only [cubic, polar, SpectralCubic.hessian_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- No genuine scaled rank-two gap exists on this support. -/
theorem budgetOn : BudgetSymmetry.BudgetOn support := by
  intro U A M μ x hr hμ hx hgap hs _
  let y : Fin 6 → ℝ := x ∘ axes
  have hy (i : Fin 6) : 0 < y i := by
    have hm : axes i ∈ SevenContactTarget.positiveSupport x := by
      rw [hs, support_eq]
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    change 0 < x (axes i)
    simpa [SevenContactTarget.positiveSupport] using hm
  have hsum (v : Fin 13 → ℝ) : (∑ i, x i * v i) = ∑ i : Fin 6, y i * v (axes i) := by
    have h : (∑ i, x i * v i) = ∑ i ∈ support, x i * v i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hn : ¬ 0 < x i := fun hp => hi (hs ▸ (by
        simpa [SevenContactTarget.positiveSupport] using hp : i ∈ SevenContactTarget.positiveSupport x))
      rw [le_antisymm (le_of_not_gt hn) (hx i), zero_mul]
    rw [h, support_eq, Finset.sum_map]
    rfl
  let g : Vec := gap y
  have hEvalGap : SectionBudget.evaluate y ∘ SpectralCoefficientBound.sectionGap axes = g :=
    MixedSingletonPolynomial.eval_section_gap y
  have hg (i : Fin 14) : M - (coordinates A i).re = μ * g i := by
    have h := hgap (SpectralMatching.basisIndex i)
    change M - (coordinates A i).re = _ at h
    rw [← hEvalGap, Function.comp_apply, SectionBudget.evaluate_sectionGap,
      ← hsum (fun j => BlockGapCoordinates.ordinary j (SpectralMatching.basisIndex i))]
    exact h
  have he := SpectralEliminant.map_eliminant (SectionBudget.evaluate y) (SpectralCoefficientBound.sectionGap axes)
  rw [hEvalGap, SectionBudget.eliminant_zero_of_scaled_gap A M μ g hr hμ hg, section_square,
    map_mul, map_neg, map_ofNat, map_pow] at he
  change -(432 : ℝ) * (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) y (SectionPolynomial.polynomial terms))^2 = 0 at he
  rw [SectionPolynomial.eval₂_polynomial] at he
  have hz : SectionPolynomial.value y terms = 0 := by
    by_contra h
    exact (mul_ne_zero (by norm_num) (pow_ne_zero _ h)) he
  let v : Crossed := y ∘ Fin.succ
  have hv : Fin.cases (y 0) v = y := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  have hcost : MixedSingletonRoot.atCost v (y 0) = 0 := by
    rw [← MixedSingletonRoot.atCost_eq, hv]
    exact hz
  let u : Parameters := ⟨v, MixedSingletonRoot.mem_of_root_zero v (fun i => hy i.succ) _ (hy 0).le hcost⟩
  have hroot : root u = y 0 := MixedSingletonRoot.root_eq u _ (hy 0).le hcost
  have hcurve : Polynomial.evalRingHom 0 ∘ curve u = g := by
    rw [eval_curve, hroot, sub_zero]
    exact congrArg gap hv
  have hk : quadratic g ≠ 0 := by
    rw [← hcurve]
    exact (quadratic_pos u 0).ne'
  have hscore : (fun i => (coordinates A i).re) = μ • ((M/μ) • ones - g) := by
    funext i
    change (coordinates A i).re = μ * ((M/μ) * 1 - g i)
    calc
      _ = M - μ * g i := by linarith only [hg i]
      _ = _ := by field_simp [hμ.ne']
  have hc := (SpectralCubic.real_constraints_of_rank_le_two A hr).1
  rw [hscore, cubic_scale] at hc
  have hc' := (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ hμ.ne')
  have hheight : M/μ = cubic g / (3*quadratic g) := by
    rw [cubic_negShift] at hc'
    apply (eq_div_iff (mul_ne_zero (by norm_num) hk)).mpr
    nlinarith only [hc']
  have hno := no_lift u
  rw [hcurve] at hno
  rw [hheight] at hscore
  exact (SpectralTangent.no_scaled_rank_two_of_no_matching_lift (heightScore g) hno μ hμ.ne' A hr hscore).elim

end OMA.MDO4.MixedSingleton
