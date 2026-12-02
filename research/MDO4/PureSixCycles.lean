import MDO4.HessianMatchingFamily
import MDO4.HessianReferenceData
import MDO4.HessianSectionBudget
import MDO4.PureSixCycleSeed
import MDO4.SixKroneckerBatch102
import MDO4.SixKroneckerSquare
import Mathlib.Analysis.Convex.PathConnected

/-! Six four-cycle axes cannot support a genuine rank-two gap. -/

namespace OMA.MDO4.PureSixCycles

open Filter Matrix Polynomial QuadraticForm Set SpectralCubic
open PureSixCycleData (axes terms radial gap)
open SpectralRootOrder (clearedHessian)
open SpectralTangent (heightScore)
open scoped Matrix Topology Polynomial BigOperators

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
attribute [local irreducible] PureSixCycleData.radial

private abbrev Direction := Fin 6 → ℝ
private abbrev Parameters := {u : Direction // ∀ i, 0 < u i}
private abbrev Mat := Matrix (Fin 14) (Fin 14) ℝ

private theorem parameters_convex : Convex ℝ ({u : Direction | ∀ i, 0 < u i} : Set Direction) := by
  have he : ({u : Direction | ∀ i, 0 < u i} : Set Direction) =
      (univ : Set (Fin 6)).pi (fun _ => Ioi (0 : ℝ)) := by
    ext u
    simp [Set.mem_pi]
  rw [he]
  exact convex_pi (fun _ _ => convex_Ioi _)

private noncomputable def ref : Parameters := ⟨fun _ => 1, fun _ => zero_lt_one⟩

private instance : PreconnectedSpace Parameters :=
  isPreconnected_iff_preconnectedSpace.mp (parameters_convex.isPathConnected ⟨ref.val, ref.property⟩).isConnected.isPreconnected

private theorem shape (u : Parameters) : SignedRadialRoot.Shape (radial u.val) 6 :=
  PureSixCycleData.root_shape u.val u.property

private noncomputable def root (u : Parameters) : ℝ := SignedRadialRoot.root (shape u)

private theorem root_pos (u : Parameters) : 0 < root u := SignedRadialRoot.root_pos (shape u)

private theorem root_zero (u : Parameters) : (radial u.val).eval (root u) = 0 :=
  SignedRadialRoot.eval_root (shape u)

private theorem root_ref : root ref = 1 :=
  SignedRadialRoot.root_eq (shape ref) (by decide) zero_lt_one PureSixCycleData.uniform_root

private theorem continuous_root : Continuous root := by
  change Continuous (fun u : Parameters => SignedRadialRoot.root (shape u))
  have hc (k : ℕ) : Continuous (fun u : Parameters => (radial u.val).coeff k) :=
    (PureSixCycleData.continuous_coeff k).comp continuous_subtype_val
  have hd (u : Parameters) : (radial u.val).natDegree < 10 :=
    (PureSixCycleData.degree_le u.val).trans_lt (by decide)
  exact SignedRadialRoot.continuous_root (fun u : Parameters => radial u.val) shape (by decide)
    (SignedRadialRoot.continuous_eval (fun u : Parameters => radial u.val) 10 hd hc)

/-- The exact matching square on the six-cycle face. -/
theorem section_square :
    SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes) =
      -(432 : MvPolynomial (Fin 6) ℤ) * (SectionPolynomial.polynomial terms)^2 :=
  SixKroneckerSquare.square_of_checked 102 SixKroneckerBatch102.checked

private noncomputable def line (u : Parameters) (i : Fin 6) : ℝ[X] :=
  C (u.val i) * (C (root u) + X)

private noncomputable def curve (u : Parameters) : Fin 14 → ℝ[X] := gap (line u)

private noncomputable def scaledRadial (u : Parameters) : ℝ[X] := C 4 * radial u.val

private noncomputable def matching (u : Parameters) : ℝ[X] :=
  SignedRadialRoot.shifted (scaledRadial u) (root u)

private theorem matching_eq (u : Parameters) : matching u = 4 * SectionPolynomial.value (line u) terms := by
  let t := C (root u) + X
  have he : (Polynomial.compRingHom t) ∘ (fun i => C (u.val i) * X) = line u := by
    funext i
    change (C (u.val i) * X).comp t = C (u.val i) * t
    rw [mul_comp, C_comp, X_comp]
  rw [matching, SignedRadialRoot.shifted, scaledRadial]
  change (C 4 * radial u.val).comp t = _
  rw [Polynomial.mul_comp, Polynomial.C_comp, radial]
  change C 4 * (Polynomial.compRingHom t) (SectionPolynomial.value (fun i => C (u.val i) * X) terms) = _
  have hfour : C (4 : ℝ) = (4 : ℝ[X]) := Polynomial.C_ofNat 4
  rw [PureSixCycleData.map_value (Polynomial.compRingHom t) _ terms, he, hfour]

private theorem determinant_eq (u : Parameters) :
    (clearedHessian (curve u)).det = (matching u)^2 * (-(3 : ℝ[X])^14 * (quadratic (curve u))^12) := by
  apply SpectralTangent.cleared_det_of_eliminant_square
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom ℝ[X]) (line u)) section_square
  rw [SpectralEliminant.map_eliminant, PureSixCycleData.eval_section_gap,
    map_mul, map_neg, map_ofNat, map_pow, SectionPolynomial.eval₂_polynomial] at h
  change SpectralEliminant.eliminant (curve u) = _ at h
  rw [h, matching_eq]
  ring

private theorem eval_curve (u : Parameters) (t : ℝ) :
    Polynomial.evalRingHom t ∘ curve u = gap (fun i => (root u + t) * u.val i) := by
  have h : Polynomial.evalRingHom t ∘ line u = fun i => (root u + t) * u.val i := by
    funext i
    change (C (u.val i) * (C (root u) + X)).eval t = (root u + t) * u.val i
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    exact mul_comm (u.val i) (root u + t)
  rw [curve, PureSixCycleData.map_gap, h]

private theorem continuous_eval_curve :
    Continuous (fun z : Parameters × ℝ => Polynomial.evalRingHom z.2 ∘ curve z.1) := by
  simp_rw [eval_curve]
  have h (i : Fin 6) : Continuous (fun z : Parameters × ℝ => (root z.1 + z.2) * z.1.val i) :=
    ((continuous_root.comp continuous_fst).add continuous_snd).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
  apply continuous_pi
  intro i
  exact continuous_const.add (continuous_finsetSum _ (fun j _ => (h j).mul continuous_const))

private theorem matching_zero (u : Parameters) : (matching u).coeff 0 = 0 := by
  rw [matching, SignedRadialRoot.shifted_coeff_zero]
  simp [scaledRadial, root_zero]

private theorem matching_simple (u : Parameters) : (matching u).coeff 1 ≠ 0 := by
  have hn : (radial u.val).derivative.eval (root u) < 0 :=
    SignedRadialRoot.derivative_root_neg (shape u) (by decide)
  rw [matching, SignedRadialRoot.shifted_coeff_one, scaledRadial, Polynomial.derivative_C_mul,
    Polynomial.eval_mul, Polynomial.eval_C]
  exact mul_ne_zero (by norm_num) hn.ne

private theorem continuous_matching_divX :
    Continuous (fun z : Parameters × ℝ => (matching z.1).divX.eval z.2) := by
  apply SignedRadialRoot.continuous_shifted_divX scaledRadial (d := 10) (r := root)
  · intro u
    unfold scaledRadial
    rw [Polynomial.natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (by norm_num : (4 : ℝ) ≠ 0))]
    exact (PureSixCycleData.degree_le u.val).trans_lt (by decide)
  · intro k
    simp_rw [scaledRadial, Polynomial.coeff_C_mul]
    have hc : Continuous (fun u : Parameters => (radial u.val).coeff k) :=
      (PureSixCycleData.continuous_coeff k).comp continuous_subtype_val
    exact continuous_const.mul hc
  · exact continuous_root
  · intro u
    simp [scaledRadial, root_zero]

private theorem quadratic_pos (u : Parameters) (t : ℝ) (ht : 0 ≤ root u + t) :
    0 < quadratic (Polynomial.evalRingHom t ∘ curve u) := by
  rw [eval_curve]
  exact PureSixCycleData.quadratic_pos _ (fun i => mul_nonneg ht (u.property i).le)

private theorem reference_gap :
    Polynomial.evalRingHom 0 ∘ curve ref = HessianReferenceData.gap 1 := by
  rw [eval_curve, root_ref, add_zero]
  funext i
  have ha : (axes : Fin 6 → Fin 13) = HessianReferenceData.axes 1 := by decide +kernel
  have hd : HessianReferenceData.denominator 1 = 1 := by decide +kernel
  have hn : HessianReferenceData.numerators 1 = fun _ => 1 := by decide +kernel
  rw [HessianReferenceData.gap_apply, gap, ha, hd, hn]
  simp [ref]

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
    sigNeg (movedMatrix ((PureSixCycleSeed.scale j : ℝ) - 1)).toQuadraticForm' = (![7,9] j : ℕ) := by
  rw [movedMatrix, HessianMatchingFamily.eval_cleared, eval_curve, root_ref]
  have h : (1 : ℝ) + ((PureSixCycleSeed.scale j : ℝ) - 1) = PureSixCycleSeed.scale j := by ring
  rw [h]
  simpa only [ref, mul_one] using PureSixCycleSeed.index j

private theorem moved_det_ne (t : ℝ) (ht : t ≠ 0) (hpos : 0 ≤ 1+t) : (movedMatrix t).det ≠ 0 := by
  have hp : (radial ref.val).eval (1+t) ≠ 0 := by
    intro h
    rcases hpos.eq_or_lt with h₀ | h₀
    · rw [← h₀, ← Polynomial.coeff_zero_eq_eval_zero, PureSixCycleData.coeff_zero] at h
      exact one_ne_zero h
    · have he := SignedRadialRoot.root_eq (shape ref) (by decide) (x := 1+t) h₀ h
      change root ref = 1+t at he
      rw [root_ref] at he
      exact ht (by linarith only [he])
  have hq : Polynomial.evalRingHom t (matching ref) ≠ 0 := by
    change (matching ref).eval t ≠ 0
    rw [matching, SignedRadialRoot.eval_shifted, root_ref, scaledRadial, Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero (by norm_num) hp
  have hk : Polynomial.evalRingHom t (quadratic (curve ref)) ≠ 0 := by
    have he : Polynomial.evalRingHom t (quadratic (curve ref)) =
        quadratic (Polynomial.evalRingHom t ∘ curve ref) := by
      rw [quadratic, SpectralEliminant.map_polar]
      congr 1
      funext i
      simp [ones]
    rw [he]
    exact (quadratic_pos ref t (by simpa only [root_ref] using hpos)).ne'
  change ((Polynomial.evalRingHom t).mapMatrix (clearedHessian (curve ref))).det ≠ 0
  rw [← RingHom.map_det, determinant_eq, map_mul, map_mul, map_pow, map_pow, map_neg, map_pow, map_ofNat]
  exact mul_ne_zero (pow_ne_zero _ hq) (mul_ne_zero (by norm_num) (pow_ne_zero _ hk))

private theorem left_seed :
    ∃ᶠ t in 𝓝[>] (0 : ℝ), sigNeg (movedMatrix (-t)).toQuadraticForm' = 7 := by
  have hs : sigNeg (movedMatrix (-1)).toQuadraticForm' = 7 := by
    simpa [PureSixCycleSeed.scale] using moved_index 0
  have hne (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : (movedMatrix (-t)).det ≠ 0 :=
    moved_det_ne (-t) (neg_ne_zero.mpr ht.1.ne') (by linarith only [ht.2])
  apply Filter.Eventually.frequently
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
  exact (SpectralInertia.sigNeg_eq_on_preconnected (fun t => movedMatrix (-t))
    (continuous_moved.comp continuous_neg) isPreconnected_Ioc (fun t _ => moved_symm (-t))
    hne ⟨ht.1, ht.2.le⟩ ⟨zero_lt_one, le_rfl⟩).trans hs

private theorem right_seed :
    ∃ᶠ t in 𝓝[>] (0 : ℝ), sigNeg (movedMatrix t).toQuadraticForm' = 9 := by
  apply HessianMatchingFamily.frequently_of_seed movedMatrix continuous_moved moved_symm
    (δ := 2) (s := (1 : ℝ)) (by norm_num) (by norm_num)
  · intro t ht
    exact moved_det_ne t ht.1.ne' (by linarith only [ht.1])
  · have he := moved_index 1
    norm_num [PureSixCycleSeed.scale] at he
    exact he

private theorem no_lift (u : Parameters) :
    ¬ ∃ z : Fin 14 → ℂ, (fun i => (z i).re) = heightScore (Polynomial.evalRingHom 0 ∘ curve u) ∧
      SpectralMatching.hessian z *ᵥ z = 0 := by
  apply HessianMatchingFamily.no_matching_lift curve matching continuous_eval_curve
    continuous_matching_divX determinant_eq matching_zero matching_simple
    (fun u => (quadratic_pos u 0 (by simpa only [add_zero] using (root_pos u).le)).ne')
    ref _ 7 left_seed right_seed u
  rw [reference_gap]
  exact (HessianReferenceData.rank_and_sign 1).2

/-- The six four-cycle axes, with all other ordinary coefficients zero. -/
def support : Finset (Fin 13) := {7,8,9,10,11,12}

private theorem support_eq : support = Finset.univ.map axes := by decide +kernel

/-- The support budget holds throughout this pure six-cycle class. -/
theorem budgetOn : BudgetSymmetry.BudgetOn support := by
  rw [support_eq]
  apply HessianSectionBudget.budgetOn_of_root_exclusion axes (SectionPolynomial.polynomial terms) section_square
  intro y hy hq
  let u : Parameters := ⟨y, hy⟩
  have hz : (radial y).eval 1 = 0 := by
    rw [PureSixCycleData.eval_radial]
    change MvPolynomial.eval₂Hom (Int.castRingHom ℝ) y (SectionPolynomial.polynomial terms) = 0 at hq
    rw [SectionPolynomial.eval₂_polynomial] at hq
    simpa only [one_mul] using hq
  have hr : root u = 1 := SignedRadialRoot.root_eq (shape u) (by decide) zero_lt_one hz
  have hg : Polynomial.evalRingHom 0 ∘ curve u = gap y := by
    rw [eval_curve, hr]
    simp only [add_zero, one_mul, u]
  have he : SectionBudget.evaluate y ∘ SpectralCoefficientBound.sectionGap axes = gap y :=
    PureSixCycleData.eval_section_gap y
  dsimp only
  rw [he]
  have hl := no_lift u
  rw [hg] at hl
  exact ⟨(PureSixCycleData.quadratic_pos y (fun i => (hy i).le)).ne', hl⟩

end OMA.MDO4.PureSixCycles
