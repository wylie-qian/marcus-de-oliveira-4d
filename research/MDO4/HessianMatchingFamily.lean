import MDO4.HessianReferenceSigns
import MDO4.HessianRootTube
import MDO4.SpectralTangent

/-! Apply the cubic-tangent exclusion throughout a connected family of matching roots. -/

namespace OMA.MDO4.HessianMatchingFamily

open Matrix Polynomial Filter QuadraticForm Set SpectralMatching SpectralCubic
open SpectralTangent (heightScore)
open SpectralRootOrder (clearedHessian)
open scoped Matrix Polynomial Topology

private abbrev Vec := Fin 14 → ℝ
private abbrev Mat := Matrix (Fin 14) (Fin 14) ℝ
private abbrev Curve := Fin 14 → ℝ[X]

private theorem continuous_hessian : Continuous (hessian : Vec → Mat) := by
  let linear : Vec →ₗ[ℝ] Mat :=
    ⟨⟨hessian, hessian_add⟩, hessian_smul⟩
  exact linear.continuous_of_finiteDimensional

private theorem continuous_polar : Continuous (fun p : Vec × Vec × Vec => polar p.1 p.2.1 p.2.2) := by
  have hh : Continuous (fun p : Vec × Vec × Vec => hessian p.2.1) :=
    continuous_hessian.comp (continuous_fst.comp continuous_snd)
  simp only [polar, dotProduct, Matrix.mulVec]
  fun_prop

private theorem continuous_quadratic : Continuous (quadratic : Vec → ℝ) :=
  continuous_polar.comp (continuous_id.prodMk (continuous_const.prodMk continuous_id))

private theorem continuous_cubic : Continuous (cubic : Vec → ℝ) :=
  continuous_polar.comp (continuous_id.prodMk (continuous_id.prodMk continuous_id))

private theorem eval_quadratic (t : ℝ) (g : Curve) :
    evalRingHom t (quadratic g) = quadratic (evalRingHom t ∘ g) := by
  simp only [quadratic, SpectralEliminant.map_polar]
  congr 1
  funext i
  simp [ones]

/-- Evaluating a cleared-height Hessian commutes with forming the real Hessian. -/
theorem eval_cleared (g : Curve) (t : ℝ) :
    (clearedHessian g).map (evalRingHom t) =
      let v := evalRingHom t ∘ g
      hessian (cubic v • ones - (3 * quadratic v) • v) := by
  rw [clearedHessian, SpectralEliminant.map_hessian]
  congr 1
  funext i
  have hc : evalRingHom t (cubic g) = cubic (evalRingHom t ∘ g) :=
    SpectralEliminant.map_polar (evalRingHom t) g g g
  simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one,
    map_sub, map_mul, map_ofNat, hc, eval_quadratic]

/-- A single index value on a nonsingular interval fixes that index arbitrarily near zero. -/
theorem frequently_of_seed (A : ℝ → Mat) (hA : Continuous A) (hs : ∀ t, (A t).IsSymm)
    {δ s : ℝ} (hδ : 0 < δ) (hsample : s ∈ Ioo 0 δ)
    (hne : ∀ t ∈ Ioo 0 δ, (A t).det ≠ 0) {n : ℕ} (hindex : sigNeg (A s).toQuadraticForm' = n) :
    ∃ᶠ t in 𝓝[>] (0 : ℝ), sigNeg (A t).toQuadraticForm' = n := by
  apply Filter.Eventually.frequently
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  exact (SpectralInertia.sigNeg_eq_on_preconnected A hA isPreconnected_Ioo
    (fun u _ => hs u) hne ht hsample).trans hindex

section Family

variable {B : Type*} [TopologicalSpace B] [PreconnectedSpace B]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
/-- A jump of two at one reference gives the tangent exclusion at every simple matching root
of the connected family. Either side can carry the higher index. -/
theorem no_matching_lift_with_indices (g : B → Curve) (q : B → ℝ[X])
    (hg : Continuous (fun z : B × ℝ => evalRingHom z.2 ∘ g z.1))
    (hq : Continuous (fun z : B × ℝ => (q z.1).divX.eval z.2))
    (hd : ∀ b, (clearedHessian (g b)).det = (q b)^2 * (-(3 : ℝ[X])^14 * (quadratic (g b))^12))
    (hz : ∀ b, (q b).coeff 0 = 0) (hsimple : ∀ b, (q b).coeff 1 ≠ 0)
    (hk : ∀ b, quadratic (evalRingHom 0 ∘ g b) ≠ 0)
    (ref : B)
    (href : (hessian (heightScore (evalRingHom 0 ∘ g ref))).charpoly.coeff 2 < 0)
    (m n : ℕ) (hjump : m+2 = n ∨ n+2 = m)
    (hm : ∃ᶠ t in 𝓝[>] (0 : ℝ),
      sigNeg ((clearedHessian (g ref)).map (evalRingHom (-t))).toQuadraticForm' = m)
    (hn : ∃ᶠ t in 𝓝[>] (0 : ℝ),
      sigNeg ((clearedHessian (g ref)).map (evalRingHom t)).toQuadraticForm' = n)
    (b : B) :
    ¬ ∃ z : Fin 14 → ℂ, (fun i => (z i).re) = heightScore (evalRingHom 0 ∘ g b) ∧
      hessian z *ᵥ z = 0 := by
  let v (z : B × ℝ) : Vec := evalRingHom z.2 ∘ g z.1
  let A (a : B) (t : ℝ) : Mat := (clearedHessian (g a)).map (evalRingHom t)
  have hv : Continuous v := hg
  have hC : Continuous (fun z => cubic (v z)) := continuous_cubic.comp hv
  have hK : Continuous (fun z => quadratic (v z)) := continuous_quadratic.comp hv
  have hA : Continuous (fun z : B × ℝ => A z.1 z.2) := by
    have he (z : B × ℝ) : A z.1 z.2 = hessian (cubic (v z) • ones -
        (3 * quadratic (v z)) • v z) := eval_cleared _ _
    simp_rw [he]
    exact continuous_hessian.comp ((hC.smul continuous_const).sub ((continuous_const.mul hK).smul hv))
  have hSym (a : B) (t : ℝ) : (A a t).IsSymm := by
    dsimp only [A]
    rw [eval_cleared]
    exact hessian_transpose _
  let F (z : B × ℝ) := ((q z.1).divX.eval z.2)^2 * (-(3 : ℝ)^14 * (quadratic (v z))^12)
  have hFc : Continuous F := (hq.pow _).mul (continuous_const.mul (hK.pow _))
  have hF₀ (a : B) : F (a, 0) ≠ 0 := by
    have he : (q a).divX.eval 0 = (q a).coeff 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX]
    dsimp only [F]
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ (hsimple a)) (mul_ne_zero (by norm_num) (pow_ne_zero _ (hk a)))
  have hFactor (a : B) (t : ℝ) : (A a t).det = t ^ 2 * F (a,t) := by
    have hmul : q a = X * (q a).divX := by
      simpa [hz a, mul_comm] using (Polynomial.divX_mul_X_add (q a)).symm
    have hev : evalRingHom t (q a) = t * (q a).divX.eval t := by
      conv_lhs => rw [hmul]
      simp
    change ((evalRingHom t).mapMatrix (clearedHessian (g a))).det = _
    rw [← RingHom.map_det, hd a]
    simp only [map_mul, map_pow, map_neg, map_ofNat, eval_quadratic, F, v]
    rw [hev]
    ring
  have htube := HessianRootTube.tube_of_det_factor A F 2 hFc hF₀ hFactor
  have hplus (a : B) : ∃ δ > 0, ∀ᶠ a' in 𝓝 a, ∀ t ∈ Ioo 0 δ, (A a' t).det ≠ 0 := by
    obtain ⟨δ, hδ, he⟩ := htube a
    refine ⟨δ, hδ, he.mono fun a' h t ht => ?_⟩
    exact h t (by rw [abs_of_pos ht.1]; exact ht.1) (by rw [abs_of_pos ht.1]; exact ht.2)
  have hminus (a : B) : ∃ δ > 0, ∀ᶠ a' in 𝓝 a, ∀ t ∈ Ioo 0 δ, (A a' (-t)).det ≠ 0 := by
    obtain ⟨δ, hδ, he⟩ := htube a
    refine ⟨δ, hδ, he.mono fun a' h t ht => ?_⟩
    exact h (-t) (by rw [abs_neg, abs_of_pos ht.1]; exact ht.1)
      (by rw [abs_neg, abs_of_pos ht.1]; exact ht.2)
  have hAneg : Continuous (fun z : B × ℝ => A z.1 (-z.2)) :=
    hA.comp (continuous_fst.prodMk continuous_snd.neg)
  obtain ⟨mm, hM⟩ := HessianRootTube.eventually_side_index (fun a t => A a (-t)) hAneg
    (fun a t => hSym a (-t)) hminus ref
  obtain ⟨nn, hN⟩ := HessianRootTube.eventually_side_index A hA hSym hplus ref
  obtain ⟨_, hmr, hMm⟩ := (hm.and_eventually (hM ref)).exists
  obtain ⟨_, hnr, hNn⟩ := (hn.and_eventually (hN ref)).exists
  change sigNeg (A ref _).toQuadraticForm' = m at hmr
  change sigNeg (A ref _).toQuadraticForm' = n at hnr
  rw [hMm.symm.trans hmr] at hM
  rw [hNn.symm.trans hnr] at hN
  have hbounded (a : B) :
      (∃ᶠ t in 𝓝 (0 : ℝ), sigNeg (A a t).toQuadraticForm' = m) ∧
      (∃ᶠ t in 𝓝 (0 : ℝ), sigNeg (A a t).toQuadraticForm' = n) := by
    refine ⟨?_, (hN a).frequently.filter_mono nhdsWithin_le_nhds⟩
    have hp : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝 0) := by
      have h := continuous_neg.continuousAt (x := (0 : ℝ)) |>.tendsto
      rw [neg_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact (frequently_map.mpr (hM a).frequently).filter_mono hp
  obtain ⟨ℓ, hlo, hhi⟩ : ∃ ℓ : ℕ,
      (∀ a : B, ∃ᶠ t in 𝓝 (0 : ℝ), sigNeg (A a t).toQuadraticForm' = ℓ) ∧
      (∀ a : B, ∃ᶠ t in 𝓝 (0 : ℝ), sigNeg (A a t).toQuadraticForm' = ℓ+2) := by
    rcases hjump with h | h
    · exact ⟨m, fun a => (hbounded a).1, fun a => by rw [h]; exact (hbounded a).2⟩
    · exact ⟨n, fun a => (hbounded a).2, fun a => by rw [h]; exact (hbounded a).1⟩
  have hr (a : B) : (hessian (heightScore (evalRingHom 0 ∘ g a))).rank = 12 :=
    SpectralRootOrder.rank_hessian_at_simple_matching_root (g a) (q a)
      (hd a) (hz a) (hsimple a) (hk a) ℓ (hlo a) (hhi a)
  have hsection : Continuous (fun a : B => (a, (0 : ℝ))) := continuous_id.prodMk continuous_const
  let R (a : B) : Mat := hessian (heightScore (v (a, 0)))
  have hR : Continuous R := by
    dsimp only [R, heightScore]
    have hd₀ : ∀ a : B, 3 * quadratic (v (a, 0)) ≠ 0 := fun a => mul_ne_zero (by norm_num) (hk a)
    exact continuous_hessian.comp (((hC.comp hsection).div
      (continuous_const.mul (hK.comp hsection)) hd₀).smul continuous_const |>.sub (hv.comp hsection))
  obtain ⟨e, he⟩ := HessianReferenceSigns.exists_negative_minor_on_preconnected R hR
    (S := univ) isPreconnected_univ (fun a _ => hessian_transpose _) (fun a _ => hr a)
    (by rw [closure_univ]; trivial : ref ∈ closure univ) (mem_univ b) href
  exact SpectralTangent.no_matching_lift_of_simple_matching_root (g b) (q b) e
    (hd b) (hz b) (hsimple b) (hk b) ℓ (hlo b) (hhi b) he

/-- An oriented increase by two is a special case of the two-sided index criterion. -/
theorem no_matching_lift (g : B → Curve) (q : B → ℝ[X])
    (hg : Continuous (fun z : B × ℝ => evalRingHom z.2 ∘ g z.1))
    (hq : Continuous (fun z : B × ℝ => (q z.1).divX.eval z.2))
    (hd : ∀ b, (clearedHessian (g b)).det = (q b)^2 * (-(3 : ℝ[X])^14 * (quadratic (g b))^12))
    (hz : ∀ b, (q b).coeff 0 = 0) (hsimple : ∀ b, (q b).coeff 1 ≠ 0)
    (hk : ∀ b, quadratic (evalRingHom 0 ∘ g b) ≠ 0)
    (ref : B)
    (href : (hessian (heightScore (evalRingHom 0 ∘ g ref))).charpoly.coeff 2 < 0)
    (m : ℕ)
    (hm : ∃ᶠ t in 𝓝[>] (0 : ℝ),
      sigNeg ((clearedHessian (g ref)).map (evalRingHom (-t))).toQuadraticForm' = m)
    (hn : ∃ᶠ t in 𝓝[>] (0 : ℝ),
      sigNeg ((clearedHessian (g ref)).map (evalRingHom t)).toQuadraticForm' = m+2)
    (b : B) :
    ¬ ∃ z : Fin 14 → ℂ, (fun i => (z i).re) = heightScore (evalRingHom 0 ∘ g b) ∧
      hessian z *ᵥ z = 0 :=
  no_matching_lift_with_indices g q hg hq hd hz hsimple hk ref href m (m+2) (Or.inl rfl) hm hn b

end Family

end OMA.MDO4.HessianMatchingFamily
