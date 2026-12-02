import MDO4.SpectralInertia
import Mathlib.Topology.Order.LeftRightNhds

/-! A local two-sided inertia jump gives a rank bound along a connected root family. -/

namespace OMA.MDO4.HessianRootTube

open Filter Matrix QuadraticForm Set
open scoped Matrix Topology

variable {X ι : Type*} [TopologicalSpace X] [PreconnectedSpace X]
  [Fintype ι] [DecidableEq ι]

private abbrev Mat := Matrix ι ι ℝ

omit [PreconnectedSpace X] in
private theorem continuous_form (A : X → Mat (ι := ι)) (hA : Continuous A) :
    Continuous (fun z : X × (ι → ℝ) => (A z.1).toQuadraticForm' z.2) := by
  have evaluation (M : Mat (ι := ι)) (v : ι → ℝ) :
      M.toQuadraticForm' v = v ⬝ᵥ (M *ᵥ v) := by
    simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']
  simp only [evaluation, dotProduct, Matrix.mulVec]
  fun_prop

omit [PreconnectedSpace X] in
/-- A continuous nonzero factor at the root yields uniform punctured intervals. -/
theorem tube_of_det_factor (A : X → ℝ → Mat (ι := ι)) (factor : X × ℝ → ℝ) (k : ℕ)
    (hc : Continuous factor) (h0 : ∀ x, factor (x, 0) ≠ 0)
    (he : ∀ x t, (A x t).det = t ^ k * factor (x,t)) :
    ∀ x, ∃ δ > 0, ∀ᶠ x' in 𝓝 x, ∀ t, 0 < |t| → |t| < δ → (A x' t).det ≠ 0 := by
  intro x
  have hnear : {z | factor z ≠ (0 : ℝ)} ∈ 𝓝 (x, (0 : ℝ)) :=
    (isOpen_ne.preimage hc).mem_nhds (h0 x)
  rw [nhds_prod_eq] at hnear
  obtain ⟨U, hU, V, hV, hprod⟩ := Filter.mem_prod_iff.mp hnear
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hU] with x' hx'
  intro t hp ht
  have ht' : t ∈ V := hball (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ (abs_pos.mp hp)) (hprod ⟨hx', ht'⟩)

set_option maxHeartbeats 1500000 in
/-- The same negative index is seen on one side of a root above each point of a
connected base. The punctured intervals need only exist uniformly locally. -/
theorem eventually_side_index (A : X → ℝ → Mat (ι := ι))
    (hA : Continuous (fun z : X × ℝ => A z.1 z.2))
    (hs : ∀ x t, (A x t).IsSymm)
    (htube : ∀ x, ∃ δ > 0, ∀ᶠ x' in 𝓝 x, ∀ t ∈ Ioo 0 δ, (A x' t).det ≠ 0)
    (ref : X) :
    ∃ n : ℕ, ∀ x, ∀ᶠ t in 𝓝[>] (0 : ℝ), sigNeg (A x t).toQuadraticForm' = n := by
  have hpoint (x : X) : ∃ δ > 0, ∀ t ∈ Ioo 0 δ, (A x t).det ≠ 0 := by
    obtain ⟨δ, hδ, ht⟩ := htube x
    exact ⟨δ, hδ, mem_of_mem_nhds ht⟩
  choose δ δ_pos hδ using hpoint
  let index (x : X) (t : ℝ) := sigNeg (A x t).toQuadraticForm'
  let branch (x : X) := index x (δ x / 2)
  have hinterval (x : X) {d t u : ℝ} (hd : ∀ v ∈ Ioo 0 d, (A x v).det ≠ 0)
      (ht : t ∈ Ioo 0 d) (hu : u ∈ Ioo 0 d) : index x t = index x u :=
    SpectralInertia.sigNeg_eq_on_preconnected (A x) (hA.comp (continuous_const.prodMk continuous_id))
      isPreconnected_Ioo (fun v _ => hs x v) hd ht hu
  have hvalue (x : X) {d t : ℝ} (hd : ∀ v ∈ Ioo 0 d, (A x v).det ≠ 0)
      (ht : t ∈ Ioo 0 d) : index x t = branch x := by
    have hp : 0 < δ x / 2 := div_pos (δ_pos x) (by norm_num)
    have hlt : δ x / 2 < δ x := by linarith [δ_pos x]
    by_cases hb : δ x ≤ d
    · exact hinterval x hd ht ⟨hp, hlt.trans_le hb⟩
    · exact hinterval x (hδ x) ⟨ht.1, ht.2.trans_le (le_of_not_ge hb)⟩ ⟨hp, hlt⟩
  have hbranch : IsLocallyConstant branch := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    obtain ⟨d, hd, hn⟩ := htube x
    let t := d / 2
    have ht : t ∈ Ioo 0 d := ⟨by dsimp [t]; positivity, by dsimp [t]; linarith⟩
    let Q (x' : X) := (A x' t).toQuadraticForm'
    have hpair : Continuous (fun x' : X => (x', t)) := continuous_id.prodMk continuous_const
    have hslice : Continuous (fun x' : X => A x' t) := hA.comp hpair
    have hc : Continuous (fun z : X × (ι → ℝ) => Q z.1 z.2) :=
      continuous_form (fun x' : X => A x' t) hslice
    have hd₀ : ∀ s ∈ Ioo 0 d, (A x s).det ≠ 0 := mem_of_mem_nhds hn
    have hdetx : (A x t).det ≠ 0 := hd₀ t ht
    have hr : (Q x).radical = ⊥ := by
      rw [show Q x = (A x t).toQuadraticForm' from rfl,
        SpectralInertia.radical_eq_ker _ (hs x t), Matrix.ker_mulVecLin_eq_bot_iff]
      intro v hv
      exact Matrix.mulVec_injective_of_det_ne_zero hdetx (by simpa using hv)
    have hi := SpectralInertia.sigNeg_eventually_bounds Q hc x
    rw [hr, finrank_bot, add_zero] at hi
    filter_upwards [hn, hi] with x' hx' h
    exact (hvalue x' hx' ht).symm.trans ((le_antisymm h.2 h.1).trans (hvalue x hd₀ ht))
  refine ⟨branch ref, fun x => ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (δ_pos x)] with t ht
  exact (hvalue x (hδ x) ht).trans (hbranch.apply_eq_of_preconnectedSpace x ref)

/-- The jump in the negative index across one root gives an upper rank bound
along the whole connected family of roots. Only local nonsingular intervals
on each side are required. -/
theorem rank_add_index_jump_le (A : X → ℝ → Mat (ι := ι))
    (hA : Continuous (fun z : X × ℝ => A z.1 z.2))
    (hs : ∀ x t, (A x t).IsSymm)
    (htube : ∀ x, ∃ δ > 0, ∀ᶠ x' in 𝓝 x, ∀ t, 0 < |t| → |t| < δ → (A x' t).det ≠ 0)
    (ref x : X) {m n : ℕ}
    (hm : ∃ᶠ t in 𝓝[>] (0 : ℝ), sigNeg (A ref (-t)).toQuadraticForm' = m)
    (hn : ∃ᶠ t in 𝓝[>] (0 : ℝ), sigNeg (A ref t).toQuadraticForm' = n) :
    (A x 0).rank + (n - m) ≤ Fintype.card ι := by
  have hright (x : X) : ∃ δ > 0, ∀ᶠ x' in 𝓝 x, ∀ t ∈ Ioo 0 δ, (A x' t).det ≠ 0 := by
    obtain ⟨δ, hd, hnear⟩ := htube x
    refine ⟨δ, hd, hnear.mono fun x' h t ht => ?_⟩
    exact h t (by rw [abs_of_pos ht.1]; exact ht.1) (by rw [abs_of_pos ht.1]; exact ht.2)
  have hleft (x : X) : ∃ δ > 0, ∀ᶠ x' in 𝓝 x, ∀ t ∈ Ioo 0 δ, (A x' (-t)).det ≠ 0 := by
    obtain ⟨δ, hd, hnear⟩ := htube x
    refine ⟨δ, hd, hnear.mono fun x' h t ht => ?_⟩
    exact h (-t) (by rw [abs_neg, abs_of_pos ht.1]; exact ht.1)
      (by rw [abs_neg, abs_of_pos ht.1]; exact ht.2)
  have hnegcont : Continuous (fun z : X × ℝ => A z.1 (-z.2)) :=
    hA.comp (continuous_fst.prodMk continuous_snd.neg)
  obtain ⟨l, hl⟩ := eventually_side_index (fun b t => A b (-t)) hnegcont
    (fun b t => hs b (-t)) hleft ref
  obtain ⟨r, hr⟩ := eventually_side_index A hA hs hright ref
  obtain ⟨_, hl₁, hl₂⟩ := (hm.and_eventually (hl ref)).exists
  obtain ⟨_, hr₁, hr₂⟩ := (hn.and_eventually (hr ref)).exists
  rw [hl₂.symm.trans hl₁] at hl
  rw [hr₂.symm.trans hr₁] at hr
  apply SpectralInertia.rank_add_index_jump_le_card (fun z : X × ℝ => A z.1 z.2)
    hA (x, (0 : ℝ)) (hs x 0) m n
  · have hlim : Tendsto (fun t : ℝ => (x,-t)) (𝓝[>] 0) (𝓝 (x, (0 : ℝ))) := by
      have h : Continuous (fun t : ℝ => (x,-t)) := continuous_const.prodMk continuous_neg
      have he := h.continuousAt (x := (0 : ℝ)) |>.tendsto
      rw [show (x, -(0 : ℝ)) = (x, 0) by simp] at he
      exact he.mono_left nhdsWithin_le_nhds
    exact (frequently_map.mpr (hl x).frequently).filter_mono hlim
  · have hlim : Tendsto (fun t : ℝ => (x,t)) (𝓝[>] 0) (𝓝 (x, (0 : ℝ))) :=
      (continuous_const.prodMk continuous_id).continuousAt.mono_left nhdsWithin_le_nhds
    exact (frequently_map.mpr (hr x).frequently).filter_mono hlim

end OMA.MDO4.HessianRootTube
