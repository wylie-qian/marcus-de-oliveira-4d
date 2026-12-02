import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.LocallyConstant.Basic

/-! Negative indices on the two nonsingular sides of a matching root
give a lower bound on the nullity at their common limit. -/

namespace OMA.MDO4.SpectralInertia

open Filter Set QuadraticForm Matrix
open scoped Topology Matrix

variable {X M : Type*} [TopologicalSpace X] [NormedAddCommGroup M] [NormedSpace ℝ M]
  [FiniteDimensional ℝ M]

/-- A maximal positive subspace stays positive near the specified parameter. -/
theorem sigPos_eventually_ge (Q : X → QuadraticForm ℝ M)
    (hQ : Continuous (fun z : X × M => Q z.1 z.2)) (p : X) :
    ∀ᶠ x in 𝓝 p, sigPos (Q p) ≤ sigPos (Q x) := by
  obtain ⟨V, hdim, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (Q p)
  let evaluation (z : X × V) : ℝ := Q z.1 (z.2 : M)
  have hcont : Continuous evaluation :=
    hQ.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have h_open : IsOpen (evaluation ⁻¹' Ioi 0) := isOpen_Ioi.preimage hcont
  have h_subset : {p} ×ˢ Metric.sphere (0 : V) 1 ⊆ evaluation ⁻¹' Ioi 0 := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    have hx' : x = p := mem_singleton_iff.mp hx
    have hv_ne : v ≠ 0 := by
      rintro rfl
      simp at hv
    subst x
    exact hpos v hv_ne
  obtain ⟨U, W, hU, _, hpU, h_sphere, h_tube⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere (0 : V) 1) h_open h_subset
  filter_upwards [hU.mem_nhds (hpU (mem_singleton p))] with x hx
  rw [← hdim]
  apply le_sigPos_of_posDef (Q x)
  intro v hv
  let u := NormedSpace.normalize v
  have hu : u ∈ Metric.sphere (0 : V) 1 := by
    simpa [u, Metric.mem_sphere, dist_zero_right] using NormedSpace.norm_normalize hv
  have hpositive : 0 < (Q x).restrict V u :=
    h_tube (show (x, u) ∈ U ×ˢ W from ⟨hx, h_sphere hu⟩)
  rw [← NormedSpace.norm_smul_normalize v, QuadraticMap.map_smul, smul_eq_mul]
  have hz := norm_pos_iff.mpr hv
  exact mul_pos (mul_pos hz hz) hpositive

/-- Nearby negative indices are bounded by the negative index and nullity at the parameter. -/
theorem sigNeg_eventually_bounds (Q : X → QuadraticForm ℝ M)
    (hQ : Continuous (fun z : X × M => Q z.1 z.2)) (p : X) :
    ∀ᶠ x in 𝓝 p, sigNeg (Q p) ≤ sigNeg (Q x) ∧
      sigNeg (Q x) ≤ sigNeg (Q p) + Module.finrank ℝ (Q p).radical := by
  have hcont : Continuous (fun z : X × M => (-Q z.1) z.2) := hQ.neg
  have hneg := sigPos_eventually_ge (fun x => -Q x) hcont p
  simp only [sigPos_neg] at hneg
  filter_upwards [sigPos_eventually_ge Q hQ p, hneg] with x hpos hneg
  refine ⟨hneg, ?_⟩
  have hx := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q x)
  have hp := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q p)
  omega

/-- The jump between two negative indices seen arbitrarily close to a parameter is bounded by
the dimension of the radical of its form. -/
theorem index_jump_le_radical (Q : X → QuadraticForm ℝ M)
    (hQ : Continuous (fun z : X × M => Q z.1 z.2)) (p : X) (m n : ℕ)
    (hm : ∃ᶠ x in 𝓝 p, sigNeg (Q x) = m) (hn : ∃ᶠ x in 𝓝 p, sigNeg (Q x) = n) :
    m ≤ n + Module.finrank ℝ (Q p).radical ∧ n ≤ m + Module.finrank ℝ (Q p).radical := by
  have h := sigNeg_eventually_bounds Q hQ p
  obtain ⟨x, hx, hxL, hxU⟩ := (hm.and_eventually h).exists
  obtain ⟨y, hy, hyL, hyU⟩ := (hn.and_eventually h).exists
  omega

private theorem matrixForm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) : A.toQuadraticForm' v = v ⬝ᵥ (A *ᵥ v) := by
  simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']

private theorem continuous_matrixForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : X → Matrix ι ι ℝ) (hA : Continuous A) :
    Continuous (fun z : X × (ι → ℝ) => (A z.1).toQuadraticForm' z.2) := by
  simp only [matrixForm_apply, dotProduct, Matrix.mulVec]
  fun_prop

/-- For a symmetric matrix, the radical of its quadratic form is its kernel. -/
theorem radical_eq_ker {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) : A.toQuadraticForm'.radical = LinearMap.ker A.mulVecLin := by
  ext v
  rw [QuadraticMap.mem_radical_iff', LinearMap.mem_ker]
  simp only [matrixForm_apply, Matrix.mulVecLin_apply]
  have hsym (n : ι → ℝ) : v ⬝ᵥ (A *ᵥ n) = n ⬝ᵥ (A *ᵥ v) := by
    have htranspose : Aᵀ = A := hA
    simpa only [htranspose] using Matrix.dotProduct_transpose_mulVec A v n
  constructor
  · rintro ⟨hz, hadd⟩
    funext i
    have h := hadd (Pi.single i 1)
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hz, hsym,
      single_one_dotProduct] at h
    simpa only [Pi.zero_apply] using (show (A *ᵥ v) i = 0 by linarith)
  · intro hz
    refine ⟨by rw [hz, dotProduct_zero], fun n => ?_⟩
    rw [Matrix.mulVec_add, hz, zero_add, add_dotProduct, hsym, hz, dotProduct_zero, zero_add]

/-- A change of negative index across a continuous symmetric matrix family gives a rank bound. -/
theorem rank_add_index_jump_le_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : X → Matrix ι ι ℝ) (hA : Continuous A) (p : X) (hs : (A p).IsSymm) (m n : ℕ)
    (hm : ∃ᶠ x in 𝓝 p, sigNeg (A x).toQuadraticForm' = m)
    (hn : ∃ᶠ x in 𝓝 p, sigNeg (A x).toQuadraticForm' = n) :
    (A p).rank + (n - m) ≤ Fintype.card ι := by
  obtain ⟨_, hd⟩ := index_jump_le_radical (fun x => (A x).toQuadraticForm')
    (continuous_matrixForm A hA) p m n hm hn
  rw [radical_eq_ker _ hs] at hd
  have hr := LinearMap.finrank_range_add_finrank_ker (A p).mulVecLin
  change (A p).rank + _ = _ at hr
  rw [Module.finrank_fintype_fun_eq_card] at hr
  omega

/-- The negative index of an invertible symmetric matrix family is locally constant. -/
theorem sigNeg_locallyConstant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : X → Matrix ι ι ℝ) (hA : Continuous A) (hs : ∀ x, (A x).IsSymm)
    (hd : ∀ x, (A x).det ≠ 0) : IsLocallyConstant (fun x => sigNeg (A x).toQuadraticForm') := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  have hker : LinearMap.ker (A p).mulVecLin = ⊥ := by
    rw [Matrix.ker_mulVecLin_eq_bot_iff]
    intro v hv
    exact Matrix.mulVec_injective_of_det_ne_zero (hd p) (by simpa using hv)
  have h := sigNeg_eventually_bounds (fun x => (A x).toQuadraticForm')
    (continuous_matrixForm A hA) p
  filter_upwards [h] with x hx
  rw [radical_eq_ker _ (hs p), hker, finrank_bot, add_zero] at hx
  exact le_antisymm hx.2 hx.1

/-- On a preconnected set of invertible symmetric matrices, the negative index is constant. -/
theorem sigNeg_eq_on_preconnected {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : X → Matrix ι ι ℝ) (hA : Continuous A) {s : Set X} (hs : IsPreconnected s)
    (hsym : ∀ x ∈ s, (A x).IsSymm) (hd : ∀ x ∈ s, (A x).det ≠ 0)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    sigNeg (A x).toQuadraticForm' = sigNeg (A y).toQuadraticForm' := by
  let _ : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  have h := sigNeg_locallyConstant (fun x : s => A x) (hA.comp continuous_subtype_val)
    (fun x => hsym x x.property) (fun x => hd x x.property)
  exact h.apply_eq_of_preconnectedSpace (⟨x, hx⟩ : s) ⟨y, hy⟩

/-- The two indices on connected nonsingular sides bound the rank at their common limit. -/
theorem rank_add_index_jump_le_of_closure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : X → Matrix ι ι ℝ) (hA : Continuous A) (hsym : ∀ x, (A x).IsSymm)
    {s t : Set X} (hs : IsPreconnected s) (ht : IsPreconnected t)
    (hds : ∀ x ∈ s, (A x).det ≠ 0) (hdt : ∀ x ∈ t, (A x).det ≠ 0)
    {u v p : X} (hu : u ∈ s) (hv : v ∈ t) (hps : p ∈ closure s) (hpt : p ∈ closure t) :
    (A p).rank + (sigNeg (A v).toQuadraticForm' - sigNeg (A u).toQuadraticForm') ≤
      Fintype.card ι := by
  apply rank_add_index_jump_le_card A hA p (hsym p)
  · apply (mem_closure_iff_frequently.mp hps).mono
    exact fun x hx => sigNeg_eq_on_preconnected A hA hs (fun y _ => hsym y) hds hx hu
  · apply (mem_closure_iff_frequently.mp hpt).mono
    exact fun x hx => sigNeg_eq_on_preconnected A hA ht (fun y _ => hsym y) hdt hx hv

end OMA.MDO4.SpectralInertia
