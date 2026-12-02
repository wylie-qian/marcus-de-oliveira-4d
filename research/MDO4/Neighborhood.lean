import Mathlib

/-! Stability of the positive facet certificates used in `Neighborhood.py`. -/

namespace OMA.MDO4

open Filter Topology

/-- For a varying facet gap, a positive certificate persists whenever its variation
belongs to the span of the same generators. The parameter neighborhood works for
all evaluations of the resulting coefficient identity. -/
theorem positive_certificate_near {P E ι : Type*} [TopologicalSpace P] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : (ι → ℝ) →ₗ[ℝ] E) (gap : P → E) (p₀ : P) (hc : ContinuousAt gap p₀)
    (w₀ : ι → ℝ) (hp : ∀ i, 0 < w₀ i) (h₀ : L w₀ = gap p₀)
    (hspan : ∀ p, gap p - gap p₀ ∈ LinearMap.range L) :
    ∀ᶠ p in 𝓝 p₀, ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ L w = gap p := by
  classical
  obtain ⟨R, hR⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  let d (p : P) : LinearMap.range L := ⟨gap p - gap p₀, hspan p⟩
  have hd : ContinuousAt d p₀ := tendsto_subtype_rng.mpr (hc.sub continuousAt_const)
  let w (p : P) := w₀ + R (d p)
  have hw : ContinuousAt w p₀ :=
    continuousAt_const.add (R.continuous_of_finiteDimensional.continuousAt.comp hd)
  have hd₀ : d p₀ = 0 := Subtype.ext (sub_self _)
  have hw₀ : w p₀ = w₀ := by simp [w, hd₀]
  have hpos : ∀ᶠ p in 𝓝 p₀, ∀ i, 0 < w p i := by
    apply Filter.eventually_all.mpr
    intro i
    exact continuousAt_const.eventually_lt ((continuous_apply i).continuousAt.comp hw)
      (by simpa [hw₀] using hp i)
  filter_upwards [hpos] with p good
  refine ⟨w p, good, ?_⟩
  have hr : L (R (d p)) = gap p - gap p₀ :=
    congrArg Subtype.val (LinearMap.congr_fun hR (d p))
  rw [show w p = w₀ + R (d p) from rfl, map_add, h₀, hr, add_sub_cancel]

end OMA.MDO4
