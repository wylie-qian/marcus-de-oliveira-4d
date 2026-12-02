import MDO4.MixedSingletonPolynomial
import Mathlib.Analysis.Convex.PathConnected

/-! The nonnegative matching roots form a graph over an upward-closed crossed-cost domain. -/

namespace OMA.MDO4.MixedSingletonRoot

open Filter Set MixedSingletonPolynomial
open scoped Topology BigOperators

noncomputable section

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

private abbrev Crossed := Fin 5 → ℝ

/-- Crossed costs that admit a nonnegative singleton root, including the reference boundary. -/
def domain : Set Crossed :=
  {u | (∀ i, 0 < u i) ∧ P₀ u ≤ 4 * ∏ i, u i}

private theorem reference_mem : (reference : Crossed) ∈ domain := by
  have hpos : ∀ i : Fin 5, 0 < (reference : Crossed) i := by
    intro i
    fin_cases i <;> norm_num [reference]
  have h := reference_coeffs.1
  rw [coeff_zero] at h
  exact ⟨hpos, (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (P₀_pos reference (fun i => (hpos i).le)).ne')).le⟩

private theorem domain_upward {u v : Crossed} (hu : u ∈ domain) (h : u ≤ v) : v ∈ domain :=
  ⟨fun i => (hu.1 i).trans_le (h i), boundary_upward hu.1 h hu.2⟩

private theorem domain_pathConnected : IsPathConnected domain := by
  apply isPathConnected_iff.mpr
  refine ⟨⟨reference, reference_mem⟩, fun u hu v hv => ?_⟩
  let w : Crossed := u ⊔ v
  have hpath (x : Crossed) (hx : x ∈ domain) (hxw : x ≤ w) : JoinedIn domain x w := by
    have h := (convex_Ici (𝕜 := ℝ) x).isPathConnected
      (⟨x, mem_Ici.mpr le_rfl⟩ : (Ici x).Nonempty)
    exact (h.joinedIn x (mem_Ici.mpr le_rfl) w (mem_Ici.mpr hxw)).mono (fun y hy => domain_upward hx hy)
  exact (hpath u hu le_sup_left).trans (hpath v hv le_sup_right).symm

/-- The positive crossed costs carry the topology of their Euclidean parameter domain. -/
abbrev Parameters := (domain : Set Crossed)

instance : PreconnectedSpace Parameters :=
  isPreconnected_iff_preconnectedSpace.mp domain_pathConnected.isConnected.isPreconnected

/-- The rational reference lies on the boundary with singleton root zero. -/
def ref : Parameters := ⟨reference, reference_mem⟩

/-- Matching factor as a polynomial function of the singleton coefficient. -/
def atCost (u : Crossed) (a : ℝ) : ℝ :=
  coeffAt 0 u + a * coeffAt 1 u + a^2 * coeffAt 2 u + a^3 * coeffAt 3 u

theorem atCost_eq (u : Crossed) (a : ℝ) :
    SectionPolynomial.value (Fin.cases a u) terms = atCost u a :=
  value_expansion a u

theorem mem_of_root_zero (u : Crossed) (hu : ∀ i, 0 < u i) (a : ℝ) (ha : 0 ≤ a)
    (hz : atCost u a = 0) : u ∈ domain := by
  have h₁ : 0 < coeffAt 1 u := positive_coeff_at (0 : Fin 3) u (fun i => (hu i).le)
  have h₂ : 0 < coeffAt 2 u := positive_coeff_at (1 : Fin 3) u (fun i => (hu i).le)
  have h₃ : 0 < coeffAt 3 u := positive_coeff_at (2 : Fin 3) u (fun i => (hu i).le)
  have h : coeffAt 0 u ≤ 0 := by
    unfold atCost at hz
    linarith only [hz, mul_nonneg ha h₁.le, mul_nonneg (sq_nonneg a) h₂.le,
      mul_nonneg (pow_nonneg ha 3) h₃.le]
  rw [coeff_zero] at h
  have he : P₀ u - 4 * ∏ i, u i ≤ 0 :=
    nonpos_of_mul_nonpos_right h (P₀_pos u (fun i => (hu i).le))
  exact ⟨hu, sub_nonpos.mp he⟩

private theorem strictMono_cost (u : Parameters) : StrictMonoOn (atCost u) (Ici 0) := by
  intro a ha b hb hab
  have h₁ : 0 < coeffAt 1 (u : Crossed) := positive_coeff_at (0 : Fin 3) u (fun i => (u.property.1 i).le)
  have h₂ : 0 < coeffAt 2 (u : Crossed) := positive_coeff_at (1 : Fin 3) u (fun i => (u.property.1 i).le)
  have h₃ : 0 < coeffAt 3 (u : Crossed) := positive_coeff_at (2 : Fin 3) u (fun i => (u.property.1 i).le)
  have hfirst := mul_lt_mul_of_pos_right hab h₁
  have hsecond := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mem_Ici.mp ha) hab.le 2) h₂.le
  have hthird := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mem_Ici.mp ha) hab.le 3) h₃.le
  exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le (add_lt_add_right hfirst _) hsecond) hthird

private theorem has_root (u : Parameters) : ∃ a : ℝ, 0 ≤ a ∧ atCost u a = 0 := by
  have hu : ∀ i, 0 ≤ (u : Crossed) i := fun i => (u.property.1 i).le
  have h₀ : coeffAt 0 (u : Crossed) ≤ 0 := by
    rw [coeff_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (P₀_pos u hu).le (sub_nonpos.mpr u.property.2)
  have h₁ : 0 < coeffAt 1 (u : Crossed) := positive_coeff_at (0 : Fin 3) u hu
  have h₂ : 0 < coeffAt 2 (u : Crossed) := positive_coeff_at (1 : Fin 3) u hu
  have h₃ : 0 < coeffAt 3 (u : Crossed) := positive_coeff_at (2 : Fin 3) u hu
  let a := (1 - coeffAt 0 (u : Crossed)) / coeffAt 1 (u : Crossed)
  have ha : 0 ≤ a := div_nonneg (by linarith) h₁.le
  have hfirst : a * coeffAt 1 (u : Crossed) = 1 - coeffAt 0 (u : Crossed) :=
    div_mul_cancel₀ _ h₁.ne'
  have hright : 0 ≤ atCost u a := by
    unfold atCost
    rw [hfirst]
    linarith only [mul_nonneg (sq_nonneg a) h₂.le, mul_nonneg (pow_nonneg ha 3) h₃.le]
  have hleft : atCost u 0 ≤ 0 := by simpa [atCost] using h₀
  have hc : Continuous (atCost u) := by unfold atCost; fun_prop
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc ha hc.continuousOn ⟨hleft, hright⟩
  exact ⟨t, ht.1, he⟩

/-- The unique nonnegative singleton root above a crossed-cost parameter. -/
noncomputable def root (u : Parameters) : ℝ := (has_root u).choose

theorem root_nonneg (u : Parameters) : 0 ≤ root u := (has_root u).choose_spec.1

theorem root_zero (u : Parameters) : atCost u (root u) = 0 := (has_root u).choose_spec.2

theorem root_eq (u : Parameters) (a : ℝ) (ha : 0 ≤ a) (hz : atCost u a = 0) :
    root u = a := strictMono_cost u |>.injOn (root_nonneg u) ha ((root_zero u).trans hz.symm)

theorem root_ref : root ref = 0 := by
  apply root_eq ref 0 le_rfl
  simpa [atCost, ref] using reference_coeffs.1

private theorem continuous_cost_at (a : ℝ) : Continuous (fun u : Parameters => atCost u a) := by
  let h (i : ℕ) := (continuous_coeffAt i).comp (continuous_subtype_val : Continuous (fun u : Parameters => (u : Crossed)))
  unfold atCost
  exact (((h 0).add (continuous_const.mul (h 1))).add (continuous_const.mul (h 2))).add
    (continuous_const.mul (h 3))

/-- The graph parameter gives a continuous singleton root, also at zero. -/
theorem continuous_root : Continuous root := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases ha0 : 0 ≤ a
    · have h : atCost u a < 0 := (strictMono_cost u ha0 (root_nonneg u) ha).trans_eq (root_zero u)
      have he := (isOpen_lt (continuous_cost_at a) continuous_const).mem_nhds h
      filter_upwards [he] with v hv
      by_contra! hn
      have hle := (strictMono_cost v).monotoneOn (root_nonneg v) ha0 hn
      rw [root_zero] at hle
      exact hle.not_gt hv
    · exact Eventually.of_forall (fun v => (lt_of_not_ge ha0).trans_le (root_nonneg v))
  · intro a ha
    have ha0 := (root_nonneg u).trans ha.le
    have h : 0 < atCost u a := (root_zero u).symm.trans_lt (strictMono_cost u (root_nonneg u) ha0 ha)
    have he := (isOpen_lt continuous_const (continuous_cost_at a)).mem_nhds h
    filter_upwards [he] with v hv
    by_contra! hn
    have hle := (strictMono_cost v).monotoneOn ha0 (root_nonneg v) hn
    rw [root_zero] at hle
    exact hle.not_gt hv

end

end OMA.MDO4.MixedSingletonRoot
