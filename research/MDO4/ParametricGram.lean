import Mathlib

/-! A linear movement of a spectral slot can enlarge its set of maximizing permutations. -/

namespace OMA.MDO4.ParametricGram

open scoped BigOperators

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]

private theorem direction (a b total : V →ₗ[ℝ] ℝ) (hdim : 3 < Module.finrank ℝ V) :
    ∃ v : V, v ≠ 0 ∧ a v = 0 ∧ b v = 0 ∧ total v = 0 := by
  let H : V →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi ![a, b, total]
  have hn : ¬ Function.Injective H := by
    intro hh
    have h := LinearMap.finrank_le_finrank_of_injective hh
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  simp only [Function.Injective, not_forall] at hn
  obtain ⟨x, y, hxy, hne⟩ := hn
  have Hz : H (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  refine ⟨x - y, sub_ne_zero.mpr hne, ?_, ?_, ?_⟩
  · simpa [H] using congrFun Hz (0 : Fin 3)
  · simpa [H] using congrFun Hz (1 : Fin 3)
  · simpa [H] using congrFun Hz (2 : Fin 3)

/-- Move to a new contact without increasing a linear objective. Two linear forms
whose common kernel preserves the original contacts suffice in dimension four. -/
theorem exists_larger_contact_set (gap : V →ₗ[ℝ] (ι → ℝ)) (hInjective : Function.Injective gap)
    (hdim : 3 < Module.finrank ℝ V) (a b objective : V →ₗ[ℝ] ℝ) (x : V)
    (hx : ∀ i, 0 ≤ gap x i)
    (hkeep : ∀ i, gap x i = 0 → ∀ v : V, a v = 0 → b v = 0 → gap v i = 0) :
    ∃ y : V, (∀ i, 0 ≤ gap y i) ∧ (∀ i, gap x i = 0 → gap y i = 0) ∧
      (∃ i, 0 < gap x i ∧ gap y i = 0) ∧ objective y ≤ objective x ∧
        (∑ i, gap y i) = ∑ i, gap x i := by
  classical
  let total : V →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ i, gap v i
      map_add' := by intro u v; simp [Finset.sum_add_distrib]
      map_smul' := by intro t v; simp [Finset.mul_sum] }
  obtain ⟨v₀, hv₀, ha₀, hb₀, hs₀⟩ := direction a b total hdim
  have hex : ∃ v : V, v ≠ 0 ∧ a v = 0 ∧ b v = 0 ∧ total v = 0 ∧ objective v ≤ 0 := by
    by_cases hv : objective v₀ ≤ 0
    · exact ⟨v₀, hv₀, ha₀, hb₀, hs₀, hv⟩
    · refine ⟨-v₀, neg_ne_zero.mpr hv₀, by simp [ha₀], by simp [hb₀], by simp [hs₀], ?_⟩
      rw [map_neg]
      linarith
  obtain ⟨v, hv, ha, hb, hs, ho⟩ := hex
  change (∑ i, gap v i) = 0 at hs
  let N : Finset ι := Finset.univ.filter (fun i => gap v i < 0)
  have hN : N.Nonempty := by
    by_contra hn
    have hpos (i : ι) : 0 ≤ gap v i := by
      by_contra! hh
      exact hn ⟨i, by simp [N, hh]⟩
    have hzero : ∀ i, gap v i = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hpos i)).mp hs
      exact fun i => h i (Finset.mem_univ i)
    have hgv : gap v = gap 0 := by
      funext i
      simpa using hzero i
    exact hv (hInjective hgv)
  let time (i : ι) := gap x i / (-gap v i)
  obtain ⟨j, hj, hjmin⟩ := N.exists_min_image time hN
  have hjneg : gap v j < 0 := (Finset.mem_filter.mp hj).2
  have hjpos : 0 < gap x j := by
    refine lt_of_le_of_ne (hx j) ?_
    intro h
    have hz := hkeep j h.symm v ha hb
    linarith
  let t := time j
  have ht : 0 < t := div_pos hjpos (neg_pos.mpr hjneg)
  let y := x + t • v
  have hy (i : ι) : gap y i = gap x i + t * gap v i := by
    simp [y]
  refine ⟨y, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hy]
    by_cases h : gap v i < 0
    · have hmin : t ≤ time i := hjmin i (by simp [N, h])
      have hh := (le_div_iff₀ (neg_pos.mpr h)).mp hmin
      linarith
    · exact add_nonneg (hx i) (mul_nonneg ht.le (le_of_not_gt h))
  · intro i h
    rw [hy, h, hkeep i h v ha hb, mul_zero, add_zero]
  · refine ⟨j, hjpos, ?_⟩
    have h : t * (-gap v j) = gap x j := div_mul_cancel₀ _ (neg_pos.mpr hjneg).ne'
    rw [hy]
    linarith
  · rw [show objective y = objective x + t * objective v by simp [y]]
    linarith [mul_nonpos_of_nonneg_of_nonpos ht.le ho]
  · simp only [hy, Finset.sum_add_distrib, ← Finset.mul_sum, hs, mul_zero, add_zero]

/-- Contact differences that share a nonzero complex factor impose the same
single real linear equation on variations of that factor. -/
theorem re_mul_zero_of_common_contact {a b z u : ℂ} (ha : a ≠ 0) (hz : z ≠ 0)
    (hza : (a * z).re = 0) (hzb : (b * z).re = 0) (hua : (a * u).re = 0) :
    (b * u).re = 0 := by
  have him : (a * z).im ≠ 0 := by
    intro him
    have hzero : a * z = 0 := Complex.ext (by simpa using hza) (by simpa using him)
    exact (mul_ne_zero ha hz) hzero
  let d := (b * z).im / (a * z).im
  have h : b = (d : ℂ) * a := by
    apply mul_right_cancel₀ hz
    rw [mul_assoc]
    apply Complex.ext
    · simp [hza, hzb]
    · calc
        (b * z).im = d * (a * z).im := (div_mul_cancel₀ _ him).symm
        _ = ((d : ℂ) * (a * z)).im := by simp only [Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
  rw [h, mul_assoc]
  simp [hua]

/-- Two real-linearly independent complex directions detect a vanishing real
bilinear multiplier. This is the injectivity test for a spectral slot. -/
theorem eq_zero_of_re_mul_two {x d e : ℂ} (h : d.re * e.im - d.im * e.re ≠ 0)
    (hd : (x * d).re = 0) (he : (x * e).re = 0) : x = 0 := by
  simp only [Complex.mul_re] at hd he
  apply Complex.ext
  · have hzero : x.re * (d.re * e.im - d.im * e.re) = 0 := by
      linear_combination e.im * hd - d.im * he
    simp only [Complex.zero_re]
    exact (mul_eq_zero.mp hzero).resolve_right h
  · have hzero : x.im * (d.re * e.im - d.im * e.re) = 0 := by
      linear_combination e.re * hd - d.re * he
    simp only [Complex.zero_im]
    exact (mul_eq_zero.mp hzero).resolve_right h

private noncomputable def realMultiplier (c : ℂ) (z : V →ₗ[ℝ] ℂ) : V →ₗ[ℝ] ℝ where
  toFun x := (c * z x).re
  map_add' := by intro u v; simp [mul_add]
  map_smul' := by intro r v; simp [smul_eq_mul]; ring

/-- If a group of contact differences has a shared nonzero factor, one equation
preserves the group. A second equation can preserve all other contacts. -/
theorem exists_larger_contact_set_of_common_factor
    (gap : V →ₗ[ℝ] (ι → ℝ)) (hInjective : Function.Injective gap)
    (hdim : 3 < Module.finrank ℝ V) (b objective : V →ₗ[ℝ] ℝ) (x : V)
    (hx : ∀ i, 0 ≤ gap x i) (S : Set ι) (c : ι → ℂ) (z : V →ₗ[ℝ] ℂ) (hz : z x ≠ 0)
    (hin : ∀ i ∈ S, gap x i = 0 → ∀ v, gap v i = (c i * z v).re)
    (hout : ∀ i ∉ S, gap x i = 0 → ∀ v, b v = 0 → gap v i = 0) :
    ∃ y : V, (∀ i, 0 ≤ gap y i) ∧ (∀ i, gap x i = 0 → gap y i = 0) ∧
      (∃ i, 0 < gap x i ∧ gap y i = 0) ∧ objective y ≤ objective x ∧
        (∑ i, gap y i) = ∑ i, gap x i := by
  classical
  by_cases h : ∃ j ∈ S, gap x j = 0 ∧ c j ≠ 0
  · obtain ⟨j, hj, hxj, hcj⟩ := h
    refine exists_larger_contact_set gap hInjective hdim (realMultiplier (c j) z) b objective x hx ?_
    intro i hxi v ha hb
    by_cases hi : i ∈ S
    · have hzj : (c j * z x).re = 0 := (hin j hj hxj x).symm.trans hxj
      have hzi : (c i * z x).re = 0 := (hin i hi hxi x).symm.trans hxi
      exact (hin i hi hxi v).trans (re_mul_zero_of_common_contact hcj hz hzj hzi ha)
    · exact hout i hi hxi v hb
  · refine exists_larger_contact_set gap hInjective hdim 0 b objective x hx ?_
    intro i hxi v _ hb
    by_cases hi : i ∈ S
    · have hc : c i = 0 := by
        by_contra hci
        exact h ⟨i, hi, hxi, hci⟩
      simp [hin i hi hxi, hc]
    · exact hout i hi hxi v hb

noncomputable def bracket (x y : ℂ × ℂ) : ℂ := x.1 * y.2 - x.2 * y.1

noncomputable def projectiveAction (T : Matrix (Fin 2) (Fin 2) ℂ) (x : ℂ × ℂ) : ℂ × ℂ :=
  (T 0 0 * x.1 + T 0 1 * x.2, T 1 0 * x.1 + T 1 1 * x.2)

theorem bracket_projectiveAction (T : Matrix (Fin 2) (Fin 2) ℂ) (x y : ℂ × ℂ) :
    bracket (projectiveAction T x) (projectiveAction T y) = T.det * bracket x y := by
  simp [bracket, projectiveAction, Matrix.det_fin_two]
  ring

/-- A simultaneous change of chart acts by one scalar on every matching product. -/
theorem matching_product_projectiveAction (T : Matrix (Fin 2) (Fin 2) ℂ)
    (a b : ι → ℂ × ℂ) (σ : Equiv.Perm ι) :
    (∏ i, bracket (projectiveAction T (a i)) (projectiveAction T (b (σ i)))) =
      T.det ^ Fintype.card ι * ∏ i, bracket (a i) (b (σ i)) := by
  simp [bracket_projectiveAction, Finset.prod_mul_distrib]

open scoped Matrix in
/-- The chart putting three distinct projective points at infinity, zero, and minus one. -/
noncomputable def normalization (u v w : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-bracket u w * v.2, bracket u w * v.1; bracket v w * u.2, -bracket v w * u.1]

theorem normalization_det (u v w : ℂ × ℂ) :
    (normalization u v w).det = bracket u w * bracket v w * bracket u v := by
  simp [normalization, Matrix.det_fin_two, bracket]
  ring

theorem normalization_action (u v w x : ℂ × ℂ) :
    projectiveAction (normalization u v w) x =
      (bracket u w * bracket v x, -bracket v w * bracket u x) := by
  apply Prod.ext <;> simp [projectiveAction, normalization, bracket] <;> ring

/-- A point has a finite coordinate in this chart exactly when it avoids the
chosen root at infinity. The two further roots set the scale and translation. -/
theorem normalization_finite_iff (u v w x : ℂ × ℂ) (h : bracket v w ≠ 0) :
    (projectiveAction (normalization u v w) x).2 ≠ 0 ↔ bracket u x ≠ 0 := by
  rw [normalization_action]
  simp [h]

theorem normalization_anchors (u v w : ℂ × ℂ) (huv : bracket u v ≠ 0)
    (huw : bracket u w ≠ 0) (hvw : bracket v w ≠ 0) :
    let T := normalization u v w
    (projectiveAction T u).1 ≠ 0 ∧ (projectiveAction T u).2 = 0 ∧
      (projectiveAction T v).1 = 0 ∧ (projectiveAction T v).2 ≠ 0 ∧
      (projectiveAction T w).1 = -(projectiveAction T w).2 ∧ (projectiveAction T w).2 ≠ 0 := by
  have huv' : bracket v u = -bracket u v := by unfold bracket; ring
  have hself (x : ℂ × ℂ) : bracket x x = 0 := by unfold bracket; ring
  simp [normalization_action, huv', hself, huv, huw, hvw, mul_comm]

end OMA.MDO4.ParametricGram
