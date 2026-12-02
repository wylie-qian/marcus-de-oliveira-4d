import MDO4.MixedPrincipalThreshold
import MDO4.MixedSingletonRoot

/-! The two principal root graphs have different signs of the quadratic height. -/

namespace OMA.MDO4.MixedPrincipalRoots

open Filter Set Polynomial Matrix MixedPrincipalData
open MixedPrincipalThreshold (Crossed Positive scalePair threshold threshold_pos continuous_threshold q₂_neg_iff)
open scoped Topology Polynomial BigOperators

noncomputable section

attribute [local irreducible] MixedPrincipalData.coefficient

abbrev Low := MixedSingletonRoot.Parameters
abbrev High := {u : Crossed // (∀ i, 0 < u i) ∧ coefficient 2 u < 0}

private theorem continuous_q : Continuous (fun p : Crossed × ℝ => q p.1 p.2) := by
  have h (j : ℕ) := (continuous_coeff j).comp (continuous_fst : Continuous (fun p : Crossed × ℝ => p.1))
  exact ((h 0).add (continuous_snd.mul (h 1))).add ((continuous_snd.pow 2).mul (h 2))

private theorem q_diff (u : Crossed) (r a : ℝ) :
    q u a = q u r + (a-r) * (coefficient 1 u + (a+r)*coefficient 2 u) := by
  unfold q
  ring

private theorem low_secant_pos {u : Crossed} (hu : ∀ i, 0 < u i) {r a : ℝ}
    (hr : r ∈ Ico 0 1) (ha : a ∈ Icc 0 1) (hz : q u r = 0) :
    0 < coefficient 1 u + (a+r)*coefficient 2 u := by
  rcases le_or_gt 0 (coefficient 2 u) with hc | hc
  · exact add_pos_of_pos_of_nonneg (coeff_one_pos u hu) (mul_nonneg (add_nonneg ha.1 hr.1) hc)
  · have h := q_at_one_pos u hu
    rw [q_diff u r 1, hz, zero_add] at h
    have h₁ : 0 < coefficient 1 u + (1+r)*coefficient 2 u :=
      pos_of_mul_pos_right h (sub_nonneg.mpr hr.2.le)
    exact h₁.trans_le (add_le_add le_rfl (mul_le_mul_of_nonpos_right (add_le_add ha.2 le_rfl) hc.le))

/-- Any nonnegative root below one belongs to the low parameter domain. -/
theorem low_mem_of_root (u : Crossed) (hu : ∀ i, 0 < u i) {r : ℝ}
    (hr : r ∈ Ico 0 1) (hz : q u r = 0) : u ∈ MixedSingletonRoot.domain := by
  have h := q_diff u r 0
  rw [hz, zero_add] at h
  have h₀ : q u 0 ≤ 0 := by
    rw [h]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.1)
      (low_secant_pos hu hr ⟨le_rfl, zero_le_one⟩ hz).le
  have hA : coefficient 0 u ≤ 0 := by simpa only [q, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] using h₀
  rw [coeff_zero] at hA
  exact ⟨hu, sub_nonpos.mp (nonpos_of_mul_nonpos_right hA
    (MixedSingletonPolynomial.P₀_pos u (fun i => (hu i).le)))⟩

private theorem low_exists (u : Low) : ∃ r : ℝ, r ∈ Ico 0 1 ∧ q u.val r = 0 := by
  have h₀ : q u.val 0 ≤ 0 := by
    simp only [q, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
    rw [coeff_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (MixedSingletonPolynomial.P₀_pos _ (fun i => (u.property.1 i).le)).le
      (sub_nonpos.mpr u.property.2)
  have h₁ := q_at_one_pos u.val u.property.1
  have hc : Continuous (q u.val) := continuous_q.comp (continuous_const.prodMk continuous_id)
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (a := (0 : ℝ)) (b := 1) zero_le_one hc.continuousOn ⟨h₀, h₁.le⟩
  have hn : r ≠ 1 := fun eq => h₁.ne' (eq ▸ he)
  exact ⟨r, ⟨hr.1, lt_of_le_of_ne hr.2 hn⟩, he⟩

def lowRoot (u : Low) : ℝ := (low_exists u).choose

theorem low_range (u : Low) : lowRoot u ∈ Ico 0 1 := (low_exists u).choose_spec.1

theorem low_zero (u : Low) : q u.val (lowRoot u) = 0 := (low_exists u).choose_spec.2

theorem low_simple (u : Low) : coefficient 1 u.val + 2 * lowRoot u * coefficient 2 u.val ≠ 0 := by
  have h := low_secant_pos u.property.1 (low_range u) ⟨(low_range u).1, (low_range u).2.le⟩ (low_zero u)
  rw [← two_mul] at h
  exact h.ne'

private theorem low_value (u : Low) (a : ℝ) :
    q u.val a = (a - lowRoot u) * (coefficient 1 u.val + (a+lowRoot u) * coefficient 2 u.val) := by
  rw [q_diff u.val (lowRoot u) a, low_zero, zero_add]

theorem low_eq (u : Low) {a : ℝ} (ha : a ∈ Ico 0 1) (hz : q u.val a = 0) : lowRoot u = a := by
  rw [low_value] at hz
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
    (low_secant_pos u.property.1 (low_range u) ⟨ha.1, ha.2.le⟩ (low_zero u)).ne')).symm

theorem low_height_pos (u : Low) : 0 < k₀ u.val - lowRoot u * crossSum u.val := by
  have h := mul_lt_mul_of_pos_right (low_range u).2 (crossSum_pos u.val u.property.1)
  rw [one_mul] at h
  exact sub_pos.mpr (h.trans (crossSum_lt_k u.val u.property.1))

theorem continuous_lowRoot : Continuous lowRoot := by
  have hc (a : ℝ) : Continuous (fun u : Low => q u.val a) :=
    continuous_q.comp (continuous_subtype_val.prodMk continuous_const)
  apply continuous_iff_continuousAt.mpr
  intro u
  apply tendsto_order.mpr
  constructor
  · intro a h
    by_cases ha : 0 ≤ a
    · have hall (v : Low) := low_secant_pos v.property.1 (low_range v)
        (show a ∈ Icc 0 1 from ⟨ha, (h.trans (low_range u).2).le⟩) (low_zero v)
      have hn : q u.val a < 0 := by rw [low_value]; exact mul_neg_of_neg_of_pos (sub_neg.mpr h) (hall u)
      filter_upwards [(isOpen_lt (hc a) continuous_const).mem_nhds hn] with v hv
      rw [low_value] at hv
      exact sub_neg.mp (neg_of_mul_neg_left hv (hall v).le)
    · exact Eventually.of_forall fun v => (lt_of_not_ge ha).trans_le (low_range v).1
  · intro a h
    by_cases ha : a ≤ 1
    · have hall (v : Low) := low_secant_pos v.property.1 (low_range v)
        (show a ∈ Icc 0 1 from ⟨(low_range u).1.trans h.le, ha⟩) (low_zero v)
      have hp : 0 < q u.val a := by rw [low_value]; exact mul_pos (sub_pos.mpr h) (hall u)
      filter_upwards [(isOpen_lt continuous_const (hc a)).mem_nhds hp] with v hv
      rw [low_value] at hv
      exact sub_pos.mp (pos_of_mul_pos_left hv (hall v).le)
    · exact Eventually.of_forall fun v => (low_range v).2.trans (lt_of_not_ge ha)

private theorem positive_convex : Convex ℝ {u : Crossed | ∀ i, 0 < u i} := by
  have he : {u : Crossed | ∀ i, 0 < u i} = Set.pi univ (fun _ => Ioi (0 : ℝ)) := by
    ext u
    simp [Set.mem_pi]
  rw [he]
  exact convex_pi (fun _ _ => convex_Ioi _)

private instance : PreconnectedSpace Positive :=
  isPreconnected_iff_preconnectedSpace.mp (positive_convex.isPathConnected
    ⟨fun _ => 1, fun _ => zero_lt_one⟩).isConnected.isPreconnected

private def anchor (v : Positive) : Positive :=
  ⟨![v.val 0,v.val 1,v.val 2,1,v.val 3], by
    intro i
    fin_cases i
    · exact v.property 0
    · exact v.property 1
    · exact v.property 2
    · exact zero_lt_one
    · exact v.property 3⟩

private theorem continuous_anchor : Continuous anchor := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have h (j : Fin 5) : Continuous (fun v : Positive => v.val j) := (continuous_apply j).comp continuous_subtype_val
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact continuous_const
  · exact h 3

private def paramScale (v : Positive) : ℝ := threshold (anchor v) + v.val 4

private theorem paramScale_pos (v : Positive) : 0 < paramScale v :=
  add_pos (threshold_pos (anchor v)) (v.property 4)

private def parametrization (v : Positive) : High :=
  ⟨scalePair (anchor v).val (paramScale v), by
    refine ⟨?_, (q₂_neg_iff (anchor v) (paramScale_pos v)).mpr (lt_add_of_pos_right _ (v.property 4))⟩
    intro i
    fin_cases i
    · exact (anchor v).property 0
    · exact (anchor v).property 1
    · exact mul_pos (paramScale_pos v) ((anchor v).property 2)
    · exact mul_pos (paramScale_pos v) ((anchor v).property 3)
    · exact (anchor v).property 4⟩

private theorem continuous_parametrization : Continuous parametrization := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have h (j : Fin 5) : Continuous (fun v : Positive => (anchor v).val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_anchor)
  have hs : Continuous paramScale :=
    (continuous_threshold.comp continuous_anchor).add ((continuous_apply 4).comp continuous_subtype_val)
  fin_cases i
  · exact h 0
  · exact h 1
  · exact hs.mul (h 2)
  · exact hs.mul (h 3)
  · exact h 4

private theorem parametrization_surjective : Function.Surjective parametrization := by
  intro w
  let u := w.val
  have hp (i : Fin 5) : 0 < u i := w.property.1 i
  let a : Positive := ⟨![u 0,u 1,u 2 / u 3,1,u 4], by
    intro i
    fin_cases i
    · exact hp 0
    · exact hp 1
    · exact div_pos (hp 2) (hp 3)
    · exact zero_lt_one
    · exact hp 4⟩
  have ha : scalePair a.val (u 3) = u := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · change u 3 * (u 2 / u 3) = u 2
      rw [mul_comm, div_mul_cancel₀ _ (hp 3).ne']
    · exact mul_one _
    · rfl
  have hm : 0 < u 3 - threshold a := by
    apply sub_pos.mpr ((q₂_neg_iff a (hp 3)).mp ?_)
    rw [ha]
    exact w.property.2
  let v : Positive := ⟨![u 0,u 1,u 2 / u 3,u 4,u 3 - threshold a], by
    intro i
    fin_cases i
    · exact hp 0
    · exact hp 1
    · exact div_pos (hp 2) (hp 3)
    · exact hp 4
    · exact hm⟩
  have hab : anchor v = a := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  have hs : paramScale v = u 3 := by
    change threshold (anchor v) + (u 3 - threshold a) = u 3
    rw [hab]
    ring
  refine ⟨v, Subtype.ext ?_⟩
  change scalePair (anchor v).val (paramScale v) = u
  rw [hab, hs, ha]

instance : PreconnectedSpace High := by
  rw [preconnectedSpace_iff_univ, ← parametrization_surjective.range_eq]
  exact isPreconnected_range continuous_parametrization

private def highPolynomial (u : Crossed) : ℝ[X] :=
  C (q u 1) + C (coefficient 1 u + 2*coefficient 2 u)*X + C (coefficient 2 u)*X^2

private theorem high_eval (u : Crossed) (x : ℝ) : (highPolynomial u).eval x = q u (1+x) := by
  simp only [highPolynomial, q, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

private theorem high_derivative (u : Crossed) (x : ℝ) :
    (highPolynomial u).derivative.eval x = coefficient 1 u + 2*(1+x)*coefficient 2 u := by
  simp [highPolynomial, derivative_add]
  ring

private theorem high_degree (u : High) : (highPolynomial u.val).natDegree = 2 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    have h₀ : j ≠ 0 := by omega
    have h₁ : 1 ≠ j := by omega
    have h₂ : j ≠ 2 := hj.ne'
    simp only [highPolynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C, Polynomial.coeff_X, h₀, h₁, h₂, if_false, mul_zero, add_zero]
  · simpa [highPolynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using u.property.2.ne

private theorem high_shape (u : High) : SignedRadialRoot.Shape (highPolynomial u.val) 1 := by
  have h₀ : 0 < (highPolynomial u.val).coeff 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, high_eval, add_zero]
    exact q_at_one_pos u.val u.property.1
  have h₂ : (highPolynomial u.val).coeff 2 < 0 := by
    simpa [highPolynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using u.property.2
  refine ⟨h₀, by rw [high_degree]; decide, by rw [leadingCoeff, high_degree]; exact h₂, ?_, ?_⟩
  · intro j hj
    have : j = 0 := by omega
    simpa only [this] using h₀.le
  · intro j hj
    rcases eq_or_lt_of_le (show 2 ≤ j by omega) with he | hlt
    · exact he ▸ h₂.le
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [high_degree])]

def highRoot (u : High) : ℝ := 1 + SignedRadialRoot.root (high_shape u)

theorem high_gt_one (u : High) : 1 < highRoot u := lt_add_of_pos_right _ (SignedRadialRoot.root_pos (high_shape u))

theorem high_zero (u : High) : q u.val (highRoot u) = 0 :=
  (high_eval u.val _).symm.trans (SignedRadialRoot.eval_root (high_shape u))

theorem high_simple (u : High) : coefficient 1 u.val + 2 * highRoot u * coefficient 2 u.val ≠ 0 := by
  have h := SignedRadialRoot.derivative_root_neg (high_shape u) (by decide)
  rw [high_derivative] at h
  exact h.ne

theorem high_mem_of_root (u : Crossed) (hu : ∀ i, 0 < u i) {r : ℝ}
    (hr : 1 < r) (hz : q u r = 0) : coefficient 2 u < 0 := by
  have h := q_diff u 1 r
  rw [hz] at h
  by_contra! hC
  have hp := add_pos_of_pos_of_nonneg (coeff_one_pos u hu)
    (mul_nonneg (by linarith only [hr] : 0 ≤ r+1) hC)
  exact (add_pos (q_at_one_pos u hu) (mul_pos (sub_pos.mpr hr) hp)).ne' h.symm

theorem high_eq (u : High) {a : ℝ} (ha : 1 < a) (hz : q u.val a = 0) : highRoot u = a := by
  have h := SignedRadialRoot.root_eq (high_shape u) (by decide) (sub_pos.mpr ha) (x := a-1)
  have he : 1 + (a-1) = a := by ring
  rw [highRoot, h (by rw [high_eval, he, hz]), he]

theorem high_height_neg (u : High) : k₀ u.val - highRoot u * crossSum u.val < 0 := by
  let a := k₀ u.val / crossSum u.val
  have hD := crossSum_pos u.val u.property.1
  have h₁ : 1 < a := by
    rw [lt_div_iff₀ hD, one_mul]
    exact crossSum_lt_k u.val u.property.1
  have he : 1 + (a-1) = a := by ring
  have hq : 0 < (highPolynomial u.val).eval (a-1) := by
    rw [high_eval, he]
    exact q_at_height_cut_pos u.val u.property.1
  have hr := (SignedRadialRoot.eval_pos_iff (high_shape u) (by decide) (sub_pos.mpr h₁)).mp hq
  apply sub_neg.mpr ((div_lt_iff₀ hD).mp ?_)
  change a < 1 + SignedRadialRoot.root (high_shape u)
  linarith only [hr]

theorem continuous_highRoot : Continuous highRoot := by
  have h : Continuous (fun z : High × ℝ => (highPolynomial z.1.val).eval z.2) := by
    simp_rw [high_eval]
    exact continuous_q.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_const.add continuous_snd))
  exact continuous_const.add (SignedRadialRoot.continuous_root _ high_shape (by decide) h)

end

end OMA.MDO4.MixedPrincipalRoots
