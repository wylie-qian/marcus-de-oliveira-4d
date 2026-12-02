import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Algebra.Polynomial

/-! A single coefficient sign transition gives a continuous simple positive root. -/

namespace OMA.MDO4.SignedRadialRoot

open Filter Polynomial Set
open scoped BigOperators Polynomial Topology

/-- The coefficient at the pivot is free. Lower powers have nonnegative coefficients and
higher powers have nonpositive coefficients. The end coefficients have strict signs. -/
structure Shape (p : ℝ[X]) (pivot : ℕ) : Prop where
  constant_pos : 0 < p.coeff 0
  degree_pos : 0 < p.natDegree
  leading_neg : p.leadingCoeff < 0
  lower : ∀ j < pivot, 0 ≤ p.coeff j
  upper : ∀ j > pivot, p.coeff j ≤ 0

private theorem weighted_derivative (p : ℝ[X]) (s : ℕ) (x : ℝ) :
    x * p.derivative.eval x - (s : ℝ)*p.eval x =
      ∑ j ∈ p.support, ((j : ℝ)-s)*p.coeff j*x^j := by
  have hd : x * p.derivative.eval x =
      ∑ j ∈ p.support, (j : ℝ)*p.coeff j*x^j := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow, derivative_sum]
    simp only [eval_finsetSum, derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    cases j with
    | zero => simp
    | succ j => simp only [Nat.add_sub_cancel, pow_succ]; ring
  have he : p.eval x = ∑ j ∈ p.support, p.coeff j*x^j := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [hd, he, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem weighted_derivative_neg {p : ℝ[X]} {s : ℕ} (h : Shape p s) (hs : 0 < s)
    {x : ℝ} (hx : 0 < x) : x * p.derivative.eval x - (s : ℝ)*p.eval x < 0 := by
  rw [weighted_derivative]
  calc
    _ < ∑ j ∈ p.support, (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro j _
        apply mul_nonpos_of_nonpos_of_nonneg _ (pow_nonneg hx.le _)
        rcases lt_trichotomy j s with hlt | heq | hgt
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hlt.le)) (h.lower j hlt)
        · subst j
          simp
        · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast hgt.le)) (h.upper j hgt)
      · refine ⟨0, mem_support_iff.mpr h.constant_pos.ne', ?_⟩
        simp only [Nat.cast_zero, zero_sub, pow_zero, mul_one]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by exact_mod_cast hs)) h.constant_pos
    _ = _ := by simp

private theorem normalized_antitone {p : ℝ[X]} {s : ℕ} (h : Shape p s) (hs : 0 < s) :
    StrictAntiOn (fun x : ℝ => p.eval x / x^s) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · exact p.continuous.continuousOn.div (continuous_id.pow s).continuousOn
      (fun t ht => pow_ne_zero _ (mem_Ioi.mp ht).ne')
  · rw [interior_Ioi]
    intro x hx
    have hx0 := mem_Ioi.mp hx
    have hp : HasDerivAt (fun t => p.eval t) (p.derivative.eval x) x := p.hasDerivAt x
    have hd := HasDerivAt.div hp (hasDerivAt_pow s x) (pow_ne_zero _ hx0.ne')
    change deriv ((fun t => p.eval t) / fun t : ℝ => t^s) x < 0
    rw [hd.deriv]
    have he : p.derivative.eval x * x^s - p.eval x * ((s : ℝ) * x^(s-1)) =
        x^(s-1) * (x*p.derivative.eval x - (s : ℝ)*p.eval x) := by
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
      simp only [Nat.succ_sub_one, pow_succ]
      ring
    rw [he]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos hx0 _)
      (weighted_derivative_neg h hs hx0)) (sq_pos_of_ne_zero (pow_ne_zero _ hx0.ne'))

private theorem exists_positive_root {p : ℝ[X]} {s : ℕ} (h : Shape p s) :
    ∃ x : ℝ, 0 < x ∧ p.eval x = 0 := by
  have hlim := p.tendsto_atBot_of_leadingCoeff_nonpos (natDegree_pos_iff_degree_pos.mp h.degree_pos)
    h.leading_neg.le
  obtain ⟨b, hb, hneg⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually_lt_atBot 0)).exists
  have hp : 0 < p.eval 0 := by simpa only [← coeff_zero_eq_eval_zero] using h.constant_pos
  obtain ⟨x, hx, hz⟩ := intermediate_value_Icc' hb.le p.continuous.continuousOn ⟨hneg.le, hp.le⟩
  have hx0 : x ≠ 0 := fun he => hp.ne' (he ▸ hz)
  exact ⟨x, lt_of_le_of_ne hx.1 hx0.symm, hz⟩

/-- The selected positive root. Its uniqueness follows from the coefficient signs. -/
noncomputable def root {p : ℝ[X]} {s : ℕ} (h : Shape p s) : ℝ :=
  (exists_positive_root h).choose

theorem root_pos {p : ℝ[X]} {s : ℕ} (h : Shape p s) : 0 < root h :=
  (exists_positive_root h).choose_spec.1

theorem eval_root {p : ℝ[X]} {s : ℕ} (h : Shape p s) : p.eval (root h) = 0 :=
  (exists_positive_root h).choose_spec.2

theorem root_eq {p : ℝ[X]} {s : ℕ} (h : Shape p s) (hs : 0 < s) {x : ℝ}
    (hx : 0 < x) (he : p.eval x = 0) : root h = x := by
  apply (normalized_antitone h hs).injOn (root_pos h) hx
  simp only [eval_root, he, zero_div]

theorem eval_pos_iff {p : ℝ[X]} {s : ℕ} (h : Shape p s) (hs : 0 < s) {x : ℝ}
    (hx : 0 < x) : 0 < p.eval x ↔ x < root h := by
  have hr : p.eval (root h) / (root h)^s = 0 := by simp [eval_root]
  have hm := normalized_antitone h hs
  rw [← show 0 < p.eval x / x^s ↔ 0 < p.eval x by rw [lt_div_iff₀ (pow_pos hx _)]; simp, ← hr]
  exact hm.lt_iff_gt (root_pos h) hx

theorem eval_neg_iff {p : ℝ[X]} {s : ℕ} (h : Shape p s) (hs : 0 < s) {x : ℝ}
    (hx : 0 < x) : p.eval x < 0 ↔ root h < x := by
  have hr : p.eval (root h) / (root h)^s = 0 := by simp [eval_root]
  have hm := normalized_antitone h hs
  rw [← show p.eval x / x^s < 0 ↔ p.eval x < 0 by rw [div_lt_iff₀ (pow_pos hx _)]; simp, ← hr]
  exact hm.lt_iff_gt hx (root_pos h)

theorem derivative_root_neg {p : ℝ[X]} {s : ℕ} (h : Shape p s) (hs : 0 < s) :
    p.derivative.eval (root h) < 0 := by
  have hn := weighted_derivative_neg h hs (root_pos h)
  rw [eval_root, mul_zero, sub_zero] at hn
  exact neg_of_mul_neg_right hn (root_pos h).le

/-- A continuously evaluated polynomial family with the same pivot has continuous selected roots. -/
theorem continuous_root {B : Type*} [TopologicalSpace B] (p : B → ℝ[X]) {s : ℕ}
    (h : ∀ b, Shape (p b) s) (hs : 0 < s)
    (hc : Continuous (fun z : B × ℝ => (p z.1).eval z.2)) :
    Continuous (fun b => root (h b)) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  apply tendsto_order.mpr
  have heval (a : ℝ) : Continuous (fun x : B => (p x).eval a) := by
    have hpair : Continuous (fun x : B => (x,a)) := continuous_id.prodMk continuous_const
    exact hc.comp hpair
  constructor
  · intro a ha
    by_cases hpos : 0 < a
    · have hp := (eval_pos_iff (h b) hs hpos).mpr ha
      have he : ∀ᶠ y in 𝓝 b, 0 < (p y).eval a := (isOpen_lt continuous_const (heval a)).mem_nhds hp
      exact he.mono (fun y hy => (eval_pos_iff (h y) hs hpos).mp hy)
    · exact Eventually.of_forall (fun y => (le_of_not_gt hpos).trans_lt (root_pos (h y)))
  · intro a ha
    have hpos := (root_pos (h b)).trans ha
    have hn := (eval_neg_iff (h b) hs hpos).mpr ha
    have he : ∀ᶠ y in 𝓝 b, (p y).eval a < 0 := (isOpen_lt (heval a) continuous_const).mem_nhds hn
    exact he.mono (fun y hy => (eval_neg_iff (h y) hs hpos).mp hy)

/-- A finite uniform degree bound and continuous coefficients give joint continuous evaluation. -/
theorem continuous_eval {B : Type*} [TopologicalSpace B] (p : B → ℝ[X]) (d : ℕ)
    (hd : ∀ b, (p b).natDegree < d) (hc : ∀ k, Continuous (fun b => (p b).coeff k)) :
    Continuous (fun z : B × ℝ => (p z.1).eval z.2) := by
  simp_rw [fun z : B × ℝ => Polynomial.eval_eq_sum_range' (hd z.1) z.2]
  exact continuous_finsetSum _ (fun k _ => ((hc k).comp continuous_fst).mul (continuous_snd.pow k))

/-- Translate the evaluation variable by the given center. -/
noncomputable def shifted (p : ℝ[X]) (a : ℝ) : ℝ[X] := p.comp (C a + X)

theorem eval_shifted (p : ℝ[X]) (a t : ℝ) : (shifted p a).eval t = p.eval (a+t) := by
  simp [shifted, eval_comp]

theorem shifted_coeff_zero (p : ℝ[X]) (a : ℝ) : (shifted p a).coeff 0 = p.eval a := by
  rw [coeff_zero_eq_eval_zero, eval_shifted, add_zero]

theorem shifted_coeff_one (p : ℝ[X]) (a : ℝ) : (shifted p a).coeff 1 = p.derivative.eval a := by
  have he : ((shifted p a).derivative).eval 0 = (shifted p a).coeff 1 := by
    simp [← coeff_zero_eq_eval_zero, coeff_derivative]
  rw [← he]
  simp [shifted, derivative_comp, eval_comp]

private theorem shifted_divX_eval (p : ℝ[X]) (a t : ℝ) (d : ℕ)
    (hd : p.natDegree < d) (ha : p.eval a = 0) :
    (shifted p a).divX.eval t =
      ∑ k ∈ Finset.range d, p.coeff k * ∑ j ∈ Finset.range k, (a+t)^j*a^(k-1-j) := by
  let A := C a + X
  let F (k : ℕ) : ℝ[X] := ∑ j ∈ Finset.range k, A^j*(C a)^(k-1-j)
  let T : ℝ[X] := ∑ k ∈ Finset.range d, C (p.coeff k) * F k
  have hf (k : ℕ) : A^k = (C a)^k + X*F k := by
    have hh := (Commute.all A (C a)).mul_geom_sum₂ k
    change (A-C a)*F k = A^k-(C a)^k at hh
    have hx : A-C a = X := by dsimp [A]; ring
    rw [hx] at hh
    rw [hh]
    ring
  have hconst : (∑ k ∈ Finset.range d, C (p.coeff k) * (C a)^k) = 0 := by
    have hh := congrArg (C : ℝ →+* ℝ[X]) (eval_eq_sum_range' hd a)
    simp only [map_sum, map_mul, map_pow] at hh
    rw [← hh, ha, map_zero]
  have he : shifted p a = X * T := by
    calc
      _ = ∑ k ∈ Finset.range d, C (p.coeff k) * A^k := by
        change p.comp A = _
        conv_lhs => rw [p.as_sum_range_C_mul_X_pow' hd]
        simp only [sum_comp, mul_comp, C_comp, pow_comp, X_comp]
      _ = (∑ k ∈ Finset.range d, C (p.coeff k) * (C a)^k) + X*T := by
        dsimp only [T]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [hf]
        ring
      _ = _ := by rw [hconst, zero_add]
  have hX := divX_mul_X_add (shifted p a)
  rw [shifted_coeff_zero, ha, map_zero, add_zero] at hX
  have hdiv : (shifted p a).divX = T :=
    mul_right_cancel₀ Polynomial.X_ne_zero (hX.trans (he.trans (mul_comm _ _)))
  rw [hdiv]
  simp only [T, F, A, eval_finsetSum, eval_mul, eval_add, eval_pow, eval_C, eval_X]

/-- The quotient of a translated polynomial by its simple-root coordinate evaluates continuously. -/
theorem continuous_shifted_divX {B : Type*} [TopologicalSpace B] (p : B → ℝ[X]) (d : ℕ)
    (hd : ∀ b, (p b).natDegree < d) (hc : ∀ k, Continuous (fun b => (p b).coeff k))
    (r : B → ℝ) (hr : Continuous r) (hz : ∀ b, (p b).eval (r b) = 0) :
    Continuous (fun z : B × ℝ => (shifted (p z.1) (r z.1)).divX.eval z.2) := by
  simp_rw [fun z : B × ℝ => shifted_divX_eval (p z.1) (r z.1) z.2 d (hd z.1) (hz z.1)]
  have hR : Continuous (fun z : B × ℝ => r z.1) := hr.comp continuous_fst
  exact continuous_finsetSum _ (fun k _ => ((hc k).comp continuous_fst).mul
    (continuous_finsetSum _ (fun j _ => ((hR.add continuous_snd).pow j).mul (hR.pow _))))

end OMA.MDO4.SignedRadialRoot
