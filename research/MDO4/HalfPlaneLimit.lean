import MDO4.CompactRealMatchingSupport
import MDO4.ProductCone
import MDO4.HalfPlanePick

/-! The Schwarz–Pick estimate on one real ray forces simultaneous real
subsequential slopes at infinity for a finite family of half-plane maps. -/

namespace OMA.MDO4.HalfPlaneLimit

open scoped Topology ComplexConjugate
open Filter Set Metric

/-- The two-point half-plane estimate for values already divided by their
positive real arguments. The ratio is the second argument over the first. -/
def Estimate (q : ℝ) (a b : ℂ) : Prop :=
  Complex.normSq (a - (q : ℂ)*b) ≤ (1-q)^2 * a.re * b.re

private theorem estimate_limit {ι : Type*} {L : Filter ι} [L.NeBot]
    {q : ι → ℝ} {a b : ι → ℂ} {r : ℝ} {z w : ℂ}
    (hq : Tendsto q L (𝓝 r)) (ha : Tendsto a L (𝓝 z)) (hb : Tendsto b L (𝓝 w))
    (h : ∀ i, Estimate (q i) (a i) (b i)) : Estimate r z w := by
  unfold Estimate at h ⊢
  apply le_of_tendsto_of_tendsto' (b := L) _ _ h
  · exact Complex.continuous_normSq.continuousAt.tendsto.comp
      (ha.sub ((Complex.continuous_ofReal.continuousAt.tendsto.comp hq).mul hb))
  · exact (((tendsto_const_nhds.sub hq).pow 2).mul
      (Complex.continuous_re.continuousAt.tendsto.comp ha)).mul
      (Complex.continuous_re.continuousAt.tendsto.comp hb)

private theorem estimate_norm_bound {a b : ℂ} {q : ℝ} (hq : q ∈ Icc 0 1)
    (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (h : Estimate q a b) : ‖a‖ ≤ 3*‖b‖ := by
  have hq2 : (1-q)^2 ≤ 1 := by nlinarith [mul_nonneg hq.1 (sub_nonneg.mpr hq.2)]
  have he : ‖a-(q : ℂ)*b‖^2 ≤ ‖a‖*‖b‖ := by
    rw [Complex.sq_norm]
    calc
      _ ≤ (1-q)^2 * a.re * b.re := h
      _ ≤ 1 * a.re * b.re := by gcongr
      _ ≤ ‖a‖*‖b‖ := by
        rw [one_mul]
        exact mul_le_mul ((le_abs_self _).trans (Complex.abs_re_le_norm a))
          ((le_abs_self _).trans (Complex.abs_re_le_norm b)) hb (norm_nonneg _)
  have he2 : 2*‖a-(q : ℂ)*b‖ ≤ ‖a‖+‖b‖ :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp (by nlinarith [sq_nonneg (‖a‖-‖b‖)])
  have hqb : ‖(q : ℂ)*b‖ ≤ ‖b‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hq.2
  have hsum := norm_add_le (a-(q : ℂ)*b) ((q : ℂ)*b)
  rw [sub_add_cancel] at hsum
  linarith

/-- A common subsequence of the normalized values of any finite family
satisfying the Pick bounds converges to a nonnegative real array. -/
theorem exists_real_subsequence {S : Type*} [Fintype S] (u : ℕ → S → ℂ)
    (hpos : ∀ n s, 0 ≤ (u n s).re)
    (hp : ∀ (n m : ℕ) s, Estimate (((m : ℝ)+1)/((n : ℝ)+1)) (u n s) (u m s)) :
    ∃ (v : S → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ s, 0 ≤ v s) ∧
      ∀ s, Tendsto (fun n => u (φ n) s) atTop (𝓝 (v s : ℂ)) := by
  classical
  let box := {z : S → ℂ | ∀ s, z s ∈ closedBall (0 : ℂ) (3*‖u 0 s‖)}
  have hc : IsCompact box := isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hbox (n : ℕ) : u n ∈ box := by
    intro s
    rw [mem_closedBall,dist_zero_right]
    apply estimate_norm_bound (q := ((0 : ℕ) + 1 : ℝ)/((n : ℝ)+1)) _ (hpos n s) (hpos 0 s)
      (hp n 0 s)
    constructor
    · positivity
    · apply (div_le_one (by positivity)).mpr
      simp
  obtain ⟨z,_,φ,hφ,hz⟩ := hc.tendsto_subseq hbox
  have hz' (s : S) : Tendsto (fun n => u (φ n) s) atTop (𝓝 (z s)) :=
    (tendsto_pi_nhds.mp hz) s
  have hreal (s : S) : (z s).im = 0 := by
    have hinv : Tendsto (fun n => 1/((φ n : ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have first (m : ℕ) : Estimate 0 (z s) (u m s) := by
      have hq := (tendsto_const_nhds (x := (m : ℝ)+1)).mul hinv
      apply estimate_limit (a := fun n => u (φ n) s) (b := fun _ => u m s)
        (q := fun n => ((m : ℝ)+1)/((φ n : ℝ)+1)) _ (hz' s) tendsto_const_nhds
        (fun n => hp (φ n) m s)
      simpa [div_eq_mul_inv] using hq
    have last : Estimate 0 (z s) (z s) :=
      estimate_limit (q := fun _ : ℕ => 0) (a := fun _ : ℕ => z s)
        tendsto_const_nhds tendsto_const_nhds (hz' s) (fun n => first (φ n))
    simp only [Estimate,Complex.ofReal_zero,zero_mul,sub_zero,one_pow,one_mul,
      Complex.normSq_apply] at last
    nlinarith [sq_nonneg (z s).im]
  refine ⟨fun s => (z s).re,φ,hφ,?_,?_⟩
  · intro s
    exact ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp (hz' s))
      (fun n => hpos (φ n) s)
  · intro s
    have he : z s = ((z s).re : ℂ) := Complex.ext rfl (hreal s)
    simpa only [← he] using hz' s

/-- Positive real sampling points on a translated half-plane. -/
def level (n : ℕ) : ℝ := n+1

private theorem level_pos (n : ℕ) : 0 < level n := by unfold level; positivity

private theorem normalized_estimate {a b : ℂ} {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (h : Complex.normSq (a-b)*(x*t) ≤ (x-t)^2*a.re*b.re) :
    Estimate (t/x) (a/(x : ℂ)) (b/(t : ℂ)) := by
  have he : a/(x : ℂ) - ((t/x : ℝ) : ℂ)*(b/(t : ℂ)) = (a-b)/(x : ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hx.ne',Complex.ofReal_ne_zero.mpr ht.ne']
  rw [Estimate,he,Complex.normSq_div,Complex.normSq_ofReal,Complex.div_ofReal_re,
    Complex.div_ofReal_re]
  calc
    _ = (Complex.normSq (a-b)*(x*t))/(x^3*t) := by field_simp [hx.ne',ht.ne']
    _ ≤ ((x-t)^2*a.re*b.re)/(x^3*t) := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by field_simp [hx.ne',ht.ne']

/-- Holomorphic maps to the right half-plane have simultaneous nonnegative
real slopes on a common positive-real subsequence. -/
theorem holomorphic_ray_limit {S : Type*} [Fintype S] (F : S → ℂ → ℂ)
    (hd : ∀ s, DifferentiableOn ℂ (F s) HalfPlanePick.right)
    (hp : ∀ s, MapsTo (F s) HalfPlanePick.right HalfPlanePick.right) :
    ∃ (v : S → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ s, 0 ≤ v s) ∧
      ∀ s, Tendsto (fun n => F s (level (φ n))/(level (φ n) : ℂ)) atTop (𝓝 (v s : ℂ)) := by
  apply exists_real_subsequence (fun n s => F s (level n)/(level n : ℂ))
  · intro n s
    rw [Complex.div_ofReal_re]
    exact div_nonneg (le_of_lt (hp s (level_pos n))) (level_pos n).le
  · intro n m s
    exact normalized_estimate (level_pos n) (level_pos m)
      (HalfPlanePick.ray_estimate (F s) (hd s) (hp s) (level_pos n) (level_pos m))

private noncomputable def scaleFirst (A : ProductCone.Mat) (a : ℂ) : ProductCone.Mat :=
  Matrix.diagonal (fun i => if i = (0 : Fin 4) then a else 1) * A

private theorem scale_products (A : ProductCone.Mat) (a : ℂ) (s : ProductCone.Perm) :
    ProductCone.products (scaleFirst A a) s = a*ProductCone.products A s := by
  simp only [ProductCone.products,scaleFirst,Matrix.diagonal_mul,Finset.prod_mul_distrib]
  simp

/-- A single holomorphic branch of centered rank-two matching scores with
nonpositive real parts on a right half-plane cannot carry a strictly
positive normalized unitary mean to infinity. -/
theorem half_plane_mean_nonpositive (U : unitary (Matrix (Fin 4) (Fin 4) ℂ))
    (d : ProductCone.Perm → ℂ → ℂ) (p : ProductCone.Perm)
    (hd : ∀ s, DifferentiableOn ℂ (d s) HalfPlanePick.right)
    (hn : ∀ s z, z ∈ HalfPlanePick.right → (d s z).re ≤ 0)
    (hlift : ∀ n : ℕ, ∃ A : ProductCone.Mat, A.rank ≤ 2 ∧
      ∀ s, ProductCone.products A s - ProductCone.products A p = d s (level n))
    (m : ℝ) (hm : Tendsto (fun n => ∑ s, weight U s * (d s (level n)).re / level n)
      atTop (𝓝 m)) : m ≤ 0 := by
  let F s z := 1-d s z
  have hF (s) : DifferentiableOn ℂ (F s) HalfPlanePick.right := (hd s).const_sub _
  have hp (s) : MapsTo (F s) HalfPlanePick.right HalfPlanePick.right := by
    intro z hz
    change 0 < (1-d s z).re
    simp only [Complex.sub_re,Complex.one_re]
    linarith [hn s z hz]
  obtain ⟨v,φ,hφ,hv,hlim⟩ := holomorphic_ray_limit F hF hp
  have hr : Tendsto (fun n => 1/(level (φ n) : ℂ)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    simpa [level,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp h
  have hnorm (s) : Tendsto (fun n => d s (level (φ n))/(level (φ n) : ℂ)) atTop
      (𝓝 ((-v s : ℝ) : ℂ)) := by
    simpa only [F,← sub_div,sub_sub_cancel,zero_sub,Complex.ofReal_neg]
      using hr.sub (hlim s)
  choose A hA he using hlift
  let B n := scaleFirst (A (φ n)) (level (φ n) : ℂ)⁻¹
  have hB n : (B n).rank ≤ 2 := (Matrix.rank_mul_le_right _ _).trans (hA _)
  have hcenter (s) : Tendsto (fun n => ProductCone.products (B n) s - ProductCone.products (B n) p)
      atTop (𝓝 ((-v s : ℝ) : ℂ)) := by
    simpa only [B,scale_products,← mul_sub,he,div_eq_inv_mul] using hnorm s
  have hnonpos := CompactRealMatchingSupport.centered_limit_nonpositive U B hB p (fun s => -v s)
    (fun s => neg_nonpos.mpr (hv s)) hcenter
  have hmean : Tendsto (fun n => ∑ s, weight U s * (d s (level (φ n))).re / level (φ n))
      atTop (𝓝 (∑ s, weight U s * (-v s))) := by
    apply tendsto_finsetSum
    intro s _
    have h := tendsto_const_nhds (x := weight U s) |>.mul
      (Complex.continuous_re.continuousAt.tendsto.comp (hnorm s))
    simpa only [Function.comp_def,Complex.div_ofReal_re,Complex.ofReal_re,mul_div_assoc] using h
  exact (tendsto_nhds_unique (hm.comp hφ.tendsto_atTop) hmean).le.trans hnonpos

end OMA.MDO4.HalfPlaneLimit
