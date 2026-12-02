import Mathlib

/-!
# Algebraic steps in the real orthogonal reduction

Three independent pairs of traceless real symmetric perturbations of order
three have a nonzero combination with sum zero. This excludes an extreme
triple of effects when each effect admits two such directions. The common
normal and scalar norm identities verify steps of the two-point construction.
-/

namespace OMA.MDO4.RealReduction

open scoped BigOperators Matrix

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

private def selected : Fin 5 → Fin 3 × Fin 3 := ![(0, 0), (1, 1), (0, 1), (0, 2), (1, 2)]

private def fiveCoords : Mat →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun M i := M (selected i).1 (selected i).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem eq_zero_of_five (M : Mat) (hM : M.IsSymm) (htr : M.trace = 0)
    (h : fiveCoords M = 0) : M = 0 := by
  have h00 : M 0 0 = 0 := congrFun h 0
  have h11 : M 1 1 = 0 := congrFun h 1
  have h01 : M 0 1 = 0 := congrFun h 2
  have h02 : M 0 2 = 0 := congrFun h 3
  have h12 : M 1 2 = 0 := congrFun h 4
  have h22 : M 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three, h00, h11] using htr
  have h10 : M 1 0 = 0 := (hM.apply 0 1).trans h01
  have h20 : M 2 0 = 0 := (hM.apply 0 2).trans h02
  have h21 : M 2 1 = 0 := (hM.apply 1 2).trans h12
  ext i j
  fin_cases i <;> fin_cases j <;>
    first | exact h00 | exact h01 | exact h02 | exact h10 | exact h11 | exact h12 | exact h20 | exact h21 | exact h22

private def sumEffects (S T : Fin 3 → Mat) : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] Mat where
  toFun c := ∑ i, (c.1 i • S i + c.2 i • T i)
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (x.1 i + y.1 i) • S i + (x.2 i + y.2 i) • T i = _
    rw [add_smul, add_smul]
    abel
  map_smul' c x := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (c * x.1 i) • S i + (c * x.2 i) • T i = _
    rw [smul_add, mul_smul, mul_smul]
    rfl

/-- The dimension argument for the symmetric trace-zero effect perturbations. -/
theorem exists_zero_sum (S T : Fin 3 → Mat)
    (hS : ∀ i, (S i).IsSymm ∧ (S i).trace = 0)
    (hT : ∀ i, (T i).IsSymm ∧ (T i).trace = 0) :
    ∃ c : (Fin 3 → ℝ) × (Fin 3 → ℝ), c ≠ 0 ∧
      ∑ i, (c.1 i • S i + c.2 i • T i) = 0 := by
  let F := fiveCoords.comp (sumEffects S T)
  have hn : ¬ Function.Injective F := by
    intro h
    have hd := LinearMap.finrank_le_finrank_of_injective h
    norm_num [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at hd
  have hker : F.ker ≠ ⊥ := fun h => hn (LinearMap.ker_eq_bot.mp h)
  obtain ⟨c, hc, hcz⟩ := (Submodule.ne_bot_iff F.ker).mp hker
  refine ⟨c, hcz, ?_⟩
  change sumEffects S T c = 0
  apply eq_zero_of_five
  · change (∑ i, (c.1 i • S i + c.2 i • T i)).IsSymm
    have h (i : Fin 3) : (c.1 i • S i + c.2 i • T i).IsSymm :=
      ((hS i).1.smul _).add ((hT i).1.smul _)
    rw [Fin.sum_univ_three]
    exact ((h 0).add (h 1)).add (h 2)
  · change (∑ i, (c.1 i • S i + c.2 i • T i)).trace = 0
    simp [Matrix.trace_sum, Matrix.trace_add, Matrix.trace_smul, fun i => (hS i).2,
      fun i => (hT i).2]
  · exact hc

/-- The feasible set of the real three-effect semidefinite program. -/
def effects : Set (Fin 3 → Mat) :=
  {E | (∀ i, (E i).PosSemidef ∧ (E i).trace = 1) ∧ ∑ i, E i = 1}

/-- An effect triple with two independent, two-sided perturbation directions
per effect cannot be an extreme point of the three-effect program. -/
theorem not_extreme_of_two_directions (E S T : Fin 3 → Mat)
    (he : E ∈ effects)
    (hS : ∀ i, (S i).IsSymm ∧ (S i).trace = 0)
    (hT : ∀ i, (T i).IsSymm ∧ (T i).trace = 0)
    (hind : ∀ i (a b : ℝ), a • S i + b • T i = 0 → a = 0 ∧ b = 0)
    (hlocal : ∀ i (a b : ℝ), ∃ t > 0, ∀ r : ℝ, |r| ≤ t →
      (E i + r • (a • S i + b • T i)).PosSemidef) :
    E ∉ effects.extremePoints ℝ := by
  obtain ⟨c, hc, hsum⟩ := exists_zero_sum S T hS hT
  let D (i : Fin 3) := c.1 i • S i + c.2 i • T i
  have hD : D ≠ 0 := by
    intro hd
    have h (i : Fin 3) := hind i _ _ (congrFun hd i)
    exact hc (Prod.ext (funext fun i => (h i).1) (funext fun i => (h i).2))
  choose t ht hpsd using fun i => hlocal i (c.1 i) (c.2 i)
  let r := min (t 0) (min (t 1) (t 2))
  have hr : 0 < r := lt_min (ht 0) (lt_min (ht 1) (ht 2))
  have hrt (i : Fin 3) : r ≤ t i := by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hmem (a : ℝ) (ha : |a| ≤ r) : E + a • D ∈ effects := by
    refine ⟨fun i => ⟨hpsd i a (ha.trans (hrt i)), ?_⟩, ?_⟩
    · change (E i + a • D i).trace = 1
      simp [D, Matrix.trace_add, Matrix.trace_smul, (he.1 i).2, (hS i).2, (hT i).2]
    · simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum, he.2]
      rw [show ∑ i, D i = 0 from hsum, smul_zero, add_zero]
  have habs : |r| ≤ r := (abs_of_nonneg hr.le).le
  have hp := hmem r habs
  have hm := hmem (-r) (by rw [abs_neg]; exact habs)
  have hsegment : E ∈ openSegment ℝ (E + r • D) (E + (-r) • D) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  intro hE
  have heq := hE.2 hp hm hsegment
  have hzero : r • D = 0 := add_left_cancel (heq.trans (add_zero E).symm)
  exact (smul_eq_zero.mp hzero).elim hr.ne' hD

/-- Three real vectors of order three whose sum is zero have a common normal. -/
theorem exists_common_normal_of_sum_zero (n : Fin 3 → Fin 3 → ℝ)
    (h : ∑ i, n i = 0) : ∃ t : Fin 3 → ℝ, t ≠ 0 ∧ ∀ i, t ⬝ᵥ n i = 0 := by
  let F : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun t => (t ⬝ᵥ n 0, t ⬝ᵥ n 1)
      map_add' := fun x y => Prod.ext (add_dotProduct x y _) (add_dotProduct x y _)
      map_smul' := fun c x => Prod.ext (smul_dotProduct c x _) (smul_dotProduct c x _) }
  have hn : ¬ Function.Injective F := by
    intro hi
    have hd := LinearMap.finrank_le_finrank_of_injective hi
    norm_num [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at hd
  have hker : F.ker ≠ ⊥ := fun he => hn (LinearMap.ker_eq_bot.mp he)
  obtain ⟨t, ht, htne⟩ := (Submodule.ne_bot_iff F.ker).mp hker
  change (t ⬝ᵥ n 0, t ⬝ᵥ n 1) = (0, 0) at ht
  have ht0 : t ⬝ᵥ n 0 = 0 := congrArg Prod.fst ht
  have ht1 : t ⬝ᵥ n 1 = 0 := congrArg Prod.snd ht
  have ht2 : t ⬝ᵥ n 2 = 0 := by
    have hs : t ⬝ᵥ (n 0 + n 1 + n 2) = 0 := by rw [← Fin.sum_univ_three, h, dotProduct_zero]
    simpa only [dotProduct_add, ht0, ht1, zero_add] using hs
  refine ⟨t, htne, fun i => ?_⟩
  fin_cases i <;> first | exact ht0 | exact ht1 | exact ht2

/-- The imaginary parts of column orthogonality sum the row normals to zero. -/
theorem sum_unitary_row_normals (V : unitary (Matrix (Fin 3) (Fin 3) ℂ)) :
    ∑ i, (fun j => (V.val i j).re) ⨯₃ (fun j => (V.val i j).im) = 0 := by
  have h (j k : Fin 3) :
      ∑ i, ((V.val i j).re * (V.val i k).im - (V.val i j).im * (V.val i k).re) = 0 := by
    have hu := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M j k).im)
      (Unitary.coe_star_mul_self V)
    change (∑ i, star (V.val i j) * V.val i k).im = ((1 : Matrix _ _ ℂ) j k).im at hu
    simpa [Complex.im_sum, Complex.mul_im, Complex.star_def, Matrix.one_apply, apply_ite Complex.im,
      neg_mul, add_comm, sub_eq_add_neg] using hu
  funext k
  fin_cases k
  · simpa [cross_apply, Pi.zero_apply, Pi.add_apply, Finset.sum_apply, mul_comm] using h 1 2
  · simpa [cross_apply, Pi.zero_apply, Pi.add_apply, Finset.sum_apply, mul_comm] using h 2 0
  · simpa [cross_apply, Pi.zero_apply, Pi.add_apply, Finset.sum_apply, mul_comm] using h 0 1

/-- In the two-point construction, both endpoint minors are real. -/
theorem normSq_two_real_endpoints (u : ℂ) (hu : Complex.normSq u = 1) (a b : ℝ) :
    Complex.normSq (((1 + u) / 2) * a + ((1 - u) / 2) * b) =
      Complex.normSq ((1 + u) / 2) * a ^ 2 + Complex.normSq ((1 - u) / 2) * b ^ 2 := by
  norm_num [Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] at hu ⊢
  linear_combination (-a * b / 2) * hu

/-- The two weights in the rank-one phase decomposition sum to one. -/
theorem normSq_two_weights_sum (u : ℂ) (hu : Complex.normSq u = 1) :
    Complex.normSq ((1 + u) / 2) + Complex.normSq ((1 - u) / 2) = 1 := by
  norm_num [Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im] at hu ⊢
  linear_combination (1 / 2) * hu

/-- The normalized retained determinant is affine in the diagonal functions
of the compression and its adjugate, with coefficients determined by `t`. -/
theorem retained_det_expand (C : Matrix (Fin 3) (Fin 3) ℂ) (t : ℂ) :
    (Matrix.diagonal ![0, 1, t] + C).det =
      C.det + C.adjugate 1 1 + t * (C 0 0 + C.adjugate 2 2) := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  simp [Matrix.det_fin_three, Matrix.updateRow, Function.update]
  ring

end OMA.MDO4.RealReduction
