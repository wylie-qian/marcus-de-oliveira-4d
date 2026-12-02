import MDO4.SpectralEliminant
import MDO4.SpectralRootOrder
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Localization.FractionRing

/-! A transverse determinant coefficient checks the tangent quadratic form
on the kernel of the matching Hessian. -/

namespace OMA.MDO4.SpectralTangent

open Matrix Polynomial SpectralMatching SpectralCubic
open scoped BigOperators Matrix Polynomial Topology

private abbrev Vec := Fin 14 → ℝ
private abbrev Match := Matrix (Fin 4) (Fin 4) ℂ

/-- The imaginary part of a matching lift is isotropic for a tangent to the cubic. -/
theorem imaginary_tangent_zero {x : ℝ → Vec} {d : Vec} {t : ℝ}
    (hx : HasDerivAt x d t) (hc : (fun s => cubic (x s)) =ᶠ[𝓝 t] fun _ => 0)
    (z : Fin 14 → ℂ) (hreal : (fun i => (z i).re) = x t) (hq : hessian z *ᵥ z = 0) :
    let y := fun i => (z i).im
    hessian (x t) *ᵥ y = 0 ∧ polar y d y = 0 := by
  let y := fun i => (z i).im
  have he := real_imag_quadrics z hq
  change (hessian (fun i => (z i).re) *ᵥ y = 0) ∧
    hessian (fun i => (z i).re) *ᵥ (fun i => (z i).re) = hessian y *ᵥ y at he
  rw [hreal] at he
  have h := ((hasDerivAt_cubic hx).congr_of_eventuallyEq hc.symm).unique
    (hasDerivAt_const t (0 : ℝ))
  refine ⟨he.1, ?_⟩
  rw [← polar_eq_of_quadrics (x t) y he.2]
  linarith only [h]

/-- A cubic curve with an anisotropic tangent on the Hessian kernel excludes every
complex rank-at-most-two matrix with the prescribed real score. -/
theorem no_rank_two_of_cubic_curve {x : ℝ → Vec} {d : Vec} {t : ℝ}
    (hx : HasDerivAt x d t) (hc : (fun s => cubic (x s)) =ᶠ[𝓝 t] fun _ => 0)
    (hk : quadratic (x t) ≠ 0)
    (hdef : ∀ y : Vec, hessian (x t) *ᵥ y = 0 → polar y d y = 0 → y = 0)
    (A : Match) (hr : A.rank ≤ 2) : (fun i => (coordinates A i).re) ≠ x t := by
  intro he
  exact no_matching_lift_of_cubic_curve hx hc hk hdef
    ⟨coordinates A, he, hessian_coordinates_of_rank_le_two A hr⟩

/-- A real symmetric two-dimensional form of positive determinant has trivial zero set. -/
theorem eq_zero_of_det_pos_two {A : Matrix (Fin 2) (Fin 2) ℝ} (hs : A.IsSymm)
    (hd : 0 < A.det) {u : Fin 2 → ℝ} (hu : u ⬝ᵥ (A *ᵥ u) = 0) : u = 0 := by
  have hsym : A 1 0 = A 0 1 := congrFun (congrFun hs 0) 1
  have hdet : A.det = A 0 0 * A 1 1 - (A 0 1)^2 := by
    rw [Matrix.det_fin_two, hsym]
    ring
  have hq : A 0 0 * (u ⬝ᵥ (A *ᵥ u)) =
      (A 0 0 * u 0 + A 0 1 * u 1)^2 + A.det * (u 1)^2 := by
    rw [hdet]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsym]
    ring
  rw [hu, mul_zero] at hq
  have h1 : u 1 = 0 := by
    by_contra hn
    have hp := mul_pos hd (sq_pos_of_ne_zero hn)
    exact (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hp)) hq.symm
  have ha : A 0 0 ≠ 0 := by
    intro he
    rw [hdet, he, zero_mul, zero_sub] at hd
    linarith [sq_nonneg (A 0 1)]
  have h0 : u 0 = 0 := by
    have he : (A 0 0 * u 0)^2 = 0 := by simpa [h1] using hq.symm
    rw [pow_two, mul_eq_zero, or_self] at he
    exact (mul_eq_zero.mp he).resolve_left ha
  funext i
  fin_cases i <;> assumption

section PolynomialMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev Block := Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2)

/-- The entrywise coefficient matrix of a matrix polynomial. -/
def coefficient {m n : Type*} (A : Matrix m n ℝ[X]) (k : ℕ) : Matrix m n ℝ :=
  A.map (fun p => p.coeff k)

private theorem determinant_coefficient_of_split_zero (A : Block (ι := ι) ℝ[X])
    (B : Matrix ι ι ℝ) (hA : A.map (evalRingHom 0) = fromBlocks B 0 0 0) :
    A.det.coeff 2 = B.det * (coefficient A 1).toBlocks₂₂.det := by
  let D : ι ⊕ Fin 2 → ℝ[X] := Sum.elim (fun _ => 1) (fun _ => X)
  let V : Block (ι := ι) ℝ[X] := Matrix.of (fun i j => match j with
    | .inl _ => A i j
    | .inr _ => (A i j).divX)
  have hv : A = V * diagonal D := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal]
    cases j with
    | inl j => simp [V, D]
    | inr j =>
      have hz := congrArg (fun M : Block (ι := ι) ℝ => M i (Sum.inr j)) hA
      have he : (A i (Sum.inr j)).coeff 0 = 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        cases i <;> simpa using hz
      change A i (Sum.inr j) = (A i (Sum.inr j)).divX * X
      simpa [he] using (Polynomial.divX_mul_X_add (A i (Sum.inr j))).symm
  have hd : (diagonal D).det = (X : ℝ[X])^2 := by
    rw [Matrix.det_diagonal, Fintype.prod_sum_type]
    simp [D]
  have hz : V.map (evalRingHom 0) =
      fromBlocks B (coefficient A 1).toBlocks₁₂ 0 (coefficient A 1).toBlocks₂₂ := by
    apply Matrix.ext
    intro i j
    cases j with
    | inl j =>
      have hj := congrArg (fun M : Block (ι := ι) ℝ => M i (Sum.inl j)) hA
      cases i <;> simpa [V] using hj
    | inr j =>
      cases i <;>
        simp [V, coefficient, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂,
          ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX]
  have hdet : A.det = (X : ℝ[X])^2 * V.det := by
    conv_lhs => rw [hv, Matrix.det_mul, hd, mul_comm]
  rw [hdet, Polynomial.coeff_X_pow_mul']
  simp only [le_refl, if_true, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
  change evalRingHom 0 V.det = _
  rw [RingHom.map_det]
  change (V.map (evalRingHom 0)).det = _
  rw [hz, Matrix.det_fromBlocks_zero₂₁]

private theorem anisotropic_of_split_zero (A : Block (ι := ι) ℝ[X])
    (B : Matrix ι ι ℝ) (hA : A.map (evalRingHom 0) = fromBlocks B 0 0 0)
    (hs : (coefficient A 1).IsSymm) (hB : B.det < 0) (hdet : A.det.coeff 2 < 0)
    {v : ι ⊕ Fin 2 → ℝ} (hv : A.map (evalRingHom 0) *ᵥ v = 0)
    (hq : v ⬝ᵥ (coefficient A 1 *ᵥ v) = 0) : v = 0 := by
  have hpos : 0 < (coefficient A 1).toBlocks₂₂.det := by
    rw [determinant_coefficient_of_split_zero A B hA] at hdet
    exact ((mul_neg_iff.mp hdet).resolve_left (fun h => hB.not_gt h.1)).2
  let vL := v ∘ Sum.inl
  let vR := v ∘ Sum.inr
  have hvsplit : Sum.elim vL vR = v := Sum.elim_comp_inl_inr _
  have hvL : vL = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero hB.ne
    rw [hA, ← hvsplit, Matrix.fromBlocks_mulVec] at hv
    funext i
    simpa using congrFun hv (Sum.inl i)
  have hvR : vR = 0 := by
    apply eq_zero_of_det_pos_two (hs.submatrix Sum.inr) hpos
    rw [← hvsplit, hvL, ← Matrix.fromBlocks_toBlocks (coefficient A 1), Matrix.fromBlocks_mulVec,
      sumElim_dotProduct_sumElim] at hq
    simpa [Matrix.toBlocks₂₂] using hq
  rw [← hvsplit, hvL, hvR]
  funext i
  cases i <;> rfl

private theorem lower_block_eq_zero (B : Matrix ι ι ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (hr : (fromBlocks B 0 0 D).rank = Fintype.card ι) : D = 0 := by
  apply Matrix.ext
  intro i j
  change D i j = 0
  by_contra h
  let select (k : Fin 2) : ι ⊕ Unit → ι ⊕ Fin 2 := Sum.elim Sum.inl (fun _ => Sum.inr k)
  let M := fromBlocks B 0 0 D
  have hM : M.submatrix (select i) (select j) =
      fromBlocks B 0 0 (Matrix.of (fun _ _ : Unit => D i j)) := by
    apply Matrix.ext
    intro x y
    cases x <;> cases y <;> rfl
  have hdet : (M.submatrix (select i) (select j)).det ≠ 0 := by
    rw [hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique (Matrix.of (fun _ _ : Unit => D i j))]
    exact mul_ne_zero hB h
  have hr' := Matrix.rank_submatrix_le M (select i) (select j)
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_sum, Fintype.card_unit] at hr'
  change _ ≤ (fromBlocks B 0 0 D).rank at hr'
  omega

private theorem constant_congruence (M : Block (ι := ι) ℝ) (hs : M.IsSymm)
    (hB : M.toBlocks₁₁.det ≠ 0) (hr : M.rank = Fintype.card ι) :
    ∃ T : Block (ι := ι) ℝ, T.det = 1 ∧ Tᵀ * M * T = fromBlocks M.toBlocks₁₁ 0 0 0 := by
  let B := M.toBlocks₁₁
  let L := B⁻¹ * M.toBlocks₁₂
  let T : Block (ι := ι) ℝ := fromBlocks 1 (-L) 0 1
  let D := M.toBlocks₂₂ - M.toBlocks₂₁ * L
  have ht : T.det = 1 := by simp [T]
  have hb : B * L = M.toBlocks₁₂ := Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hB)
  have hbs : Bᵀ = B := hs.submatrix Sum.inl
  have hcross : M.toBlocks₁₂ᵀ = M.toBlocks₂₁ := by
    apply Matrix.ext
    intro i j
    exact congrFun₂ hs (Sum.inr i) (Sum.inl j)
  have hl : Lᵀ * B = M.toBlocks₂₁ := by
    rw [← hbs, ← Matrix.transpose_mul, hb, hcross]
  have hMT : M * T = fromBlocks B 0 M.toBlocks₂₁ D := by
    dsimp only [T]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, Matrix.fromBlocks_multiply]
    simp only [B, D, Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_neg, hb,
      add_neg_cancel, sub_eq_add_neg, add_comm]
  have hTMT : Tᵀ * M * T = fromBlocks B 0 0 D := by
    rw [Matrix.mul_assoc, hMT]
    dsimp only [T]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_neg, Matrix.one_mul,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, hl, neg_add_cancel]
  have ht' : Tᵀ.det ≠ 0 := by simp [Matrix.det_transpose, ht]
  have hr' : (fromBlocks B 0 0 D).rank = Fintype.card ι := by
    rw [← hTMT, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ (by simp [ht] : T.det ≠ 0),
      Matrix.rank_mul_eq_right_of_det_ne_zero _ _ ht', hr]
  have hd := lower_block_eq_zero B D hB hr'
  exact ⟨T, ht, hTMT.trans (by rw [hd])⟩

omit [DecidableEq ι] in
private theorem coefficient_const_mul (T : Block (ι := ι) ℝ) (A : Block (ι := ι) ℝ[X]) (k : ℕ) :
    coefficient ((T.map C) * A) k = T * coefficient A k := by
  apply Matrix.ext
  intro i j
  simp only [coefficient, Matrix.map_apply, Matrix.mul_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul]

omit [DecidableEq ι] in
private theorem coefficient_mul_const (A : Block (ι := ι) ℝ[X]) (T : Block (ι := ι) ℝ) (k : ℕ) :
    coefficient (A * T.map C) k = coefficient A k * T := by
  apply Matrix.ext
  intro i j
  simp only [coefficient, Matrix.map_apply, Matrix.mul_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_mul_C]

/-- At a corank-two root, same-sign nonzero principal and determinant coefficients make the
tangent form anisotropic on the kernel. This is the branch with both signs negative. -/
theorem anisotropic_of_negative_principal (A : Block (ι := ι) ℝ[X])
    (h₀ : (A.map (evalRingHom 0)).IsSymm) (h₁ : (coefficient A 1).IsSymm)
    (hr : (A.map (evalRingHom 0)).rank = Fintype.card ι)
    (hminor : (A.map (evalRingHom 0)).toBlocks₁₁.det < 0) (hdet : A.det.coeff 2 < 0)
    {v : ι ⊕ Fin 2 → ℝ} (hv : A.map (evalRingHom 0) *ᵥ v = 0)
    (hq : v ⬝ᵥ (coefficient A 1 *ᵥ v) = 0) : v = 0 := by
  let M := A.map (evalRingHom 0)
  obtain ⟨T, ht, hT⟩ := constant_congruence M h₀ hminor.ne hr
  let P := (Tᵀ.map C) * A * (T.map C)
  have hconst (N : Block (ι := ι) ℝ) : (N.map C).map (evalRingHom 0) = N := by
    apply Matrix.ext
    intro i j
    simp
  have hP0 : P.map (evalRingHom 0) = fromBlocks M.toBlocks₁₁ 0 0 0 := by
    dsimp only [P]
    rw [Matrix.map_mul, Matrix.map_mul, hconst, hconst]
    exact hT
  have hP1 : coefficient P 1 = Tᵀ * coefficient A 1 * T := by
    dsimp only [P]
    rw [coefficient_mul_const, coefficient_const_mul]
  have hs : (coefficient P 1).IsSymm := by
    change (coefficient P 1)ᵀ = coefficient P 1
    rw [hP1, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h₁,
      Matrix.mul_assoc]
  have hC (N : Block (ι := ι) ℝ) : (N.map C).det = C N.det := (RingHom.map_det C N).symm
  have hPdet : P.det = A.det := by
    simp only [P, Matrix.det_mul, hC, Matrix.det_transpose, ht, map_one, one_mul, mul_one]
  let w := T⁻¹ *ᵥ v
  have hw : T *ᵥ w = v := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T (by simp [ht]), Matrix.one_mulVec]
  have hker : P.map (evalRingHom 0) *ᵥ w = 0 := by
    rw [hP0, ← hT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw]
    exact congrArg (Tᵀ *ᵥ ·) hv |>.trans (Matrix.mulVec_zero _)
  have hquad : w ⬝ᵥ (coefficient P 1 *ᵥ w) = 0 := by
    rw [hP1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw,
      Matrix.dotProduct_transpose_mulVec, hw, dotProduct_comm, hq]
  have hz := anisotropic_of_split_zero P M.toBlocks₁₁ hP0 hs hminor
    (by rw [hPdet]; exact hdet) hker hquad
  rw [hz, Matrix.mulVec_zero] at hw
  exact hw.symm

end PolynomialMatrix

private theorem polynomial_derivative_at_zero (p : ℝ[X]) :
    HasDerivAt (fun t => p.eval t) (p.coeff 1) 0 := by
  simpa only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
    Nat.cast_zero, zero_add, Nat.cast_one, mul_one] using p.hasDerivAt 0

private theorem scores_derivative_at_zero (g : Fin 14 → ℝ[X]) :
    HasDerivAt (fun t : ℝ => evalRingHom t ∘ g) (fun i => (g i).coeff 1) 0 := by
  apply hasDerivAt_pi.mpr
  exact fun i => polynomial_derivative_at_zero (g i)

private theorem hessian_coefficient_one (g : Fin 14 → ℝ[X]) :
    coefficient (hessian g) 1 = hessian (fun i => (g i).coeff 1) := by
  apply Matrix.ext
  intro i j
  let L : Vec →ₗ[ℝ] ℝ := {
    toFun := fun v => hessian v i j
    map_add' := by intro v w; simp [hessian_add]
    map_smul' := by intro a v; simp [hessian_smul] }
  have hd := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (scores_derivative_at_zero g)
  change HasDerivAt (fun t : ℝ => hessian (evalRingHom t ∘ g) i j)
    (hessian (fun i => (g i).coeff 1) i j) 0 at hd
  have he : (fun t : ℝ => hessian (evalRingHom t ∘ g) i j) = fun t => (hessian g i j).eval t := by
    funext t
    exact (congrFun₂ (SpectralEliminant.map_hessian (evalRingHom t) g) i j).symm
  rw [he] at hd
  exact (polynomial_derivative_at_zero (hessian g i j)).unique hd

/-- A polynomial curve on the cubic excludes a lift at a corank-two root when a principal
minor of size twelve and the quadratic coefficient of the determinant are both negative. -/
theorem no_matching_lift_of_polynomial_tangent (g : Fin 14 → ℝ[X])
    (e : Fin 12 ⊕ Fin 2 ≃ Fin 14) (hc : cubic g = 0)
    (hr : (hessian (evalRingHom 0 ∘ g)).rank = 12)
    (hminor : ((hessian (evalRingHom 0 ∘ g)).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det < 0)
    (hdet : (hessian g).det.coeff 2 < 0) (hk : quadratic (evalRingHom 0 ∘ g) ≠ 0) :
    ¬ ∃ z : Fin 14 → ℂ, (fun i => (z i).re) = evalRingHom 0 ∘ g ∧ hessian z *ᵥ z = 0 := by
  let x (t : ℝ) := evalRingHom t ∘ g
  let d := fun i => (g i).coeff 1
  have hx : HasDerivAt x d 0 := scores_derivative_at_zero g
  have he : ∀ t, cubic (x t) = 0 := by
    intro t
    have hm : evalRingHom t (cubic g) = cubic (x t) := SpectralEliminant.map_polar _ _ _ _
    rw [hc, map_zero] at hm
    exact hm.symm
  apply no_matching_lift_of_cubic_curve hx
    (Filter.Eventually.of_forall he) hk
  intro y hy hq
  let P := (hessian g).submatrix e e
  have hp₀ : P.map (evalRingHom 0) = (hessian (x 0)).submatrix e e := by
    dsimp only [P]
    rw [← Matrix.submatrix_map, SpectralEliminant.map_hessian]
  have hp₁ : coefficient P 1 = (hessian d).submatrix e e := by
    change (coefficient (hessian g) 1).submatrix e e = _
    rw [hessian_coefficient_one]
  have hp₀s : (P.map (evalRingHom 0)).IsSymm := by
    rw [hp₀]
    exact (show (hessian (x 0)).IsSymm from hessian_transpose _).submatrix e
  have hp₁s : (coefficient P 1).IsSymm := by
    rw [hp₁]
    exact (show (hessian d).IsSymm from hessian_transpose _).submatrix e
  have hpᵣ : (P.map (evalRingHom 0)).rank = Fintype.card (Fin 12) := by
    rw [hp₀, Matrix.rank_submatrix, Fintype.card_fin]
    exact hr
  have hpₘ : (P.map (evalRingHom 0)).toBlocks₁₁.det < 0 := by
    rw [hp₀]
    exact hminor
  have hpdet : P.det.coeff 2 < 0 := by
    simpa only [P, Matrix.det_submatrix_equiv_self] using hdet
  have hcomp : (y ∘ e) ∘ e.symm = y := by
    funext i
    simp
  have ht₀ : P.map (evalRingHom 0) *ᵥ (y ∘ e) = 0 := by
    rw [hp₀, Matrix.submatrix_mulVec_equiv, hcomp, hy]
    rfl
  have ht₁ : (y ∘ e) ⬝ᵥ (coefficient P 1 *ᵥ (y ∘ e)) = 0 := by
    rw [hp₁, Matrix.submatrix_mulVec_equiv, hcomp, comp_equiv_dotProduct_comp_equiv]
    exact hq
  have hz := anisotropic_of_negative_principal P hp₀s hp₁s hpᵣ hpₘ hpdet ht₀ ht₁
  funext i
  simpa only [Function.comp_apply, Equiv.apply_symm_apply, Pi.zero_apply] using
    congrFun hz (e.symm i)

/-- A simple root of the squared polynomial gives the sign of the quadratic coefficient. -/
theorem quadratic_coefficient_of_negative_square (q r : ℝ[X])
    (hq : q.coeff 0 = 0) (h'q : q.coeff 1 ≠ 0) (hr : r.coeff 0 < 0) :
    (q ^ 2 * r).coeff 2 < 0 := by
  obtain ⟨p, hp⟩ := Polynomial.X_dvd_iff.mpr hq
  have hp0 : p.coeff 0 ≠ 0 := by
    rw [hp, Polynomial.coeff_X_mul] at h'q
    exact h'q
  rw [hp, mul_pow, mul_assoc, Polynomial.coeff_X_pow_mul', if_pos (by decide : 2 ≤ 2)]
  simpa only [Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
    Polynomial.eval_pow] using mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hp0) hr

private theorem quadratic_scale {R : Type*} [CommRing R] (a : R) (x : Fin 14 → R) :
    quadratic (a • x) = a^2 * quadratic x := by
  simp only [quadratic, polar, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private theorem cubic_scale {R : Type*} [CommRing R] (a : R) (x : Fin 14 → R) :
    cubic (a • x) = a^3 * cubic x := by
  simp only [cubic, polar, hessian_smul, smul_mulVec, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

private theorem quadratic_shift (m : ℝ) (x : Vec) : quadratic (m • ones - x) = quadratic x := by
  have hz : ones ⬝ᵥ (hessian ones *ᵥ x) = 0 := by
    change polar ones ones x = 0
    rw [polar_exchange_outer]
    simp [polar, hessian_ones_mulVec_ones]
  unfold quadratic polar
  rw [mulVec_sub, mulVec_smul, hessian_ones_mulVec_ones, smul_zero, zero_sub,
    sub_dotProduct, smul_dotProduct, dotProduct_neg, hz]
  simp

private theorem map_quadratic {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : Fin 14 → R) : f (quadratic g) = quadratic (f ∘ g) := by
  have he : f ∘ (ones : Fin 14 → R) = (ones : Fin 14 → S) := by
    funext i
    simp [ones]
  rw [quadratic, SpectralEliminant.map_polar, he]
  rfl

/-- The matching score at the cubic height determined by a nonzero quadratic invariant. -/
noncomputable def heightScore {F : Type*} [Field F] (g : Fin 14 → F) : Fin 14 → F :=
  (cubic g / (3 * quadratic g)) • ones - g

private theorem map_cleared_score {R F : Type*} [CommRing R] [Field F] [CharZero F]
    (f : R →+* F) (g : Fin 14 → R) (hK : quadratic (f ∘ g) ≠ 0) :
    f ∘ (cubic g • ones - (3 * quadratic g) • g) =
      (3 * quadratic (f ∘ g)) • heightScore (f ∘ g) := by
  have hc : f (cubic g) = cubic (f ∘ g) := SpectralEliminant.map_polar _ _ _ _
  funext i
  simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one,
    map_sub, map_mul, map_ofNat, map_quadratic, hc, heightScore]
  field_simp

/-- The cleared-height determinant agrees with the denominator-free eliminant in every
characteristic-zero integral domain. -/
theorem cleared_determinant_eq_eliminant {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (g : Fin 14 → R) :
    (27 : R) * (hessian (cubic g • ones - (3 * quadratic g) • g)).det =
      (3 : R)^14 * (quadratic g)^12 * SpectralEliminant.eliminant g := by
  by_cases hK : quadratic g = 0
  · have hz : (hessian (ones : Fin 14 → R)).det = 0 := by
      by_contra hb
      have hv := Matrix.eq_zero_of_mulVec_eq_zero hb hessian_ones_mulVec_ones
      have he := congrFun hv 0
      change (1 : R) = 0 at he
      exact one_ne_zero he
    simp [hK, hessian_smul, hz]
  · let F := FractionRing R
    let f : R →+* F := algebraMap R F
    let v := f ∘ g
    let M := hessian (cubic g • ones - (3 * quadratic g) • g)
    have hf : Function.Injective f := IsFractionRing.injective R F
    have hv : quadratic v ≠ 0 := by
      change quadratic (f ∘ g) ≠ 0
      rw [← map_quadratic]
      exact fun hz => hK (hf (hz.trans (map_zero f).symm))
    have hm := RingHom.map_det f M
    change f M.det = (M.map f).det at hm
    dsimp only [M] at hm
    rw [SpectralEliminant.map_hessian, map_cleared_score f g hv, hessian_smul,
      Matrix.det_smul, Fintype.card_fin] at hm
    have he := SpectralEliminant.eliminant_eq_scaled_det v hv
    change SpectralEliminant.eliminant v =
      27 * (quadratic v)^2 * (hessian (heightScore v)).det at he
    apply hf
    simp only [map_mul, map_pow, map_ofNat, hm, map_quadratic, SpectralEliminant.map_eliminant]
    rw [show f ∘ g = v from rfl, he]
    ring

/-- A square certificate for the eliminant determines the determinant of the cleared Hessian. -/
theorem determinant_of_eliminant_square {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (g : Fin 14 → R) (q : R) (he : SpectralEliminant.eliminant g = -(27 : R) * q^2) :
    (hessian (cubic g • ones - (3 * quadratic g) • g)).det =
      q^2 * (-(3 : R)^14 * (quadratic g)^12) := by
  apply mul_left_cancel₀ (by norm_num : (27 : R) ≠ 0)
  rw [cleared_determinant_eq_eliminant, he]
  ring

/-- A polynomial square certificate for the eliminant supplies the determinant square
in the matching-root criterion. -/
theorem cleared_det_of_eliminant_square (g : Fin 14 → ℝ[X]) (q : ℝ[X])
    (he : SpectralEliminant.eliminant g = -(27 : ℝ[X]) * q^2) :
    (SpectralRootOrder.clearedHessian g).det = q^2 * (-(3 : ℝ[X])^14 * (quadratic g)^12) :=
  determinant_of_eliminant_square g q he

private theorem real_smul_coordinates (a : ℝ) (z : Fin 14 → ℂ) :
    (fun i => (((a : ℂ) • z) i).re) = a • (fun i => (z i).re) := by
  funext i
  change ((a : ℂ) * z i).re = a * (z i).re
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem matching_quadrics_real_smul (a : ℝ) (z : Fin 14 → ℂ) (hz : hessian z *ᵥ z = 0) :
    hessian ((a : ℂ) • z) *ᵥ ((a : ℂ) • z) = 0 := by
  simp only [hessian_smul, mulVec_smul, smul_mulVec, hz, smul_zero]

/-- The matching constraints exclude a lift at a simple root with an index jump of two
and a negative principal minor. The square factorization is supplied by the gap slice. -/
theorem no_matching_lift_of_simple_matching_root (g : Fin 14 → ℝ[X]) (q : ℝ[X])
    (e : Fin 12 ⊕ Fin 2 ≃ Fin 14)
    (hdet : (SpectralRootOrder.clearedHessian g).det = q^2 * (-(3 : ℝ[X])^14 * (quadratic g)^12))
    (hq : q.coeff 0 = 0) (h'q : q.coeff 1 ≠ 0) (hK : quadratic (evalRingHom 0 ∘ g) ≠ 0)
    (m : ℕ)
    (hm : ∃ᶠ t in 𝓝 (0 : ℝ), sigNeg
      ((SpectralRootOrder.clearedHessian g).map (evalRingHom t)).toQuadraticForm' = m)
    (hn : ∃ᶠ t in 𝓝 (0 : ℝ), sigNeg
      ((SpectralRootOrder.clearedHessian g).map (evalRingHom t)).toQuadraticForm' = m + 2)
    (hminor : ((hessian (heightScore (evalRingHom 0 ∘ g))).submatrix
      (e ∘ Sum.inl) (e ∘ Sum.inl)).det < 0) :
    ¬ ∃ z : Fin 14 → ℂ, (fun i => (z i).re) = heightScore (evalRingHom 0 ∘ g) ∧
      hessian z *ᵥ z = 0 := by
  let s : Fin 14 → ℝ[X] := cubic g • ones - (3 * quadratic g) • g
  let g₀ := evalRingHom 0 ∘ g
  let a := 3 * quadratic g₀
  let x := heightScore g₀
  have ha : a ≠ 0 := mul_ne_zero (by norm_num) hK
  have hs : evalRingHom 0 ∘ s = a • x := map_cleared_score (evalRingHom 0) g hK
  have hc : cubic s = 0 := by
    dsimp only [s]
    rw [cubic_negShift, quadratic_scale, cubic_scale]
    ring
  have hxᵣ : (hessian x).rank = 12 :=
    SpectralRootOrder.rank_hessian_at_simple_matching_root g q hdet hq h'q hK m hm hn
  have hsr : (hessian (evalRingHom 0 ∘ s)).rank = 12 := by
    rw [hs, hessian_smul, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_iff_ne_zero.mpr ha), hxᵣ]
  have hsm : ((hessian (evalRingHom 0 ∘ s)).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det < 0 := by
    rw [hs, hessian_smul]
    change (a • (hessian x).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det < 0
    rw [Matrix.det_smul, Fintype.card_fin]
    have ha₁₂ : 0 < a^12 := by
      change 0 < a^(2*6)
      rw [pow_mul]
      exact pow_pos (sq_pos_of_ne_zero ha) _
    exact mul_neg_of_pos_of_neg ha₁₂ hminor
  have hsq : quadratic (evalRingHom 0 ∘ s) ≠ 0 := by
    rw [hs, quadratic_scale, show quadratic x = quadratic g₀ from quadratic_shift _ _]
    exact mul_ne_zero (pow_ne_zero _ ha) hK
  have hsd : (hessian s).det.coeff 2 < 0 := by
    change (SpectralRootOrder.clearedHessian g).det.coeff 2 < 0
    rw [hdet]
    apply quadratic_coefficient_of_negative_square q _ hq h'q
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change evalRingHom 0 (-(3 : ℝ[X])^14 * (quadratic g)^12) < 0
    rw [map_mul, map_neg, map_pow, map_ofNat, map_pow, map_quadratic]
    have hp : 0 < (quadratic g₀)^12 := by
      change 0 < (quadratic g₀)^(2*6)
      rw [pow_mul]
      exact pow_pos (sq_pos_of_ne_zero hK) _
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos (by norm_num) _)) hp
  have hno := no_matching_lift_of_polynomial_tangent s e hc hsr hsm hsd hsq
  rintro ⟨z, hzreal, hz⟩
  refine hno ⟨(a : ℂ) • z, ?_, matching_quadrics_real_smul a z hz⟩
  rw [real_smul_coordinates, hzreal, hs]

/-- Exclusion of a complex lift also excludes every nonzero real rescaling of its score. -/
theorem no_scaled_rank_two_of_no_matching_lift (x : Vec)
    (hx : ¬ ∃ z : Fin 14 → ℂ, (fun i => (z i).re) = x ∧ hessian z *ᵥ z = 0)
    (a : ℝ) (ha : a ≠ 0) (A : Match) (hr : A.rank ≤ 2) :
    (fun i => (coordinates A i).re) ≠ a • x := by
  intro he
  refine hx ⟨((a⁻¹ : ℝ) : ℂ) • coordinates A, ?_,
    matching_quadrics_real_smul a⁻¹ _ (hessian_coordinates_of_rank_le_two A hr)⟩
  rw [real_smul_coordinates, he, smul_smul, inv_mul_cancel₀ ha, one_smul]

end OMA.MDO4.SpectralTangent
