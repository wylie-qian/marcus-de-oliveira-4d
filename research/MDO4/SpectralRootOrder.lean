import MDO4.SpectralInertia
import MDO4.SpectralCubic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Algebra.Polynomial

/-! The order of a polynomial determinant at zero is at least the nullity
of the matrix there. Combined with a two-index jump, this determines the
rank when the determinant has a nonzero quadratic coefficient. -/

namespace OMA.MDO4.SpectralRootOrder

open Matrix Polynomial Filter SpectralMatching SpectralCubic
open scoped BigOperators Matrix Polynomial Topology

private theorem det_dvd_of_right_columns {K ι κ : Type*} [CommRing K]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix (ι ⊕ κ) (ι ⊕ κ) K[X])
    (h : ∀ i j, (X : K[X]) ∣ A i (Sum.inr j)) : (X : K[X]) ^ Fintype.card κ ∣ A.det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw [Fintype.prod_sum_type]
  apply dvd_mul_of_dvd_right
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => h (σ (Sum.inr j)) j)

/-- A polynomial determinant vanishes to order at least the nullity at zero. -/
theorem nullity_pow_dvd_det {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K[X]) :
    (X : K[X]) ^ (Fintype.card ι - (A.map (evalRingHom 0)).rank) ∣ A.det := by
  let A₀ := A.map (evalRingHom 0)
  obtain ⟨V, U, e, hV, hU, hVU⟩ := Matrix.exists_rank_normal_form A₀
  let B := ((V.map C) * A * (U.map C)).submatrix e.symm e.symm
  have hconst (T : Matrix ι ι K) : (T.map C).map (evalRingHom 0) = T := by
    ext i j
    simp
  have hB : B.map (evalRingHom 0) = Matrix.fromBlocks 1 0 0 0 := by
    dsimp only [B]
    rw [← Matrix.submatrix_map, Matrix.map_mul, Matrix.map_mul, hconst, hconst]
    change (V * A₀ * U).submatrix e.symm e.symm = _
    rw [hVU, Matrix.submatrix_submatrix]
    simp
  have hcols : ∀ (i : Fin A₀.rank ⊕ Fin (Fintype.card ι - A₀.rank))
      (j : Fin (Fintype.card ι - A₀.rank)), (X : K[X]) ∣ B i (Sum.inr j) := by
    intro i j
    have he := congrArg (fun M => M i (Sum.inr j)) hB
    rw [Matrix.map_apply] at he
    apply Polynomial.X_dvd_iff.mpr
    rw [Polynomial.coeff_zero_eq_eval_zero]
    cases i <;> simpa [Matrix.fromBlocks] using he
  have hD : (X : K[X]) ^ (Fintype.card ι - A₀.rank) ∣ B.det := by
    simpa only [Fintype.card_fin] using det_dvd_of_right_columns B hcols
  have hunit (M : Matrix ι ι K) (hM : IsUnit M) : IsUnit (M.map C).det := by
    change IsUnit (C.mapMatrix M).det
    rw [← RingHom.map_det]
    exact (Polynomial.isUnit_C).mpr ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  dsimp only [B] at hD
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul,
    (hunit U hU).dvd_mul_right, (hunit V hV).dvd_mul_left] at hD
  exact hD

/-- A nonzero determinant coefficient bounds the nullity by its index. -/
theorem card_le_rank_add_of_det_coeff_ne_zero {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K[X]) (d : ℕ) (h : A.det.coeff d ≠ 0) :
    Fintype.card ι ≤ (A.map (evalRingHom 0)).rank + d := by
  have hd := nullity_pow_dvd_det A
  by_contra! hr
  obtain ⟨q, hq⟩ := (pow_dvd_pow (X : K[X]) (show d + 1 ≤ Fintype.card ι -
    (A.map (evalRingHom 0)).rank by omega)).trans hd
  apply h
  rw [hq, Polynomial.coeff_X_pow_mul']
  simp

/-- A two-index jump and a nonzero quadratic determinant coefficient give nullity exactly two. -/
theorem rank_eq_card_sub_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ[X]) (h : A.det.coeff 2 ≠ 0) (m : ℕ)
    (hs : (A.map (evalRingHom 0)).IsSymm)
    (hm : ∃ᶠ t in 𝓝 (0 : ℝ), sigNeg (A.map (evalRingHom t)).toQuadraticForm' = m)
    (hn : ∃ᶠ t in 𝓝 (0 : ℝ), sigNeg (A.map (evalRingHom t)).toQuadraticForm' = m + 2) :
    (A.map (evalRingHom 0)).rank + 2 = Fintype.card ι := by
  have hcontinuous : Continuous (fun t : ℝ => A.map (evalRingHom t)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact Polynomial.continuous _
  have hu := SpectralInertia.rank_add_index_jump_le_card (fun t => A.map (evalRingHom t))
    hcontinuous 0 hs m (m + 2) hm hn
  have hl := card_le_rank_add_of_det_coeff_ne_zero A 2 h
  omega

/-- A determinant square at a transverse root has a nonzero quadratic coefficient. -/
theorem quadratic_coefficient_of_simple_square {K : Type*} [Field K] (q r : K[X])
    (hq : q.coeff 0 = 0) (h'q : q.coeff 1 ≠ 0) (hr : r.coeff 0 ≠ 0) :
    (q ^ 2 * r).coeff 2 ≠ 0 := by
  obtain ⟨p, hp⟩ := Polynomial.X_dvd_iff.mpr hq
  have hp0 : p.coeff 0 ≠ 0 := by
    rw [hp, Polynomial.coeff_X_mul] at h'q
    exact h'q
  rw [hp, mul_pow, mul_assoc, Polynomial.coeff_X_pow_mul', if_pos (by decide : 2 ≤ 2)]
  simpa only [Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
    Polynomial.eval_pow] using mul_ne_zero (pow_ne_zero 2 hp0) hr

/-- A squared simple root and a two-index jump force a two-dimensional kernel. -/
theorem rank_eq_card_sub_two_of_det_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ[X]) (q r : ℝ[X]) (hdet : A.det = q ^ 2 * r)
    (hq : q.coeff 0 = 0) (h'q : q.coeff 1 ≠ 0) (hr : r.coeff 0 ≠ 0) (m : ℕ)
    (hs : (A.map (evalRingHom 0)).IsSymm)
    (hm : ∃ᶠ t in 𝓝 (0 : ℝ), sigNeg (A.map (evalRingHom t)).toQuadraticForm' = m)
    (hn : ∃ᶠ t in 𝓝 (0 : ℝ), sigNeg (A.map (evalRingHom t)).toQuadraticForm' = m + 2) :
    (A.map (evalRingHom 0)).rank + 2 = Fintype.card ι := by
  apply rank_eq_card_sub_two A _ m hs hm hn
  rw [hdet]
  exact quadratic_coefficient_of_simple_square q r hq h'q hr

set_option maxHeartbeats 4000000 in
private theorem map_hessian {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : Fin 14 → R) : (hessian g).map f = hessian (f ∘ g) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hessian, map_ofNat]

private theorem map_polar {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b c : Fin 14 → R) :
    f (polar a b c) = polar (f ∘ a) (f ∘ b) (f ∘ c) := by
  rw [polar, RingHom.map_dotProduct]
  have he : f ∘ (hessian b *ᵥ c) = hessian (f ∘ b) *ᵥ (f ∘ c) := by
    funext i
    rw [Function.comp_apply, f.map_mulVec, map_hessian]
  rw [he]
  rfl

private theorem map_quadratic {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : Fin 14 → R) : f (quadratic g) = quadratic (f ∘ g) := by
  rw [quadratic, map_polar]
  have he : f ∘ (ones : Fin 14 → R) = ones := by funext i; simp [ones]
  rw [he]
  rfl

/-- Multiply the common-height Hessian by `3*K(g)` to clear its denominator. -/
noncomputable def clearedHessian (g : Fin 14 → ℝ[X]) : Matrix (Fin 14) (Fin 14) ℝ[X] :=
  hessian (cubic g • ones - (3 * quadratic g) • g)

/-- At a height with nonzero quadratic invariant the cleared matrix is a nonzero rescaling. -/
theorem eval_clearedHessian (g : Fin 14 → ℝ[X]) (t : ℝ)
    (h : quadratic (evalRingHom t ∘ g) ≠ 0) :
    let gₜ := evalRingHom t ∘ g
    (clearedHessian g).map (evalRingHom t) = (3 * quadratic gₜ) •
      hessian ((cubic gₜ / (3 * quadratic gₜ)) • ones - gₜ) := by
  dsimp only
  rw [clearedHessian, map_hessian, ← hessian_smul]
  congr 1
  funext i
  simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    map_sub, map_mul, map_ofNat, map_one, ones]
  rw [map_quadratic]
  have hc : evalRingHom t (cubic g) = cubic (evalRingHom t ∘ g) := map_polar _ _ _ _
  rw [hc]
  field_simp

/-- At a matching root the determinant-square identity and a two-index jump give rank twelve. -/
theorem rank_hessian_at_simple_matching_root (g : Fin 14 → ℝ[X]) (q : ℝ[X])
    (hdet : (clearedHessian g).det = q^2 * (-(3 : ℝ[X])^14 * (quadratic g)^12))
    (hq : q.coeff 0 = 0) (h'q : q.coeff 1 ≠ 0) (hK : quadratic (evalRingHom 0 ∘ g) ≠ 0) (m : ℕ)
    (hm : ∃ᶠ t in 𝓝 (0 : ℝ), sigNeg ((clearedHessian g).map (evalRingHom t)).toQuadraticForm' = m)
    (hn : ∃ᶠ t in 𝓝 (0 : ℝ), sigNeg ((clearedHessian g).map (evalRingHom t)).toQuadraticForm' = m + 2) :
    let g₀ := evalRingHom 0 ∘ g
    (hessian ((cubic g₀ / (3 * quadratic g₀)) • ones - g₀)).rank = 12 := by
  let r := -(3 : ℝ[X])^14 * (quadratic g)^12
  have hr : r.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change evalRingHom (0 : ℝ) r ≠ 0
    dsimp only [r]
    rw [map_mul, map_neg, map_pow, map_ofNat, map_pow, map_quadratic]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ hK)
  have hs : ((clearedHessian g).map (evalRingHom 0)).IsSymm := by
    rw [eval_clearedHessian g 0 hK]
    rw [← hessian_smul]
    exact hessian_transpose _
  have hRank := rank_eq_card_sub_two_of_det_square (clearedHessian g) q r hdet hq h'q hr m hs hm hn
  have hc : (3 * quadratic (evalRingHom 0 ∘ g)) ∈ nonZeroDivisors ℝ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero (by norm_num) hK)
  rw [eval_clearedHessian g 0 hK, Matrix.rank_smul_of_mem_nonZeroDivisors _ hc,
    Fintype.card_fin] at hRank
  dsimp only
  omega

end OMA.MDO4.SpectralRootOrder
