import Mathlib

/-!
# Passing from three to four dimensions in the phase reduction

Column phases make the last row real and nonnegative. A real orthogonal
involution takes that row to the last coordinate and leaves a three-by-three
unitary block. The rank-one description of its imaginary part survives
undoing the real involution.
-/

namespace OMA.MDO4.FourPhase

open scoped BigOperators ComplexConjugate Matrix

private noncomputable def colPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else conj z / (Real.sqrt (Complex.normSq z) : ℂ)

private theorem colPhase_normSq (z : ℂ) : Complex.normSq (colPhase z) = 1 := by
  by_cases hz : z = 0
  · simp [colPhase, hz]
  · have hpos := Complex.normSq_pos.mpr hz
    have hsq := Real.mul_self_sqrt hpos.le
    simp [colPhase, hz, Complex.normSq_conj, Complex.normSq_ofReal,
      hsq, hpos.ne']

private theorem mul_colPhase (z : ℂ) :
    z * colPhase z = (Real.sqrt (Complex.normSq z) : ℂ) := by
  by_cases hz : z = 0
  · simp [colPhase, hz]
  · have hpos := Complex.normSq_pos.mpr hz
    have hden : (Real.sqrt (Complex.normSq z) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hpos).ne'
    rw [colPhase, if_neg hz, ← mul_div_assoc, Complex.mul_conj]
    apply (div_eq_iff hden).2
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]

/-- The diagonal unitary determined by a family of unit complex phases. -/
noncomputable def phaseDiagonal {n : Type*} [Fintype n] [DecidableEq n]
    (p : n → ℂ) (hp : ∀ i, Complex.normSq (p i) = 1) : unitary (Matrix n n ℂ) := by
  refine ⟨Matrix.diagonal p, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [mul_comm (conj (p i)), Complex.mul_conj, hp]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private theorem star_eq_of_im_zero {z : ℂ} (h : z.im = 0) : star z = z := by
  apply Complex.ext <;> simp [h]

private theorem im_zero_of_star_eq {z : ℂ} (h : star z = z) : z.im = 0 := by
  have he := congrArg Complex.im h
  simp at he
  linarith

private theorem row_dot_self (W : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (k : Fin 4)
    (hre : ∀ j, (W.val k j).im = 0) : W.val k ⬝ᵥ W.val k = 1 := by
  have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A k k) (Unitary.coe_mul_star_self W)
  simpa only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, dotProduct,
    fun j => star_eq_of_im_zero (hre j)] using h

private theorem real_reflection (x : Fin 4 → ℂ) (k : Fin 4)
    (hx : x ⬝ᵥ x = 1) (hre : ∀ j, (x j).im = 0) (hk : 0 ≤ (x k).re) :
    ∃ H : unitary (Matrix (Fin 4) (Fin 4) ℂ),
      H.val * H.val = 1 ∧ (∀ i j, (H.val i j).im = 0) ∧ x ᵥ* H.val = Pi.single k 1 := by
  let e : Fin 4 → ℂ := Pi.single k 1
  let v := x + e
  let c := (1 + x k)⁻¹
  let F := c • Matrix.vecMulVec v v
  let H := F - 1
  have hd : 1 + x k ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp at he
    linarith
  have hxe : x ⬝ᵥ e = x k := dotProduct_single_one x k
  have hee : e ⬝ᵥ e = 1 := by simp [e]
  have hex : e ⬝ᵥ x = x k := (dotProduct_comm _ _).trans hxe
  have hxv : x ⬝ᵥ v = 1 + x k := by simp only [v, dotProduct_add, hx, hxe]
  have hvv : v ⬝ᵥ v = 2 * (1 + x k) := by
    simp only [v, dotProduct_add, add_dotProduct, hx, hxe, hex, hee]
    ring
  have hcoef : c * c * 2 * (1 + x k) = 2 * c := by
    dsimp [c]
    field_simp [hd]
  have hF2 : F * F = (2 : ℂ) • F := by
    simp only [F, smul_mul_assoc, mul_smul_comm, Matrix.vecMulVec_mul_vecMulVec,
      Matrix.vecMulVec_smul, hvv, smul_smul, ← mul_assoc, hcoef]
  have hH2 : H * H = 1 := by
    change (F - 1) * (F - 1) = 1
    rw [sub_mul, mul_sub, one_mul, mul_one, hF2, two_smul]
    abel
  have hstarx (i : Fin 4) : star (x i) = x i := star_eq_of_im_zero (hre i)
  have hstarv (i : Fin 4) : star (v i) = v i := by
    by_cases hi : i = k <;> simp [v, e, hi, hstarx]
  have hstarc : star c = c := by simp [c, hstarx]
  have hHreal (i j : Fin 4) : star (H i j) = H i j := by
    have hone : star ((1 : Matrix (Fin 4) (Fin 4) ℂ) i j) = (1 : Matrix (Fin 4) (Fin 4) ℂ) i j := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    simp only [H, F, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      star_sub, star_mul, hstarc, hstarv, hone]
    ring
  have hHstar : star H = H := by
    ext i j
    rw [Matrix.star_apply, hHreal]
    simp only [H, F, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    rw [mul_comm (v j) (v i)]
    simp [Matrix.one_apply, eq_comm]
  have hxeH : x ᵥ* H = e := by
    simp only [H, F, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one,
      Matrix.vecMul_vecMulVec, hxv, smul_smul, c, inv_mul_cancel₀ hd, one_smul, v, add_sub_cancel_left]
  refine ⟨⟨H, Matrix.mem_unitaryGroup_iff'.mpr (by rw [hHstar, hH2])⟩,
    hH2, fun i j => im_zero_of_star_eq (hHreal i j), hxeH⟩

private theorem orthogonal_re (H : unitary (Matrix (Fin 4) (Fin 4) ℂ))
    (him : ∀ i j, (H.val i j).im = 0) :
    let J := H.val.map Complex.re
    J * J.transpose = 1 := by
  dsimp only
  ext i j
  have he := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => (A i j).re)
    (Unitary.coe_mul_star_self H)
  simpa [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, Matrix.transpose_apply,
    Complex.re_sum, Complex.mul_re, him, Matrix.one_apply, apply_ite Complex.re] using he

/-- The four-dimensional phase reduction follows from its row-phase version
in dimension three. The left phase in the last row is one. -/
theorem exists_phases_rank_one_im_of_three
    (hthree : ∀ V : unitary (Matrix (Fin 3) (Fin 3) ℂ),
      ∃ (t : Fin 3 → ℝ) (p : Fin 3 → ℂ) (s : Fin 3 → ℝ),
        t ⬝ᵥ t = 1 ∧ (∀ i, Complex.normSq (p i) = 1) ∧
          ∀ i j, (p i * V.val i j).im = s i * t j)
    (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) :
    ∃ (p q : Fin 4 → ℂ) (s t : Fin 4 → ℝ),
      (∀ i, Complex.normSq (p i) = 1) ∧ (∀ j, Complex.normSq (q j) = 1) ∧
      t ⬝ᵥ t = 1 ∧ p (Fin.last 3) = 1 ∧ (∀ j, (U.val (Fin.last 3) j * q j).im = 0) ∧
      ∀ i j, (p i * U.val i j * q j).im = s i * t j := by
  let q (j : Fin 4) := colPhase (U.val (Fin.last 3) j)
  have hq (j : Fin 4) : Complex.normSq (q j) = 1 := colPhase_normSq _
  let W₀ := U * phaseDiagonal q hq
  have hW₀ (i j : Fin 4) : W₀.val i j = U.val i j * q j := Matrix.mul_diagonal _ _ _ _
  have hreal (j : Fin 4) : W₀.val (Fin.last 3) j =
      (Real.sqrt (Complex.normSq (U.val (Fin.last 3) j)) : ℂ) := by
    rw [hW₀]
    exact mul_colPhase _
  have hreal₀ (j : Fin 4) : (W₀.val (Fin.last 3) j).im = 0 := by
    rw [hreal, Complex.ofReal_im]
  obtain ⟨H, hH, hHi, hrowH⟩ := real_reflection (W₀.val (Fin.last 3)) (Fin.last 3)
    (row_dot_self W₀ _ hreal₀) hreal₀ (by rw [hreal, Complex.ofReal_re]; positivity)
  let W := W₀ * H
  have hrow (j : Fin 4) : W.val (Fin.last 3) j = (Pi.single (Fin.last 3) 1 : Fin 4 → ℂ) j := by
    change (W₀.val (Fin.last 3) ᵥ* H.val) j = _
    exact congrFun hrowH j
  have hrow_last : W.val (Fin.last 3) (Fin.last 3) = 1 := by
    simp only [hrow, Pi.single_eq_same]
  have hrow_cast (j : Fin 3) : W.val (Fin.last 3) j.castSucc = 0 := by
    rw [hrow]
    simp [Pi.single_apply]
    exact (Fin.castSucc_lt_last j).ne
  have hcol_cast (i : Fin 3) : W.val i.castSucc (Fin.last 3) = 0 := by
    have he := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A i.castSucc (Fin.last 3))
      (Unitary.coe_mul_star_self W)
    simp only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply] at he
    rw [Fin.sum_univ_castSucc] at he
    simpa only [hrow_cast, hrow_last, star_zero, star_one, mul_zero, mul_one, Finset.sum_const_zero,
      zero_add, Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne] using he
  let V₀ := W.val.submatrix Fin.castSucc Fin.castSucc
  let V : unitary (Matrix (Fin 3) (Fin 3) ℂ) :=
    ⟨V₀, Matrix.mem_unitaryGroup_iff'.mpr (by
      ext i j
      have he := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A i.castSucc j.castSucc)
        (Unitary.coe_star_mul_self W)
      simp only [Matrix.mul_apply, Matrix.star_apply] at he
      rw [Fin.sum_univ_castSucc] at he
      simpa only [V₀, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply,
        Fin.castSucc_inj, hrow_cast, star_zero, zero_mul, add_zero] using he)⟩
  obtain ⟨t₀, p₀, s₀, ht₀, hp₀, him₀⟩ := hthree V
  let p : Fin 4 → ℂ := Fin.lastCases 1 p₀
  let s : Fin 4 → ℝ := Fin.lastCases 0 s₀
  let t : Fin 4 → ℝ := Fin.lastCases 0 t₀
  have hp (i : Fin 4) : Complex.normSq (p i) = 1 := by
    refine Fin.lastCases ?_ (fun a => ?_) i
    · simp only [p, Fin.lastCases_last, Complex.normSq_one]
    · simpa [p] using hp₀ a
  have him (i j : Fin 4) : (p i * W.val i j).im = s i * t j := by
    refine Fin.lastCases ?_ (fun a => ?_) i
    · refine Fin.lastCases ?_ (fun b => ?_) j
      · simp only [p, s, t, Fin.lastCases_last, hrow_last, one_mul, Complex.one_im, zero_mul]
      · simp only [p, s, Fin.lastCases_last, hrow_cast, mul_zero, Complex.zero_im, zero_mul]
    · refine Fin.lastCases ?_ (fun b => ?_) j
      · simp only [t, Fin.lastCases_last, hcol_cast, mul_zero, Complex.zero_im]
      · simpa [p, s, t, V, V₀] using him₀ a b
  have hback : W₀.val = W.val * H.val := by
    change W₀.val = (W₀.val * H.val) * H.val
    rw [mul_assoc, hH, mul_one]
  let t' (j : Fin 4) := ∑ k, t k * (H.val k j).re
  have ht : t ⬝ᵥ t = 1 := by
    change (∑ i, t i * t i) = 1
    rw [Fin.sum_univ_castSucc]
    simp only [t, Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, add_zero]
    exact ht₀
  have ht' : t' ⬝ᵥ t' = 1 := by
    let J := H.val.map Complex.re
    change (t ᵥ* J) ⬝ᵥ (t ᵥ* J) = 1
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_vecMul, orthogonal_re H hHi, Matrix.one_mulVec, ht]
  refine ⟨p, q, s, t', hp, hq, ht', by simp only [p, Fin.lastCases_last], fun j => ?_, fun i j => ?_⟩
  · rw [← hW₀]
    exact hreal₀ j
  · have he : p i * W₀.val i j = ∑ k, (p i * W.val i k) * H.val k j := by
      rw [hback, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => (mul_assoc _ _ _).symm)
    rw [mul_assoc, ← hW₀, he, Complex.im_sum, show s i * t' j = ∑ k, s i * (t k * (H.val k j).re)
      by exact Finset.mul_sum _ _ _]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.mul_im, hHi, mul_zero, zero_add, him, mul_assoc]

end OMA.MDO4.FourPhase
