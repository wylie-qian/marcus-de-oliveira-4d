import MDO4.SpectralInertia

/-! Integral congruence tables certify negative indices of rational Hessians. -/

namespace OMA.MDO4.HessianDiagonalCertificate

open Matrix QuadraticForm QuadraticMap Set
open scoped Matrix BigOperators

private theorem form_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    A.toQuadraticForm' v = v ⬝ᵥ (A *ᵥ v) := by
  simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']

/-- A congruence to a nonsingular diagonal form determines the negative index. -/
theorem sigNeg_of_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (d : ι → ℝ) (hd : ∀ i, d i ≠ 0)
    (h : Bᵀ * A * B = diagonal d) :
    sigNeg A.toQuadraticForm' = {i | d i < 0}.ncard := by
  have hb : B.det ≠ 0 := by
    intro hb
    have he := congrArg Matrix.det h
    rw [det_mul, det_mul, det_transpose, hb, zero_mul, zero_mul, det_diagonal] at he
    exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)) he.symm
  have hInj : Function.Injective B.mulVecLin := Matrix.mulVec_injective_of_det_ne_zero hb
  let T := LinearEquiv.ofBijective B.mulVecLin ⟨hInj, LinearMap.injective_iff_surjective.mp hInj⟩
  have he : QuadraticMap.Equivalent (weightedSumSquares ℝ d) A.toQuadraticForm' := by
    refine ⟨{ toLinearEquiv := T, map_app' := fun v => ?_ }⟩
    change A.toQuadraticForm' (B *ᵥ v) = weightedSumSquares ℝ d v
    rw [form_apply]
    calc
      _ = v ⬝ᵥ ((Bᵀ * A * B) *ᵥ v) := by
        simp only [← mulVec_mulVec, dotProduct_transpose_mulVec]
        exact dotProduct_comm _ _
      _ = _ := by
        rw [h, weightedSumSquares_apply, dotProduct]
        apply Finset.sum_congr rfl
        intro i _
        rw [Matrix.mulVec_diagonal, smul_eq_mul]
        ring
  rw [← he.sigNeg_eq, sigNeg_weightedSumSquares]

/-- The comparison of diagonal signs can be checked over the integers. -/
theorem sigNeg_of_int_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℤ) (d : ι → ℤ) (hd : ∀ i, d i ≠ 0)
    (h : Bᵀ * A * B = diagonal d) :
    sigNeg (A.map (Int.castRingHom ℝ)).toQuadraticForm' = (Finset.univ.filter (fun i => d i < 0)).card := by
  have hc := congrArg (fun M : Matrix ι ι ℤ => M.map (Int.castRingHom ℝ)) h
  have hdiag : (diagonal d).map (Int.castRingHom ℝ) = diagonal (fun i => (d i : ℝ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  simp only [Matrix.map_mul, Matrix.transpose_map, hdiag] at hc
  rw [sigNeg_of_congruence _ _ (fun i => (d i : ℝ)) (fun i => by exact_mod_cast hd i) hc]
  simp only [Int.cast_lt_zero]
  have he : ({i | d i < 0} : Set ι) = ↑(Finset.univ.filter (fun i => d i < 0)) := by
    ext i
    simp
  rw [he, Set.ncard_coe_finset]

/-- A positive scalar used to clear rational denominators preserves the negative index. -/
theorem sigNeg_pos_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) :
    sigNeg (c • A).toQuadraticForm' = sigNeg A.toQuadraticForm' := by
  let d := Real.sqrt c
  have hd : 0 < d := Real.sqrt_pos.2 hc
  let E := LinearEquiv.smulOfNeZero ℝ (ι → ℝ) d hd.ne'
  have he : QuadraticMap.Equivalent (c • A).toQuadraticForm' A.toQuadraticForm' := by
    refine ⟨{ toLinearEquiv := E, map_app' := fun v => ?_ }⟩
    change A.toQuadraticForm' (d • v) = (c • A).toQuadraticForm' v
    rw [form_apply, form_apply, Matrix.mulVec_smul, Matrix.smul_mulVec]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have h : d^2 = c := Real.sq_sqrt hc.le
    nlinarith only [congrArg (fun a => a * (v ⬝ᵥ (A *ᵥ v))) h]
  exact he.sigNeg_eq

end OMA.MDO4.HessianDiagonalCertificate
