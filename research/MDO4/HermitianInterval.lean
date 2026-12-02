import MDO4.Weights
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Star.Unitary

/-! Real determinant bounds for sums of finite Hermitian matrices. -/

namespace OMA.MDO4.HermitianInterval

open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable local instance : NormedAlgebra ℝ (Matrix n n ℂ) :=
  NormedAlgebra.restrictScalars ℝ ℂ _

noncomputable local instance : NormedAlgebra ℚ (Matrix n n ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

private theorem moved_outside (σ : Equiv.Perm n) (hσ : σ ≠ 1) (i : n) :
    ∃ j ∈ Finset.univ.erase i, σ j ≠ j := by
  by_contra! h
  apply hσ
  ext j
  change σ j = j
  by_cases hj : j = i
  · subst j
    by_contra hi
    exact hi (σ.injective (h (σ i) (by simp [hi])))
  · exact h j (by simp [hj])

private theorem hasDerivAt_det_one (D : ℝ → Matrix n n ℂ) (H : Matrix n n ℂ)
    (h0 : D 0 = 1) (hD : HasDerivAt D H 0) :
    HasDerivAt (fun t => (D t).det) H.trace 0 := by
  classical
  have he (i j : n) : HasDerivAt (fun t => D t i j) (H i j) 0 := by
    let e : Matrix n n ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun M => M i j, map_add' := by intros; rfl, map_smul' := by intros; rfl }
    exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hD
  let a (σ : Equiv.Perm n) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  let d (σ : Equiv.Perm n) :=
    a σ * ∑ i, (∏ j ∈ (Finset.univ.erase i), D 0 (σ j) j) * H (σ i) i
  have hd (σ : Equiv.Perm n) :
      HasDerivAt (fun t => a σ * ∏ i, D t (σ i) i) (d σ) 0 := by
    have hp := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => he (σ i) i)
    simpa only [d, smul_eq_mul] using hp.const_mul (a σ)
  have htrace : (∑ σ, d σ) = H.trace := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm n)]
    · have hOne (j : n) : (1 : Matrix n n ℂ) ((1 : Equiv.Perm n) j) j = 1 := by
        change (1 : Matrix n n ℂ) j j = 1
        simp
      simp [d, a, h0, Matrix.trace, hOne]
    · intro σ _ hσ
      suffices hz : (∑ i, (∏ j ∈ Finset.univ.erase i, D 0 (σ j) j) * H (σ i) i) = 0 by
        simp [d, hz]
      apply Finset.sum_eq_zero
      intro i _
      obtain ⟨j, hj, hjσ⟩ := moved_outside σ hσ i
      have hz : D 0 (σ j) j = 0 := by simp [h0, hjσ]
      rw [Finset.prod_eq_zero (f := fun j => D 0 (σ j) j) hj hz, zero_mul]
    · simp
  rw [← htrace]
  simpa only [Matrix.det_apply', a] using
    HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hd σ)

/-- Jacobi's formula for a real-parameter curve of complex matrices at an invertible point. -/
theorem hasDerivAt_det (D : ℝ → Matrix n n ℂ) (H : Matrix n n ℂ)
    (h0 : IsUnit (D 0).det) (hD : HasDerivAt D H 0) :
    HasDerivAt (fun t => (D t).det) ((D 0).det * ((D 0)⁻¹ * H).trace) 0 := by
  let F (t : ℝ) := (D 0)⁻¹ * D t
  have hF : HasDerivAt F ((D 0)⁻¹ * H) 0 := hD.const_mul _
  have hf : F 0 = 1 := Matrix.nonsing_inv_mul _ h0
  have he : (fun t => (D 0).det * (F t).det) = fun t => (D t).det := by
    funext t
    rw [← Matrix.det_mul]
    change ((D 0) * ((D 0)⁻¹ * D t)).det = _
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ h0]
  rw [← he]
  exact (hasDerivAt_det_one F _ hf hF).const_mul _

/-- Real determinant at a point of the unitary orbit of `B`, with `A` fixed. -/
noncomputable def orbitDet (A B : Matrix n n ℂ) (U : unitary (Matrix n n ℂ)) : ℝ :=
  (A + U.val * B * star U.val).det.re

private theorem coe_det_re {C : Matrix n n ℂ} (hC : C.IsHermitian) : (C.det.re : ℂ) = C.det := by
  apply Complex.conj_eq_iff_re.mp
  change star C.det = C.det
  rw [← Matrix.det_conjTranspose, hC.eq]

omit [DecidableEq n] in
private theorem coe_trace_re (M : Matrix n n ℂ) :
    ((((star M * M).trace).re : ℝ) : ℂ) = (star M * M).trace := by
  apply Complex.conj_eq_iff_re.mp
  change star (star M * M).trace = (star M * M).trace
  rw [← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose]
  simp

/-- At a nonsingular extremum on a Hermitian orbit, the summands commute. -/
theorem commute_of_nonzero_extremum (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h0 : (A + B).det ≠ 0)
    (hext : (∀ U, orbitDet A B 1 ≤ orbitDet A B U) ∨
      (∀ U, orbitDet A B U ≤ orbitDet A B 1)) : Commute A B := by
  let C := A + B
  let M := B * C⁻¹ - C⁻¹ * B
  let K := star M
  have hC : C.IsHermitian := hA.add hB
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.mpr h0
  have hK : star K = -K := by
    have hB' : star B = B := hB.eq
    have hCi : star C⁻¹ = C⁻¹ := hC.inv.eq
    simp only [K, M, star_sub, star_mul, hB', hCi, neg_sub]
  let E (t : ℝ) := NormedSpace.exp (t • K)
  let F (t : ℝ) := NormedSpace.exp (t • (-K))
  let D (t : ℝ) := A + E t * B * F t
  let V (t : ℝ) : unitary (Matrix n n ℂ) :=
    ⟨E t, NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (by
      rw [skewAdjoint.mem_iff, star_smul, star_trivial, hK, smul_neg])⟩
  have hV (t : ℝ) : (D t).det.re = orbitDet A B (V t) := by
    unfold D orbitDet
    change (A + E t * B * F t).det.re = (A + E t * B * star (E t)).det.re
    rw [show star (E t) = F t by simp [E, F, NormedSpace.star_exp, star_smul, hK]]
  have hV0 : V 0 = 1 := Subtype.ext (by simp [V, E])
  have hD0 : D 0 = C := by simp [D, E, F, C]
  have hE : HasDerivAt E K 0 := by
    simpa [E] using hasDerivAt_exp_smul_const K (0 : ℝ)
  have hF : HasDerivAt F (-K) 0 := by
    simpa [F] using hasDerivAt_exp_smul_const (-K) (0 : ℝ)
  have hD : HasDerivAt D (K * B - B * K) 0 := by
    simpa [D, E, F, sub_eq_add_neg] using ((hE.mul_const B).mul hF).const_add A
  have hd0' : IsUnit (D 0).det := hD0 ▸ hCu
  have hdet := hasDerivAt_det D _ hd0' hD
  rw [hD0] at hdet
  have hder : HasDerivAt (fun t => (D t).det.re)
      (C.det * (C⁻¹ * (K * B - B * K)).trace).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hdet
  have hloc : IsLocalExtr (fun t => (D t).det.re) 0 := by
    rcases hext with h | h
    · left
      exact Filter.Eventually.of_forall (fun t => by
        change (D 0).det.re ≤ (D t).det.re
        rw [hV t, hV 0, hV0]
        exact h (V t))
    · right
      exact Filter.Eventually.of_forall (fun t => by
        change (D t).det.re ≤ (D 0).det.re
        rw [hV t, hV 0, hV0]
        exact h (V t))
  have htrace : (C⁻¹ * (K * B - B * K)).trace = (star M * M).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc C⁻¹ K B,
      Matrix.trace_mul_cycle C⁻¹ K B, ← Matrix.mul_assoc C⁻¹ B K,
      ← Matrix.trace_sub, ← sub_mul]
    exact Matrix.trace_mul_comm M (star M)
  have hz := hloc.deriv_eq_zero
  rw [hder.deriv, htrace, ← coe_det_re hC, ← coe_trace_re M] at hz
  have hCne : C.det.re ≠ 0 := by
    intro h
    exact h0 (by rw [← coe_det_re hC, h, Complex.ofReal_zero])
  have hzero : (star M * M).trace = 0 := by
    have he : C.det.re * (star M * M).trace.re = 0 := by simpa using hz
    rw [← coe_trace_re M, (mul_eq_zero.mp he).resolve_left hCne, Complex.ofReal_zero]
  have hM : M = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hzero
  have hinv : B * C⁻¹ = C⁻¹ * B := sub_eq_zero.mp hM
  have hcomm : C * B = B * C := calc
    C * B = (C * (B * C⁻¹)) * C := by
      rw [Matrix.mul_assoc C (B * C⁻¹), Matrix.nonsing_inv_mul_cancel_right _ _ hCu]
    _ = (C * (C⁻¹ * B)) * C := by rw [hinv]
    _ = B * C := by rw [Matrix.mul_nonsing_inv_cancel_left _ _ hCu]
  change A * B = B * A
  apply add_right_cancel (b := B * B)
  simpa [C, Matrix.add_mul, Matrix.mul_add] using hcomm

/-- A real list of eigenvalues as a complex Hermitian diagonal matrix. -/
noncomputable def realDiagonal (x : n → ℝ) : Matrix n n ℂ :=
  Matrix.diagonal fun i => (x i : ℂ)

omit [Fintype n] in
private theorem realDiagonal_hermitian (x : n → ℝ) : (realDiagonal x).IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  ext i
  simp

private theorem conjugate_hermitian (B : Matrix n n ℂ) (hB : B.IsHermitian)
    (U : unitary (Matrix n n ℂ)) : (U.val * B * star U.val).IsHermitian := by
  have hb : star B = B := hB.eq
  change star (U.val * B * star U.val) = U.val * B * star U.val
  simp [star_mul, hb, Matrix.mul_assoc]

/-- The product formed by pairing two real eigenvalue lists by a permutation. -/
noncomputable def permProduct (x y : n → ℝ) (σ : Equiv.Perm n) : ℝ :=
  ∏ i, (x i + y (σ i))

private theorem exists_perm_of_nonsingular (U : unitary (Matrix n n ℂ)) :
    ∃ σ : Equiv.Perm n, ∀ i, U.val i (σ i) ≠ 0 := by
  classical
  by_contra! h
  have hz : U.val.det = 0 := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    apply Finset.sum_eq_zero
    intro σ _
    obtain ⟨i, hi⟩ := h σ
    have hp : (∏ j, U.valᵀ (σ j) j) = 0 :=
      Finset.prod_eq_zero (f := fun j => U.valᵀ (σ j) j) (Finset.mem_univ i) hi
    rw [hp, mul_zero]
  exact (Matrix.UnitaryGroup.det_isUnit U).ne_zero hz

private theorem exists_perm_of_commute (x y : n → ℝ) (hx : Function.Injective x)
    (U : unitary (Matrix n n ℂ))
    (hc : Commute (realDiagonal x) (U.val * realDiagonal y * star U.val)) :
    ∃ σ, orbitDet (realDiagonal x) (realDiagonal y) U = permProduct x y σ := by
  let B := U.val * realDiagonal y * star U.val
  let d (i : n) := B i i
  have hoff (i j : n) (hij : i ≠ j) : B i j = 0 := by
    have h := congrArg (fun M : Matrix n n ℂ => M i j) hc.eq
    change (realDiagonal x * B) i j = (B * realDiagonal x) i j at h
    simp only [realDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    have hz : ((x i - x j : ℝ) : ℂ) * B i j = 0 := by
      rw [Complex.ofReal_sub, sub_mul, mul_comm (x j : ℂ)]
      exact sub_eq_zero.mpr h
    exact (mul_eq_zero.mp hz).resolve_left
      (by exact_mod_cast sub_ne_zero.mpr (fun he => hij (hx he)))
  have hd : B = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [d]
    · simp [hij, hoff i j hij]
  have hu : star U.val * U.val = 1 := Unitary.coe_star_mul_self U
  have hBU : B * U.val = U.val * realDiagonal y := by simp [B, Matrix.mul_assoc, hu]
  obtain ⟨σ, hσ⟩ := exists_perm_of_nonsingular U
  have hp (i : n) : d i = (y (σ i) : ℂ) := by
    have h := congrArg (fun M : Matrix n n ℂ => M i (σ i)) hBU
    rw [hd] at h
    change (Matrix.diagonal d * U.val) i (σ i) = (U.val * realDiagonal y) i (σ i) at h
    simp only [realDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (U.val i (σ i))] at h
    exact mul_right_cancel₀ (hσ i) h
  refine ⟨σ, ?_⟩
  have hsum : realDiagonal x + B = Matrix.diagonal (fun i => ((x i + y (σ i) : ℝ) : ℂ)) := by
    rw [hd, show d = (fun i => (y (σ i) : ℂ)) from funext hp, realDiagonal]
    simpa only [Complex.ofReal_add] using
      Matrix.diagonal_add (fun i => (x i : ℂ)) (fun i => (y (σ i) : ℂ))
  change (realDiagonal x + B).det.re = permProduct x y σ
  rw [hsum, Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
  rfl

/-- A nonsingular unitary extremum with a simple first spectrum is a permutation pairing. -/
theorem exists_perm_of_nonzero_extremum (x y : n → ℝ) (hx : Function.Injective x)
    (U : unitary (Matrix n n ℂ)) (hn : orbitDet (realDiagonal x) (realDiagonal y) U ≠ 0)
    (hext : (∀ V, orbitDet (realDiagonal x) (realDiagonal y) U ≤
      orbitDet (realDiagonal x) (realDiagonal y) V) ∨
      (∀ V, orbitDet (realDiagonal x) (realDiagonal y) V ≤
      orbitDet (realDiagonal x) (realDiagonal y) U)) :
    ∃ σ, orbitDet (realDiagonal x) (realDiagonal y) U = permProduct x y σ := by
  let A := realDiagonal x
  let B := U.val * realDiagonal y * star U.val
  have horb (V : unitary (Matrix n n ℂ)) :
      orbitDet A B V = orbitDet A (realDiagonal y) (V * U) := by
    change (A + V.val * (U.val * realDiagonal y * star U.val) * star V.val).det.re =
      (A + (V.val * U.val) * realDiagonal y * star (V.val * U.val)).det.re
    simp only [star_mul, Matrix.mul_assoc]
  have hd : (A + B).det ≠ 0 := by
    intro h
    apply hn
    change (A + B).det.re = 0
    rw [h, Complex.zero_re]
  have he : (∀ V, orbitDet A B 1 ≤ orbitDet A B V) ∨
      (∀ V, orbitDet A B V ≤ orbitDet A B 1) := by
    rcases hext with h | h
    · exact Or.inl (fun V => by simpa only [horb, one_mul] using h (V * U))
    · exact Or.inr (fun V => by simpa only [horb, one_mul] using h (V * U))
  have hc := commute_of_nonzero_extremum A B (realDiagonal_hermitian x)
    (conjugate_hermitian _ (realDiagonal_hermitian y) U) hd he
  exact exists_perm_of_commute x y hx U hc

private theorem exists_signed_max [Nonempty n] (s : ℝ) (A B : Matrix n n ℂ) :
    ∃ U, ∀ V, s * orbitDet A B V ≤ s * orbitDet A B U := by
  have hcompact : IsCompact (unitary (Matrix n n ℂ) : Set (Matrix n n ℂ)) := by
    refine (isCompact_closedBall (0 : Matrix n n ℂ) 1).of_isClosed_subset isClosed_unitary ?_
    intro M hM
    rw [Metric.mem_closedBall, dist_zero_right, CStarRing.norm_of_mem_unitary hM]
  let f (M : Matrix n n ℂ) := s * (A + M * B * star M).det.re
  have hf : Continuous f := continuous_const.mul (Complex.continuous_re.comp (by fun_prop))
  obtain ⟨M, hM, hm⟩ := hcompact.exists_isMaxOn ⟨1, (unitary _).one_mem⟩ hf.continuousOn
  exact ⟨⟨M, hM⟩, fun V => hm V.property⟩

private theorem det_diag_midpoint (C : Matrix n n ℂ) (x : n → ℝ) (i : n) (hx : x i = 0)
    (t : ℝ) :
    (C + realDiagonal (Function.update x i t)).det.re +
      (C + realDiagonal (Function.update x i (-t))).det.re = 2 * (C + realDiagonal x).det.re := by
  let A := C + realDiagonal x
  let v (z : ℝ) (j : n) : ℂ := if j = i then (z : ℂ) else 0
  have hrow (z : ℝ) : C + realDiagonal (Function.update x i z) = A.updateRow i (A i + v z) := by
    ext j k
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · subst k
        simp [A, v, realDiagonal, hx]
      · simp [A, v, realDiagonal, hk, Ne.symm hk]
    · by_cases hjk : j = k
      · subst k
        simp [A, realDiagonal, hj]
      · simp [A, realDiagonal, hjk, Matrix.updateRow_ne hj]
  have hs : (A i + v t) + (A i + v (-t)) = (2 : ℂ) • A i := by
    funext j
    by_cases hj : j = i
    · simp [v, hj, smul_eq_mul]
      ring
    · simp [v, hj, smul_eq_mul, two_mul]
  have h := Matrix.det_updateRow_add A i (A i + v t) (A i + v (-t))
  rw [hs, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self] at h
  rw [hrow t, hrow (-t)]
  simpa [A, Complex.mul_re] using (congrArg Complex.re h).symm

private theorem exists_signed_det_pos_near_zero (C : Matrix n n ℂ) (hC : C.IsHermitian)
    (hzero : C.det = 0) (s : ℝ) (hs : s ≠ 0) (r : ℝ) (hr : 0 < r) :
    ∃ z : n → ℝ, (∀ i, |z i| < r) ∧ 0 < s * (C + realDiagonal z).det.re := by
  classical
  let f (z : n → ℝ) := s * (C + realDiagonal z).det.re
  change ∃ z : n → ℝ, (∀ i, |z i| < r) ∧ 0 < f z
  by_contra! h
  have hconst (z : n → ℝ) (hz : ∀ i, |z i| < r) : f z = 0 := by
    let w (T : Finset n) (i : n) := if i ∈ T then z i else 0
    have hw (T : Finset n) (i : n) : |w T i| < r := by
      by_cases hi : i ∈ T <;> simp [w, hi, hz, hr]
    have hT (T : Finset n) : f (w T) = 0 := by
      induction T using Finset.induction_on with
      | empty => simp [f, w, realDiagonal, hzero]
      | @insert i T hi ih =>
        have hwi : w T i = 0 := by simp [w, hi]
        have hpos : Function.update (w T) i (z i) = w (insert i T) := by
          ext j
          by_cases hj : j = i <;> simp [w, hj]
        have hneg (j : n) : |Function.update (w T) i (-z i) j| < r := by
          by_cases hj : j = i
          · subst j
            simpa using hz i
          · rw [Function.update_of_ne hj]
            exact hw T j
        have hm : f (Function.update (w T) i (z i)) + f (Function.update (w T) i (-z i)) =
            2 * f (w T) := by
          dsimp only [f]
          rw [← mul_add, det_diag_midpoint C (w T) i hwi (z i)]
          ring
        rw [hpos, ih, mul_zero] at hm
        have h₁ := h (w (insert i T)) (hw (insert i T))
        have h₂ := h (Function.update (w T) i (-z i)) hneg
        linarith
    have he : w Finset.univ = z := by ext i; simp [w]
    exact he ▸ hT Finset.univ
  let p := (-C).charpoly
  let excluded := ((↑) : ℝ → ℂ) ⁻¹' {z | p.IsRoot z}
  have hp : p ≠ 0 := (Matrix.charpoly_monic (-C)).ne_zero
  have hd : Dense excludedᶜ :=
    ((Polynomial.finite_setOfPred_isRoot hp).preimage Complex.ofReal_injective.injOn).countable.dense_compl ℝ
  obtain ⟨t, ht, htr⟩ := hd.exists_mem_open isOpen_Ioo
    (show (Set.Ioo 0 r).Nonempty from ⟨r / 2, by constructor <;> linarith⟩)
  have hsmall (i : n) : |(fun _ : n => t) i| < r := by
    simpa [abs_of_pos htr.1] using htr.2
  have hf := hconst (fun _ => t) hsmall
  change s * (C + realDiagonal (fun _ => t)).det.re = 0 at hf
  have htre := (mul_eq_zero.mp hf).resolve_left hs
  have hreal := coe_det_re (hC.add (realDiagonal_hermitian (fun _ => t)))
  have hdet : (C + realDiagonal (fun _ => t)).det = 0 := by
    rw [← hreal, htre, Complex.ofReal_zero]
  apply ht
  change (-C).charpoly.eval (t : ℂ) = 0
  rw [Matrix.eval_charpoly, sub_neg_eq_add, add_comm]
  exact hdet

omit [DecidableEq n] in
private theorem continuous_permProduct (y : n → ℝ) (σ : Equiv.Perm n) :
    Continuous (fun x => permProduct x y σ) := by
  unfold permProduct
  exact continuous_finsetProd _ (fun i _ => (continuous_apply i).add continuous_const)

omit [Fintype n] in
private theorem continuous_realDiagonal : Continuous (realDiagonal : (n → ℝ) → Matrix n n ℂ) := by
  exact (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)).matrix_diagonal

private theorem continuous_orbitDet (y : n → ℝ) (U : unitary (Matrix n n ℂ)) :
    Continuous (fun x => orbitDet (realDiagonal x) (realDiagonal y) U) :=
  Complex.continuous_re.comp (continuous_realDiagonal.add continuous_const).matrix_det

omit [Fintype n] in
private theorem realDiagonal_add (x z : n → ℝ) :
    realDiagonal (x + z) = realDiagonal x + realDiagonal z := by
  simp [realDiagonal, Pi.add_apply, Complex.ofReal_add]

omit [DecidableEq n] in
private theorem isOpen_injective_real : IsOpen {x : n → ℝ | Function.Injective x} := by
  let P := {p : n × n // p.1 ≠ p.2}
  have he : {x : n → ℝ | Function.Injective x} =
      ⋂ p : P, {x | x p.val.1 ≠ x p.val.2} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h p he
      exact p.property (h he)
    · intro h i j he
      by_contra hn
      exact h ⟨(i, j), hn⟩ he
  rw [he]
  exact isOpen_iInter_of_finite (fun p => isOpen_ne_fun (continuous_apply p.val.1) (continuous_apply p.val.2))

private theorem exists_perm_of_signed_max (s : ℝ) (hs : s ≠ 0) (x y : n → ℝ)
    (hx : Function.Injective x) (U : unitary (Matrix n n ℂ))
    (hn : s * orbitDet (realDiagonal x) (realDiagonal y) U ≠ 0)
    (hU : ∀ V, s * orbitDet (realDiagonal x) (realDiagonal y) V ≤
      s * orbitDet (realDiagonal x) (realDiagonal y) U) :
    ∃ σ, orbitDet (realDiagonal x) (realDiagonal y) U = permProduct x y σ := by
  refine exists_perm_of_nonzero_extremum x y hx U (fun hz => hn (by rw [hz, mul_zero])) ?_
  rcases lt_or_gt_of_ne hs with hn | hp
  · left
    intro V
    by_contra! h
    exact (not_lt_of_ge (hU V)) (mul_lt_mul_of_neg_left h hn)
  · right
    intro V
    by_contra! h
    exact (not_lt_of_ge (hU V)) (mul_lt_mul_of_pos_left h hp)

private theorem exists_signed_bound_of_injective [Nonempty n] (s : ℝ) (hs : s ≠ 0)
    (x y : n → ℝ) (hx : Function.Injective x) (U : unitary (Matrix n n ℂ)) :
    ∃ σ, s * orbitDet (realDiagonal x) (realDiagonal y) U ≤ s * permProduct x y σ := by
  classical
  by_contra! h
  obtain ⟨M, hM⟩ := exists_signed_max s (realDiagonal x) (realDiagonal y)
  have hlt (σ : Equiv.Perm n) :
      s * permProduct x y σ < s * orbitDet (realDiagonal x) (realDiagonal y) M :=
    (h σ).trans_le (hM U)
  have hzero : s * orbitDet (realDiagonal x) (realDiagonal y) M = 0 := by
    by_contra hn
    obtain ⟨σ, hσ⟩ := exists_perm_of_signed_max s hs x y hx M hn hM
    exact (hlt σ).ne (congrArg (s * ·) hσ.symm)
  let good := {a : n → ℝ | Function.Injective a} ∩ ⋂ σ, {a | s * permProduct a y σ < 0}
  have hg : IsOpen good := isOpen_injective_real.inter (isOpen_iInter_of_finite fun σ =>
    isOpen_lt (continuous_const.mul (continuous_permProduct y σ)) continuous_const)
  have hxg : x ∈ good := ⟨hx, Set.mem_iInter.mpr fun σ => by
    change s * permProduct x y σ < 0
    simpa only [hzero] using hlt σ⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hg x hxg
  let C := realDiagonal x + M.val * realDiagonal y * star M.val
  have hC : C.IsHermitian := (realDiagonal_hermitian x).add
    (conjugate_hermitian _ (realDiagonal_hermitian y) M)
  have hC0 : C.det = 0 := by
    have hre : C.det.re = 0 := (mul_eq_zero.mp hzero).resolve_left hs
    rw [← coe_det_re hC, hre, Complex.ofReal_zero]
  obtain ⟨z, hz, hpos⟩ := exists_signed_det_pos_near_zero C hC hC0 s hs r hr
  have hmem : x + z ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    simpa [Real.dist_eq, Pi.add_apply, add_sub_cancel_left] using hz i
  obtain ⟨hinj, hneg⟩ := hball hmem
  have hpos' : 0 < s * orbitDet (realDiagonal (x + z)) (realDiagonal y) M := by
    change 0 < s * (realDiagonal (x + z) + M.val * realDiagonal y * star M.val).det.re
    rw [realDiagonal_add]
    simpa only [C, add_right_comm (realDiagonal x) (M.val * realDiagonal y * star M.val)] using hpos
  obtain ⟨N, hN⟩ := exists_signed_max s (realDiagonal (x + z)) (realDiagonal y)
  have hnp := hpos'.trans_le (hN M)
  obtain ⟨σ, hσ⟩ := exists_perm_of_signed_max s hs (x + z) y hinj N hnp.ne' hN
  have hzσ : s * permProduct (x + z) y σ < 0 := Set.mem_iInter.mp hneg σ
  rw [← hσ] at hzσ
  exact (not_lt_of_ge hnp.le) hzσ

omit [DecidableEq n] in
private theorem dense_injective_real : Dense {x : n → ℝ | Function.Injective x} := by
  intro x
  let e (i : n) := ((Fintype.equivFin n i).val : ℝ)
  have he : Function.Injective e := by
    intro i j hij
    exact (Fintype.equivFin n).injective (Fin.ext (Nat.cast_injective hij))
  let excluded := Set.range (fun p : n × n => (x p.2 - x p.1) / (e p.1 - e p.2))
  have hd : Dense excludedᶜ := (Set.finite_range _).countable.dense_compl ℝ
  let q (t : ℝ) (i : n) := x i + t * e i
  have hq : Continuous q := continuous_pi fun _ => by unfold q; fun_prop
  have hsub : excludedᶜ ⊆ q ⁻¹' closure {x : n → ℝ | Function.Injective x} := by
    intro t ht
    apply subset_closure
    change Function.Injective (q t)
    intro i j h
    by_contra hij
    have hs : e i - e j ≠ 0 := sub_ne_zero.mpr (fun h => hij (he h))
    apply ht
    refine ⟨(i, j), (div_eq_iff hs).mpr ?_⟩
    dsimp [q] at h
    linear_combination -h
  have hc := closure_minimal hsub (isClosed_closure.preimage hq) (hd (0 : ℝ))
  change q 0 ∈ closure {x : n → ℝ | Function.Injective x} at hc
  simpa [q] using hc

private theorem exists_signed_bound [Nonempty n] (s : ℝ) (hs : s ≠ 0)
    (x y : n → ℝ) (U : unitary (Matrix n n ℂ)) :
    ∃ σ, s * orbitDet (realDiagonal x) (realDiagonal y) U ≤ s * permProduct x y σ := by
  let good := ⋃ σ, {a | s * orbitDet (realDiagonal a) (realDiagonal y) U ≤ s * permProduct a y σ}
  have hc : IsClosed good := isClosed_iUnion_of_finite fun σ => isClosed_le
    (continuous_const.mul (continuous_orbitDet y U)) (continuous_const.mul (continuous_permProduct y σ))
  have hsub : {a : n → ℝ | Function.Injective a} ⊆ good := by
    intro a ha
    exact Set.mem_iUnion.mpr (exists_signed_bound_of_injective s hs a y ha U)
  exact Set.mem_iUnion.mp (closure_minimal hsub hc (dense_injective_real x))

/-- Fiedler's two-sided determinant bound for arbitrary finite real spectra. -/
theorem exists_perm_bounds (x y : n → ℝ) (U : unitary (Matrix n n ℂ)) :
    ∃ σ τ, permProduct x y σ ≤ orbitDet (realDiagonal x) (realDiagonal y) U ∧
      orbitDet (realDiagonal x) (realDiagonal y) U ≤ permProduct x y τ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · let _ := hn
    exact ⟨1, 1, by simp [permProduct, orbitDet, Matrix.det_isEmpty]⟩
  · let _ := hn
    obtain ⟨σ, hσ⟩ := exists_signed_bound (-1) (by norm_num) x y U
    obtain ⟨τ, hτ⟩ := exists_signed_bound 1 (by norm_num) x y U
    exact ⟨σ, τ, by simpa using hσ, by simpa using hτ⟩

/-- The signed Leibniz mean for real spectra is the corresponding Hermitian determinant. -/
theorem weighted_permProduct_eq_orbitDet (x y : n → ℝ) (U : unitary (Matrix n n ℂ)) :
    (∑ σ, weight U σ * permProduct x y σ) = orbitDet (realDiagonal x) (realDiagonal y) U := by
  classical
  let Z := realDiagonal x * U.val + U.val * realDiagonal y
  have hu : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
  have hZ : Z * star U.val = realDiagonal x + U.val * realDiagonal y * star U.val := by
    dsimp [Z]
    rw [Matrix.add_mul, Matrix.mul_assoc (realDiagonal x) U.val, hu, Matrix.mul_one]
  have he (i j : n) : Z i j = ((x i + y j : ℝ) : ℂ) * U.val i j := by
    simp only [Z, realDiagonal, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Complex.ofReal_add]
    ring
  rw [orbitDet, ← hZ, Matrix.det_mul, ← Matrix.det_transpose Z,
    Matrix.det_apply', Finset.sum_mul, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [Matrix.transpose_apply, he, Finset.prod_mul_distrib]
  have hp : (∏ i, ((x i + y (σ i) : ℝ) : ℂ)) = (permProduct x y σ : ℂ) :=
    (Complex.ofReal_prod _ _).symm
  rw [hp]
  unfold weight
  rw [show ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ((permProduct x y σ : ℂ) * ∏ i, U.val i (σ i)) * (star U.val).det =
        (permProduct x y σ : ℂ) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det) by ring]
  simp [Complex.mul_re, mul_comm]

/-- The real additive spectra satisfy the two signed permutation support inequalities. -/
theorem exists_weighted_perm_bounds (x y : n → ℝ) (U : unitary (Matrix n n ℂ)) :
    ∃ σ τ, permProduct x y σ ≤ (∑ π, weight U π * permProduct x y π) ∧
      (∑ π, weight U π * permProduct x y π) ≤ permProduct x y τ := by
  rw [weighted_permProduct_eq_orbitDet]
  exact exists_perm_bounds x y U

/-- Real products through two coordinates satisfy the signed permutation interval. -/
theorem exists_factored_perm_bounds (L : Matrix n (Fin 2) ℝ) (R : Matrix (Fin 2) n ℝ)
    (U : unitary (Matrix n n ℂ)) :
    let p (σ : Equiv.Perm n) := ∏ i, (L * R) i (σ i)
    ∃ σ τ, p σ ≤ (∑ π, weight U π * p π) ∧ (∑ π, weight U π * p π) ≤ p τ := by
  classical
  intro p
  by_cases hl : ∃ i, L i 0 = 0 ∧ L i 1 = 0
  · obtain ⟨i, h0, h1⟩ := hl
    have hp (σ : Equiv.Perm n) : p σ = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1])
    exact ⟨1, 1, by simp [hp]⟩
  by_cases hr : ∃ j, R 0 j = 0 ∧ R 1 j = 0
  · obtain ⟨j, h0, h1⟩ := hr
    have hp (σ : Equiv.Perm n) : p σ = 0 := by
      obtain ⟨i, hi⟩ := σ.surjective j
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [Matrix.mul_apply, Fin.sum_univ_two, hi, h0, h1])
    exact ⟨1, 1, by simp [hp]⟩
  let excluded := Set.range (fun j => -R 1 j / R 0 j) ∪ Set.range (fun i => L i 0 / L i 1)
  have he : excluded.Finite := (Set.finite_range _).union (Set.finite_range _)
  obtain ⟨t, ht⟩ := he.exists_notMem
  let b (i : n) := L i 0 - t * L i 1
  let r (j : n) := R 1 j + t * R 0 j
  have hb (i : n) : b i ≠ 0 := by
    intro hz
    by_cases hi : L i 1 = 0
    · exact hl ⟨i, by simpa [b, hi] using hz, hi⟩
    · exact ht (Or.inr ⟨i, (div_eq_iff hi).mpr (sub_eq_zero.mp hz)⟩)
  have hR (j : n) : r j ≠ 0 := by
    intro hz
    by_cases hj : R 0 j = 0
    · exact hr ⟨j, hj, by simpa [r, hj] using hz⟩
    · apply ht
      refine Or.inl ⟨j, (div_eq_iff hj).mpr ?_⟩
      dsimp [r] at hz
      linear_combination -hz
  let x (i : n) := L i 1 / b i
  let y (j : n) := R 0 j / r j
  let D := (∏ i, b i) * ∏ j, r j
  have hf (i j : n) : (L * R) i j = (b i * r j) * (x i + y j) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    dsimp only [x, y]
    field_simp [hb i, hR j]
    dsimp [b, r]
    ring
  have hp (σ : Equiv.Perm n) : p σ = D * permProduct x y σ := by
    change (∏ i, (L * R) i (σ i)) = _
    simp_rw [hf]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp σ r]
    rfl
  have hm : (∑ σ, weight U σ * p σ) = D * ∑ σ, weight U σ * permProduct x y σ := by
    simp_rw [hp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    ring
  obtain ⟨σ, τ, hσ, hτ⟩ := exists_weighted_perm_bounds x y U
  rcases le_total 0 D with hd | hd
  · exact ⟨σ, τ, by rw [hp, hm]; exact mul_le_mul_of_nonneg_left hσ hd,
      by rw [hp, hm]; exact mul_le_mul_of_nonneg_left hτ hd⟩
  · exact ⟨τ, σ, by rw [hp, hm]; exact mul_le_mul_of_nonpos_left hτ hd,
      by rw [hp, hm]; exact mul_le_mul_of_nonpos_left hσ hd⟩

omit [DecidableEq n] in
private theorem exists_real_two_factors (A : Matrix n n ℝ) (hA : A.rank ≤ 2) :
    ∃ (L : Matrix n (Fin 2) ℝ) (R : Matrix (Fin 2) n ℝ), A = L * R := by
  classical
  let W := LinearMap.range A.mulVecLin
  let B : Module.Basis (Fin A.rank) ℝ W := Module.finBasis ℝ W
  let v (j : n) : W := ⟨A.col j, by
    change A.col j ∈ LinearMap.range A.mulVecLin
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩⟩
  let L : Matrix n (Fin 2) ℝ := Matrix.of fun i k =>
    if hk : k.val < A.rank then (B ⟨k.val, hk⟩).val i else 0
  let R : Matrix (Fin 2) n ℝ := Matrix.of fun k j =>
    if hk : k.val < A.rank then B.repr (v j) ⟨k.val, hk⟩ else 0
  let e := Fin.castLEEmb hA
  refine ⟨L, R, ?_⟩
  ext i j
  have hs : (∑ k : Fin A.rank, (B k).val i * B.repr (v j) k) = A i j := by
    have h := congrArg (fun x : W => x.val i) (B.sum_repr (v j))
    change ((↑(∑ k, B.repr (v j) k • B k) : n → ℝ) i) = A i j at h
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at h
    exact (Finset.sum_congr rfl (fun k _ => mul_comm ((B k).val i) _)).trans h
  calc
    A i j = ∑ k : Fin A.rank, (B k).val i * B.repr (v j) k := hs.symm
    _ = ∑ k ∈ Finset.univ.map e, L i k * R k j := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro k _
      simp [L, R, e, Fin.castLEEmb]
    _ = (L * R) i j := by
      rw [Matrix.mul_apply]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have h : ¬ k.val < A.rank := by
        intro hlt
        exact hk (Finset.mem_map.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [L, h]

omit [DecidableEq n] in
private theorem real_rank_le_complex (A : Matrix n n ℝ) : A.rank ≤ (A.map Complex.ofReal).rank := by
  let V := LinearMap.range A.mulVecLin
  let W := LinearMap.range (A.map Complex.ofReal).mulVecLin
  let B : Module.Basis (Fin A.rank) ℝ V := Module.finBasis ℝ V
  let G (k : Fin A.rank) : W := ⟨fun i => ((B k).val i : ℂ), by
    obtain ⟨x, hx⟩ := (B k).property
    refine ⟨fun i => (x i : ℂ), ?_⟩
    ext i
    have hi : (∑ j, A i j * x j) = (B k).val i := congrFun hx i
    change (∑ j, (A i j : ℂ) * (x j : ℂ)) = ((B k).val i : ℂ)
    simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum]
    exact congrArg Complex.ofReal hi⟩
  have hG : LinearIndependent ℂ G := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc k
    have hp (i : n) : (∑ j, c j * ((B j).val i : ℂ)) = 0 := by
      have h := congrArg (fun w : W => w.val i) hc
      change ((↑(∑ j, c j • G j) : n → ℂ) i) = 0 at h
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at h
      exact h
    have hRe : ∑ j, (c j).re • B j = 0 := by
      apply Subtype.ext
      funext i
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        Submodule.coe_zero, Pi.zero_apply, smul_eq_mul]
      simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.zero_re] using congrArg Complex.re (hp i)
    have hIm : ∑ j, (c j).im • B j = 0 := by
      apply Subtype.ext
      funext i
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        Submodule.coe_zero, Pi.zero_apply, smul_eq_mul]
      simpa only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add, Complex.zero_im] using congrArg Complex.im (hp i)
    exact Complex.ext ((Fintype.linearIndependent_iff.mp B.linearIndependent) _ hRe k)
      ((Fintype.linearIndependent_iff.mp B.linearIndependent) _ hIm k)
  have h := hG.fintype_card_le_finrank
  change A.rank ≤ Module.finrank ℂ W
  simpa only [Fintype.card_fin] using h

/-- A finite real matrix of rank at most two satisfies the permutation interval. -/
theorem exists_real_matrix_perm_bounds (A : Matrix n n ℝ) (hA : A.rank ≤ 2)
    (U : unitary (Matrix n n ℂ)) :
    let p (σ : Equiv.Perm n) := ∏ i, A i (σ i)
    ∃ σ τ, p σ ≤ (∑ π, weight U π * p π) ∧ (∑ π, weight U π * p π) ≤ p τ := by
  obtain ⟨L, R, rfl⟩ := exists_real_two_factors A hA
  exact exists_factored_perm_bounds L R U

/-- The same bound for a rank-at-most-two complex matrix whose entries are real. -/
theorem exists_real_entry_perm_bounds (A : Matrix n n ℂ) (hA : A.rank ≤ 2)
    (hreal : ∀ i j, (A i j).im = 0) (U : unitary (Matrix n n ℂ)) :
    let p (σ : Equiv.Perm n) := (∏ i, A i (σ i)).re
    ∃ σ τ, p σ ≤ (∑ π, weight U π * p π) ∧ (∑ π, weight U π * p π) ≤ p τ := by
  let B := A.map Complex.re
  have he : B.map Complex.ofReal = A := by
    ext i j
    apply Complex.ext <;> simp [B, hreal]
  have hr : B.rank ≤ 2 := (real_rank_le_complex B).trans (he ▸ hA)
  have hp (σ : Equiv.Perm n) : (∏ i, A i (σ i)).re = ∏ i, B i (σ i) := by
    rw [← he]
    change (∏ i, (B i (σ i) : ℂ)).re = _
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  dsimp only
  simp_rw [hp]
  exact exists_real_matrix_perm_bounds B hr U

end OMA.MDO4.HermitianInterval
