import MDO4.RealSupport
import Mathlib.Analysis.Matrix.Order

/-! The real Cayley chart is dense in the weight data after row sign changes. -/

namespace OMA.MDO4.RealRational

open scoped BigOperators Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private def shiftedRows (M : Matrix n n ℝ) (d : n → ℝ) : Matrix n n ℝ :=
  1 + Matrix.diagonal d * M

private theorem shiftedRows_update_det (M : Matrix n n ℝ) (d : n → ℝ) (i : n)
    (hzero : d i = 0) (t : ℝ) :
    (shiftedRows M (Function.update d i t)).det =
      (shiftedRows M d).det + t * ((shiftedRows M d).updateRow i (M i)).det := by
  have h : shiftedRows M (Function.update d i t) =
      (shiftedRows M d).updateRow i (shiftedRows M d i + t • M i) := by
    ext k j
    by_cases hk : k = i
    · subst k
      simp [shiftedRows, Matrix.diagonal_mul, hzero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · simp [shiftedRows, Matrix.diagonal_mul, hk, Function.update_of_ne]
  rw [h, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

/-- Row signs can avoid the exceptional Cayley hyperplane for any real matrix. -/
theorem exists_signs_det_ne_zero (M : Matrix n n ℝ) :
    ∃ d : n → ℝ, (∀ i, d i = 1 ∨ d i = -1) ∧ (1 + Matrix.diagonal d * M).det ≠ 0 := by
  have h : ∀ S : Finset n, ∃ d : n → ℝ, (∀ i ∈ S, d i = 1 ∨ d i = -1) ∧
      (∀ i ∉ S, d i = 0) ∧ (shiftedRows M d).det ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp, by simp [shiftedRows]⟩
    | @insert i S hi ih =>
      obtain ⟨d, hd, hd₀, hdet⟩ := ih
      have hi₀ := hd₀ i hi
      have ht : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧
          (shiftedRows M (Function.update d i t)).det ≠ 0 := by
        by_cases hp : (shiftedRows M (Function.update d i 1)).det = 0
        · refine ⟨-1, Or.inr rfl, fun hm => hdet ?_⟩
          rw [shiftedRows_update_det M d i hi₀] at hp hm
          linarith
        · exact ⟨1, Or.inl rfl, hp⟩
      obtain ⟨t, ht, ht'⟩ := ht
      refine ⟨Function.update d i t, ?_, ?_, ht'⟩
      · intro k hk
        by_cases he : k = i
        · subst k
          simpa using ht
        · rw [Function.update_of_ne he]
          exact hd _ ((Finset.mem_insert.mp hk).resolve_left he)
      · intro k hk
        have hne : k ≠ i := fun he => hk (he ▸ Finset.mem_insert_self i S)
        rw [Function.update_of_ne hne]
        exact hd₀ _ (fun hmem => hk (Finset.mem_insert_of_mem hmem))
  obtain ⟨d, hd, _, hdet⟩ := h Finset.univ
  exact ⟨d, fun i => hd i (Finset.mem_univ i), hdet⟩

private theorem cayley_det_units (K : Matrix n n ℝ) (h : K.transpose = -K) :
    IsUnit ((1 + K).det) ∧ IsUnit ((1 - K).det) := by
  have hp : ((1 : Matrix n n ℝ) + K.transpose * K).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial K]
    exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self K)
  have he : (1 + K) * (1 - K) = 1 + K.transpose * K := by rw [h]; noncomm_ring
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
  rw [← he, Matrix.det_mul] at hd
  exact IsUnit.mul_iff.mp hd

private theorem cayley_mem (K : Matrix n n ℝ) (h : K.transpose = -K) :
    (1 + K)⁻¹ * (1 - K) ∈ Matrix.orthogonalGroup n ℝ := by
  let A := 1 + K
  let B := 1 - K
  obtain ⟨ha, hb⟩ := cayley_det_units K h
  have hA : A.transpose = B := by simp [A, B, h, sub_eq_add_neg]
  have hB : B.transpose = A := by rw [← hA, Matrix.transpose_transpose]
  have hcomm : B * A = A * B := by dsimp [A, B]; noncomm_ring
  apply (Matrix.mem_orthogonalGroup_iff n ℝ).mpr
  change (A⁻¹ * B) * (A⁻¹ * B).transpose = 1
  rw [Matrix.transpose_mul, hB, Matrix.transpose_nonsing_inv, hA]
  calc
    (A⁻¹ * B) * (A * B⁻¹) = (A⁻¹ * (B * A)) * B⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hcomm, Matrix.nonsing_inv_mul_cancel_left _ _ ha, Matrix.mul_nonsing_inv _ hb]

private def skewPart (A : Matrix n n ℝ) : Matrix n n ℝ := A - A.transpose

omit [Fintype n] [DecidableEq n] in
private theorem transpose_skewPart (A : Matrix n n ℝ) : (skewPart A).transpose = -skewPart A := by
  simp [skewPart, neg_sub]

/-- The Cayley transform of a real matrix's skew part. -/
noncomputable def cayleyOf (A : Matrix n n ℝ) : Matrix.orthogonalGroup n ℝ :=
  ⟨(1 + skewPart A)⁻¹ * (1 - skewPart A), cayley_mem _ (transpose_skewPart A)⟩

private theorem cayley_chart (O : Matrix.orthogonalGroup n ℝ)
    (hO : IsUnit ((1 + O.val).det)) : ∃ A, cayleyOf A = O := by
  let L := 1 + O.val
  let R := 1 - O.val
  let K := R * L⁻¹
  have hKL : K * L = R := Matrix.nonsing_inv_mul_cancel_right _ _ hO
  have hcomm : L * R = R * L := by dsimp [L, R]; noncomm_ring
  have hLK : L * K = R := by
    change L * (R * L⁻¹) = R
    rw [← Matrix.mul_assoc, hcomm, Matrix.mul_nonsing_inv_cancel_right _ _ hO]
  have hu : O.val * O.val.transpose = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).mp O.property
  have hs := congrArg (fun X : Matrix n n ℝ => O.val * X.transpose) hKL
  have hsk : L * K.transpose = -R := by
    simp only [Matrix.transpose_mul, ← Matrix.mul_assoc, L, R, Matrix.transpose_add,
      Matrix.transpose_sub, Matrix.transpose_one, mul_add, mul_sub, mul_one, hu] at hs
    simpa only [L, R, neg_sub, add_mul, add_comm] using hs
  have hK : K.transpose = -K := by
    have he : L * K.transpose = L * (-K) := by rw [hsk, mul_neg, hLK]
    have hL : IsUnit L.det := hO
    simpa only [Matrix.nonsing_inv_mul_cancel_left L _ hL] using congrArg (fun X => L⁻¹ * X) he
  have hhalf : skewPart ((1 / 2 : ℝ) • K) = K := by
    simp only [skewPart, Matrix.transpose_smul, hK, smul_neg, sub_neg_eq_add, ← add_smul]
    norm_num
  have hKU : (1 + K) * O.val = 1 - K := by
    have he : K + K * O.val = 1 - O.val := by simpa only [L, R, mul_add, mul_one] using hKL
    calc
      (1 + K) * O.val = (K + K * O.val) + O.val - K := by noncomm_ring
      _ = 1 - K := by rw [he]; noncomm_ring
  refine ⟨(1 / 2 : ℝ) • K, Subtype.ext ?_⟩
  change (1 + skewPart ((1 / 2 : ℝ) • K))⁻¹ * (1 - skewPart ((1 / 2 : ℝ) • K)) = O.val
  rw [hhalf, ← hKU, Matrix.nonsing_inv_mul_cancel_left _ _ (cayley_det_units K hK).1]

private theorem continuous_cayleyOf : Continuous (cayleyOf : Matrix n n ℝ → _) := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro A
  have hp : Continuous (fun B : Matrix n n ℝ => 1 + skewPart B) := by unfold skewPart; fun_prop
  have hm : Continuous (fun B : Matrix n n ℝ => 1 - skewPart B) := by unfold skewPart; fun_prop
  have hd := (cayley_det_units (skewPart A) (transpose_skewPart A)).1.ne_zero
  have hi : ContinuousAt Inv.inv (1 + skewPart A) := continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hd)
  have hs : ContinuousAt (fun B : Matrix n n ℝ => (1 + skewPart B)⁻¹) A :=
    ContinuousAt.comp' (f := fun B : Matrix n n ℝ => 1 + skewPart B) (x := A) hi hp.continuousAt
  exact hs.mul hm.continuousAt

private def rationalMatrix (q : Matrix n n ℚ) : Matrix n n ℝ := fun i j => (q i j : ℝ)

omit [Fintype n] [DecidableEq n] in
private theorem rationalMatrix_denseRange : DenseRange (@rationalMatrix n) := by
  exact DenseRange.piMap (fun _ : n => DenseRange.piMap (fun _ : n => Rat.denseRange_cast))

/-- Real rational input to the skew Cayley chart. -/
noncomputable def rationalCayley (q : Matrix n n ℚ) : Matrix.orthogonalGroup n ℝ :=
  cayleyOf (rationalMatrix q)

private theorem common_denominator {ι : Type*} [Fintype ι] (x : ι → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ a : ℤ, x i = (a : ℚ) / (d : ℚ) := by
  classical
  let d := ∏ i, (x i).den
  have hd : 0 < d := Finset.prod_pos (fun i _ => (x i).den_pos)
  refine ⟨d, hd, fun i => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j => (x j).den) (Finset.mem_univ i)
  change d = (x i).den * k at hk
  have hk0 : k ≠ 0 := by
    intro h
    simp only [h, mul_zero] at hk
    exact hd.ne' hk
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
  have hden : ((x i).den : ℚ) ≠ 0 := by exact_mod_cast (x i).den_ne_zero
  refine ⟨(x i).num * (k : ℤ), ?_⟩
  calc
    x i = ((x i).num : ℚ) / ((x i).den : ℚ) := (x i).num_div_den.symm
    _ = (((x i).num * (k : ℤ) : ℤ) : ℚ) / d := by
      rw [hk, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      field_simp [hden, hkq]

/-- Cayley input `(A - Aᵀ) / (d + 1)` with freely chosen integral entries of `A`. -/
noncomputable def integerCayley (d : ℕ) (A : Matrix n n ℤ) : Matrix.orthogonalGroup n ℝ :=
  rationalCayley (fun i j => (A i j : ℚ) / ((d + 1 : ℕ) : ℚ))

/-- The chart parameter is the integral skew part divided by the positive denominator. -/
theorem integer_cayley_val (d : ℕ) (A : Matrix n n ℤ) :
    let K : Matrix n n ℝ := fun i j => ((A i j - A j i : ℤ) : ℝ) / ((d + 1 : ℕ) : ℝ)
    (integerCayley d A).val = (1 + K)⁻¹ * (1 - K) := by
  dsimp only [integerCayley, rationalCayley, cayleyOf]
  have h : skewPart (rationalMatrix (fun i j => (A i j : ℚ) / ((d + 1 : ℕ) : ℚ))) =
      (fun i j => ((A i j - A j i : ℤ) : ℝ) / ((d + 1 : ℕ) : ℝ) : Matrix n n ℝ) := by
    ext i j
    simp only [skewPart, rationalMatrix, Matrix.sub_apply, Matrix.transpose_apply,
      Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Int.cast_sub, sub_div]
  rw [h]

/-- Integer Cayley transforms solve the equation for the two unscaled real pencils. -/
theorem integer_cayley_pencils (d : ℕ) (A : Matrix n n ℤ) :
    let S : Matrix n n ℝ := fun i j => ((A i j - A j i : ℤ) : ℝ)
    let D : Matrix n n ℝ := ((d + 1 : ℕ) : ℝ) • (1 : Matrix n n ℝ)
    (D + S).det ≠ 0 ∧ (D + S) * (integerCayley d A).val = D - S := by
  let e : ℝ := ((d + 1 : ℕ) : ℝ)
  let S : Matrix n n ℝ := fun i j => ((A i j - A j i : ℤ) : ℝ)
  let K : Matrix n n ℝ := fun i j => S i j / e
  change (e • (1 : Matrix n n ℝ) + S).det ≠ 0 ∧
    (e • (1 : Matrix n n ℝ) + S) * (integerCayley d A).val = e • (1 : Matrix n n ℝ) - S
  have he : e ≠ 0 := by dsimp [e]; positivity
  have hscale : e • K = S := by
    ext i j
    change e * (S i j / e) = S i j
    field_simp [he]
  have hK : K.transpose = -K := by
    ext i j
    change ((A j i - A i j : ℤ) : ℝ) / e = -(((A i j - A j i : ℤ) : ℝ) / e)
    push_cast
    ring
  have hplus : e • (1 : Matrix n n ℝ) + S = e • (1 + K) := by rw [smul_add, hscale]
  have hminus : e • (1 : Matrix n n ℝ) - S = e • (1 - K) := by rw [smul_sub, hscale]
  have hunit := (cayley_det_units K hK).1
  have hC : (integerCayley d A).val = (1 + K)⁻¹ * (1 - K) := integer_cayley_val d A
  constructor
  · rw [hplus, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ he) hunit.ne_zero
  · rw [hplus, hminus, hC, Matrix.smul_mul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]

/-- The real rational chart inputs have common-denominator presentations. -/
theorem exists_integer_cayley (q : Matrix n n ℚ) : ∃ d A, integerCayley d A = rationalCayley q := by
  classical
  let x : n × n → ℚ := fun p => q p.1 p.2
  obtain ⟨d, hd, h⟩ := common_denominator x
  let A : Matrix n n ℤ := fun i j => Classical.choose (h (i, j))
  refine ⟨d - 1, A, ?_⟩
  have he : d - 1 + 1 = d := by omega
  unfold integerCayley
  congr 1
  funext i j
  simpa [x, A, he] using (Classical.choose_spec (h (i, j))).symm

/-- Every regular real orthogonal matrix is in the closure of the integer chart. -/
theorem chart_mem_closure_integer_cayley (O : Matrix.orthogonalGroup n ℝ)
    (hO : (1 + O.val).det ≠ 0) :
    O ∈ closure (Set.range fun dA : ℕ × Matrix n n ℤ => integerCayley dA.1 dA.2) := by
  obtain ⟨A, rfl⟩ := cayley_chart O (isUnit_iff_ne_zero.mpr hO)
  apply closure_mono _ (mem_closure_image continuous_cayleyOf.continuousAt (rationalMatrix_denseRange A))
  rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
  obtain ⟨d, B, he⟩ := exists_integer_cayley q
  exact ⟨(d, B), he⟩

private def signedRows (O : Matrix.orthogonalGroup n ℝ) (d : n → ℝ)
    (h : ∀ i, d i = 1 ∨ d i = -1) : Matrix.orthogonalGroup n ℝ := by
  refine ⟨Matrix.diagonal d * O.val, (Matrix.mem_orthogonalGroup_iff n ℝ).mpr ?_⟩
  have hD : Matrix.diagonal d * Matrix.diagonal d = 1 := by
    have hs : (fun i => d i * d i) = fun _ => (1 : ℝ) := funext fun i => by
      rcases h i with he | he <;> rw [he] <;> norm_num
    rw [Matrix.diagonal_mul_diagonal, hs, Matrix.diagonal_one]
  have hO : O.val * O.val.transpose = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).mp O.property
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc O.val, hO, Matrix.one_mul, hD]

private theorem continuous_real_weights :
    Continuous (fun O : Matrix.orthogonalGroup n ℝ => weight (complexOrthogonal O)) := by
  have hval : Continuous (fun O : Matrix.orthogonalGroup n ℝ => (complexOrthogonal O).val) :=
    (continuous_subtype_val : Continuous (fun O : Matrix.orthogonalGroup n ℝ => O.val)).matrix_map
      Complex.continuous_ofReal
  apply continuous_pi
  intro σ
  have hp : Continuous (fun O : Matrix.orthogonalGroup n ℝ => ∏ i, (complexOrthogonal O).val i (σ i)) :=
    continuous_finsetProd _ (fun i _ => hval.matrix_elem i (σ i))
  have hd : Continuous (fun O : Matrix.orthogonalGroup n ℝ => (star (complexOrthogonal O).val).det) :=
    (continuous_star.comp hval).matrix_det
  exact Complex.continuous_re.comp ((continuous_const.mul hp).mul hd)

/-- Every real orthogonal weight array is a limit of real integer-input Cayley weight arrays. -/
theorem weight_mem_closure_integer_cayley (O : Matrix.orthogonalGroup n ℝ) :
    weight (complexOrthogonal O) ∈ closure (Set.range fun dA : ℕ × Matrix n n ℤ =>
      weight (complexOrthogonal (integerCayley dA.1 dA.2))) := by
  obtain ⟨d, hd, hdet⟩ := exists_signs_det_ne_zero O.val
  let V := signedRows O d hd
  have hreg : (1 + V.val).det ≠ 0 := hdet
  have hw : weight (complexOrthogonal V) = weight (complexOrthogonal O) := by
    funext σ
    apply weight_eq_of_phase_gauge (complexOrthogonal O) (complexOrthogonal V)
      (fun i => (d i : ℂ)) (fun _ => 1)
    · intro i
      rcases hd i with he | he <;> simp [he]
    · simp
    · intro i j
      change ((Matrix.diagonal d * O.val) i j : ℂ) = (d i : ℂ) * (O.val i j : ℂ) * 1
      simp [Matrix.diagonal_mul]
  rw [← hw]
  apply closure_mono _ (mem_closure_image continuous_real_weights.continuousAt
    (chart_mem_closure_integer_cayley V hreg))
  rintro _ ⟨_, ⟨dA, rfl⟩, rfl⟩
  exact ⟨dA, rfl⟩

/-- For fixed nodes and score, it suffices to test integer-input real Cayley transforms. -/
theorem support_of_real_integer_cayley
    (i j l : n) (c : n → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ)
    (h : ∀ (d : ℕ) (A : Matrix n n ℤ),
      DenseNodes.HasSupport (weight (complexOrthogonal (integerCayley d A))) i j l c f)
    (O : Matrix.orthogonalGroup n ℝ) : DenseNodes.HasSupport (weight (complexOrthogonal O)) i j l c f := by
  let v (σ : Equiv.Perm n) := f (DenseNodes.liftedVertex i j l c σ)
  let good := ⋃ s : Equiv.Perm n, {w : Equiv.Perm n → ℝ | (∑ τ, w τ * v τ) ≤ v s}
  have hclosed : IsClosed good := isClosed_iUnion_of_finite (fun _ => isClosed_le
    (continuous_finsetSum _ (fun τ _ => (continuous_apply τ).mul continuous_const)) continuous_const)
  have hsub : Set.range (fun dA : ℕ × Matrix n n ℤ => weight (complexOrthogonal
      (integerCayley dA.1 dA.2))) ⊆ good := by
    rintro _ ⟨dA, rfl⟩
    exact Set.mem_iUnion.mpr (h dA.1 dA.2)
  exact Set.mem_iUnion.mp (closure_minimal hsub hclosed (weight_mem_closure_integer_cayley O))

/-- Exact H2 tests on real skew Cayley inputs, Gaussian rational nodes and rational scores. -/
theorem remaining_H2_iff_real_integer_cayley_support :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 ↔
    ∀ (n : Type) [Fintype n] [DecidableEq n], Fintype.card n = 4 →
      ∀ (d : ℕ) (A : Matrix n n ℤ) (i j l : n), i ≠ j → i ≠ l → j ≠ l →
        ∀ q : n → ℚ × ℚ, Function.Injective q → ∀ a : Fin 4 → ℚ,
          DenseNodes.HasSupport (weight (complexOrthogonal (integerCayley d A))) i j l
            (DenseNodes.gaussianNodes q) (DenseNodes.coordinateFunctional (fun k => a k)) := by
  rw [remaining_H2_iff_real_rational_support]
  constructor
  · intro h n _ _ hn d A i j l hij hil hjl q hq a
    exact h n hn (integerCayley d A) i j l hij hil hjl q hq a
  · intro h n _ _ hn O i j l hij hil hjl q hq a
    exact support_of_real_integer_cayley i j l _ _ (fun d A => h n hn d A i j l hij hil hjl q hq a) O

end OMA.MDO4.RealRational
