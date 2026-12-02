import MDO4.Closure
import Mathlib.Analysis.Matrix.Order
import Mathlib.RingTheory.MatrixPolynomialAlgebra

/-! The lifted support tests suffice on a dense, unconstrained Cayley family. -/

namespace OMA.MDO4.RationalUnitary

open scoped BigOperators ComplexConjugate ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem cayley_det_units (K : Matrix n n ℂ) (h : star K = -K) :
    IsUnit ((1 + K).det) ∧ IsUnit ((1 - K).det) := by
  have hp : ((1 : Matrix n n ℂ) + star K * K).PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self K)
  have he : (1 + K) * (1 - K) = 1 + star K * K := by rw [h]; noncomm_ring
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
  rw [← he, Matrix.det_mul] at hd
  exact IsUnit.mul_iff.mp hd

private theorem cayley_mem (K : Matrix n n ℂ) (h : star K = -K) :
    (1 + K)⁻¹ * (1 - K) ∈ unitary (Matrix n n ℂ) := by
  let A := 1 + K
  let B := 1 - K
  obtain ⟨ha, hb⟩ := cayley_det_units K h
  have hA : star A = B := by simp [A, B, h, sub_eq_add_neg]
  have hB : star B = A := by rw [← hA, star_star]
  have hi : star A⁻¹ = B⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv,
      ← Matrix.star_eq_conjTranspose, hA]
  have hcomm : B * A = A * B := by dsimp [A, B]; noncomm_ring
  apply Matrix.mem_unitaryGroup_iff.mpr
  change (A⁻¹ * B) * star (A⁻¹ * B) = 1
  rw [star_mul, hB, hi]
  calc
    (A⁻¹ * B) * (A * B⁻¹) = (A⁻¹ * (B * A)) * B⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hcomm, Matrix.nonsing_inv_mul_cancel_left _ _ ha, Matrix.mul_nonsing_inv _ hb]

private def skewPart (A : Matrix n n ℂ) : Matrix n n ℂ := A - star A

omit [Fintype n] [DecidableEq n] in
private theorem star_skewPart (A : Matrix n n ℂ) : star (skewPart A) = -skewPart A := by
  simp [skewPart, neg_sub]

/-- The Cayley transform of the skew-adjoint part of an arbitrary complex matrix. -/
noncomputable def cayleyOf (A : Matrix n n ℂ) : unitary (Matrix n n ℂ) :=
  ⟨(1 + skewPart A)⁻¹ * (1 - skewPart A), cayley_mem _ (star_skewPart A)⟩

private theorem cayley_chart (U : unitary (Matrix n n ℂ))
    (hU : IsUnit ((1 + U.val).det)) : ∃ A, cayleyOf A = U := by
  let L := 1 + U.val
  let R := 1 - U.val
  let K := R * L⁻¹
  have hKL : K * L = R := Matrix.nonsing_inv_mul_cancel_right _ _ hU
  have hcomm : L * R = R * L := by dsimp [L, R]; noncomm_ring
  have hLK : L * K = R := by
    change L * (R * L⁻¹) = R
    rw [← Matrix.mul_assoc, hcomm, Matrix.mul_nonsing_inv_cancel_right _ _ hU]
  have hu : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
  have hs := congrArg (fun X : Matrix n n ℂ => U.val * star X) hKL
  have hsk : L * star K = -R := by
    simp only [star_mul, ← Matrix.mul_assoc, L, R, star_add, star_sub, star_one,
      mul_add, mul_sub, mul_one, hu] at hs
    simpa only [L, R, neg_sub, add_mul, add_comm] using hs
  have hK : star K = -K := by
    have he : L * star K = L * (-K) := by rw [hsk, mul_neg, hLK]
    have hL : IsUnit L.det := hU
    simpa only [Matrix.nonsing_inv_mul_cancel_left L _ hL] using congrArg (fun X => L⁻¹ * X) he
  have hhalf : skewPart ((1 / 2 : ℝ) • K) = K := by
    simp only [skewPart, star_smul, star_trivial, hK, smul_neg, sub_neg_eq_add, ← add_smul]
    norm_num
  have hKU : (1 + K) * U.val = 1 - K := by
    have he : K + K * U.val = 1 - U.val := by simpa only [L, R, mul_add, mul_one] using hKL
    calc
      (1 + K) * U.val = (K + K * U.val) + U.val - K := by noncomm_ring
      _ = 1 - K := by rw [he]; noncomm_ring
  refine ⟨(1 / 2 : ℝ) • K, Subtype.ext ?_⟩
  change (1 + skewPart ((1 / 2 : ℝ) • K))⁻¹ * (1 - skewPart ((1 / 2 : ℝ) • K)) = U.val
  rw [hhalf, ← hKU, Matrix.nonsing_inv_mul_cancel_left _ _ (cayley_det_units K hK).1]

private theorem continuous_cayleyOf : Continuous (cayleyOf : Matrix n n ℂ → _) := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro A
  have hp : Continuous (fun B : Matrix n n ℂ => 1 + skewPart B) := by unfold skewPart; fun_prop
  have hm : Continuous (fun B : Matrix n n ℂ => 1 - skewPart B) := by unfold skewPart; fun_prop
  have hd := (cayley_det_units (skewPart A) (star_skewPart A)).1.ne_zero
  have hi : ContinuousAt Inv.inv (1 + skewPart A) := continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hd)
  have hs : ContinuousAt (fun B : Matrix n n ℂ => (1 + skewPart B)⁻¹) A :=
    ContinuousAt.comp' (f := fun B : Matrix n n ℂ => 1 + skewPart B) (x := A) hi hp.continuousAt
  exact hs.mul hm.continuousAt

/-- A matrix with freely specified Gaussian rational entries. -/
noncomputable def gaussianMatrix (q : n → n → ℚ × ℚ) : Matrix n n ℂ :=
  Matrix.of fun i => DenseNodes.gaussianNodes (q i)

omit [Fintype n] [DecidableEq n] in
private theorem gaussianMatrix_denseRange : DenseRange (@gaussianMatrix n) := by
  have hrat : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  have hc : DenseRange (fun z : ℚ × ℚ => (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.surjective.denseRange.comp (hrat.prodMap hrat)
      Complex.equivRealProdCLM.symm.continuous
  exact DenseRange.piMap (fun _ : n => DenseRange.piMap (fun _ : n => hc))

/-- Every Gaussian rational input produces a unitary by the Cayley transform. -/
noncomputable def rationalCayley (q : n → n → ℚ × ℚ) : unitary (Matrix n n ℂ) :=
  cayleyOf (gaussianMatrix q)

private noncomputable def phase (t : ℝ) : ℂ := (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I)

private theorem phase_den_ne (t : ℝ) : (1 - (t : ℂ) * Complex.I : ℂ) ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp [Complex.mul_re] at he

private theorem phase_num_ne (t : ℝ) : (1 + (t : ℂ) * Complex.I : ℂ) ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp [Complex.mul_re] at he

private theorem phase_injective : Function.Injective phase := by
  intro t u h
  have he := (div_eq_div_iff (phase_den_ne t) (phase_den_ne u)).mp h
  have hz : ((t : ℂ) - (u : ℂ)) * Complex.I = 0 := by
    linear_combination (1 / 2 : ℂ) * he
  exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right Complex.I_ne_zero))

private theorem phase_star_mul (t : ℝ) : star (phase t) * phase t = 1 := by
  simp only [phase, Complex.star_def, map_div₀, map_add, map_mul, map_sub, map_one,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  field_simp [phase_den_ne t, phase_num_ne t]

private noncomputable def rotated (U : unitary (Matrix n n ℂ)) (t : ℝ) : unitary (Matrix n n ℂ) :=
  ⟨phase t • U.val, Matrix.mem_unitaryGroup_iff'.mpr (by
    have hu : star U.val * U.val = 1 := Unitary.coe_star_mul_self U
    have ht : phase t * star (phase t) = 1 := (mul_comm _ _).trans (phase_star_mul t)
    simp only [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ht, hu, one_smul])⟩

private theorem rotated_continuous (U : unitary (Matrix n n ℂ)) : Continuous (rotated U) := by
  have h : Continuous phase := Continuous.div (by fun_prop) (by fun_prop) phase_den_ne
  exact (h.smul continuous_const).subtype_mk _

private theorem bad_phases_finite (U : unitary (Matrix n n ℂ)) :
    ({t : ℝ | (1 + (rotated U t).val).det = 0} : Set ℝ).Finite := by
  let A : Matrix n n (Polynomial ℂ) := 1 + (Polynomial.X : Polynomial ℂ) • U.val.map Polynomial.C
  let p := A.det
  have hp (z : ℂ) : p.eval z = (1 + z • U.val).det := by
    change Polynomial.evalRingHom z A.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [A, Matrix.smul_apply, smul_eq_mul, h] <;> exact mul_comm _ _
  have hp0 : p ≠ 0 := by
    intro h
    simpa [h] using hp 0
  have he : {t : ℝ | (1 + (rotated U t).val).det = 0} = phase ⁻¹' {z | p.IsRoot z} := by
    ext t
    simp [rotated, Polynomial.IsRoot, hp]
  rw [he]
  exact Set.Finite.preimage phase_injective.injOn (Polynomial.finite_setOfPred_isRoot hp0)

/-- Gaussian rational Cayley transforms are dense in the full unitary group. -/
theorem rational_cayley_denseRange : DenseRange (rationalCayley : (n → n → ℚ × ℚ) → _) := by
  intro U
  let target := closure (Set.range (rationalCayley : (n → n → ℚ × ℚ) → _))
  have hchart (V : unitary (Matrix n n ℂ)) (hV : (1 + V.val).det ≠ 0) : V ∈ target := by
    obtain ⟨A, rfl⟩ := cayley_chart V (isUnit_iff_ne_zero.mpr hV)
    apply closure_mono _ (mem_closure_image continuous_cayleyOf.continuousAt (gaussianMatrix_denseRange A))
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨q, rfl⟩
  let bad := {t : ℝ | (1 + (rotated U t).val).det = 0}
  have hd : Dense badᶜ := (bad_phases_finite U).countable.dense_compl ℝ
  have hsub : badᶜ ⊆ rotated U ⁻¹' target := fun t ht => hchart (rotated U t) ht
  have hclosed : IsClosed (rotated U ⁻¹' target) := isClosed_closure.preimage (rotated_continuous U)
  have h0 : rotated U 0 = U := Subtype.ext (by simp [rotated, phase])
  have hmem : rotated U 0 ∈ target := closure_minimal hsub hclosed (hd 0)
  simpa only [h0] using hmem

private theorem continuous_weight (σ : Equiv.Perm n) :
    Continuous (fun U : unitary (Matrix n n ℂ) => weight U σ) := by
  have hU : Continuous (fun U : unitary (Matrix n n ℂ) => U.val) := continuous_subtype_val
  have hp : Continuous (fun U : unitary (Matrix n n ℂ) => ∏ i, U.val i (σ i)) :=
    continuous_finsetProd _ (fun i _ => hU.matrix_elem i (σ i))
  have hd : Continuous (fun U : unitary (Matrix n n ℂ) => (star U.val).det) :=
    (continuous_star.comp hU).matrix_det
  exact Complex.continuous_re.comp ((continuous_const.mul hp).mul hd)

/-- For any fixed rows and score, support on the rational Cayley family suffices. -/
theorem support_of_rational_cayley
    (i j l : n) (c : n → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ)
    (h : ∀ q : n → n → ℚ × ℚ, DenseNodes.HasSupport (weight (rationalCayley q)) i j l c f)
    (U : unitary (Matrix n n ℂ)) : DenseNodes.HasSupport (weight U) i j l c f := by
  let v (σ : Equiv.Perm n) := f (DenseNodes.liftedVertex i j l c σ)
  let good := ⋃ s : Equiv.Perm n, {V : unitary (Matrix n n ℂ) | (∑ τ, weight V τ * v τ) ≤ v s}
  have hclosed : IsClosed good := isClosed_iUnion_of_finite (fun _ => isClosed_le
    (continuous_finsetSum _ (fun τ _ => (continuous_weight τ).mul continuous_const)) continuous_const)
  have hsub : Set.range rationalCayley ⊆ good := by
    rintro _ ⟨q, rfl⟩
    exact Set.mem_iUnion.mpr (h q)
  exact Set.mem_iUnion.mp (closure_minimal hsub hclosed (rational_cayley_denseRange U))

/-- H2 reduces to Gaussian rational nodes, scores, and unconstrained Cayley parameters. -/
theorem remaining_H2_iff_rational_cayley_support :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 ↔
      ∀ (n : Type) [Fintype n] [DecidableEq n], Fintype.card n = 4 →
        ∀ (qU : n → n → ℚ × ℚ) (i j l : n), i ≠ j → i ≠ l → j ≠ l →
          ∀ (q : n → ℚ × ℚ), Function.Injective q → ∀ a : Fin 4 → ℚ,
            DenseNodes.HasSupport (weight (rationalCayley qU)) i j l (DenseNodes.gaussianNodes q)
              (DenseNodes.coordinateFunctional (fun k => a k)) := by
  constructor
  · intro h n _ _ hn qU i j l hij hil hjl q hq a
    exact remaining_H2_iff_rational_support.mp h n hn (rationalCayley qU) i j l hij hil hjl q hq a
  · intro h
    apply remaining_H2_iff_rational_support.mpr
    intro n _ _ hn U i j l hij hil hjl q hq a
    exact support_of_rational_cayley i j l _ _ (fun qU => h n hn qU i j l hij hil hjl q hq a) U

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

/-- A Cayley transform from a Gaussian integer matrix and the denominator `d + 1`. -/
noncomputable def integerCayley (d : ℕ) (a : n → n → ℤ × ℤ) : unitary (Matrix n n ℂ) :=
  rationalCayley (fun i j => (((a i j).1 : ℚ) / ((d + 1 : ℕ) : ℚ),
    ((a i j).2 : ℚ) / ((d + 1 : ℕ) : ℚ)))

/-- Any Gaussian rational Cayley parameter has an equivalent integer representation. -/
theorem exists_integer_cayley (q : n → n → ℚ × ℚ) :
    ∃ d a, integerCayley d a = rationalCayley q := by
  classical
  let x : n × n × Bool → ℚ := fun p => if p.2.2 then (q p.1 p.2.1).1 else (q p.1 p.2.1).2
  obtain ⟨d, hd, h⟩ := common_denominator x
  let a (i j : n) := (Classical.choose (h (i, j, true)), Classical.choose (h (i, j, false)))
  refine ⟨d - 1, a, ?_⟩
  have he : d - 1 + 1 = d := by omega
  unfold integerCayley
  congr 1
  funext i j
  apply Prod.ext
  · simpa [a, x, he] using (Classical.choose_spec (h (i, j, true))).symm
  · simpa [a, x, he] using (Classical.choose_spec (h (i, j, false))).symm

/-- H2 is equivalent to support on unconstrained Gaussian integer matrices with
common positive denominators, distinct Gaussian rational nodes and rational scores. -/
theorem remaining_H2_iff_integer_cayley_support :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 ↔
      ∀ (n : Type) [Fintype n] [DecidableEq n], Fintype.card n = 4 →
        ∀ (d : ℕ) (A : n → n → ℤ × ℤ) (i j l : n), i ≠ j → i ≠ l → j ≠ l →
          ∀ (q : n → ℚ × ℚ), Function.Injective q → ∀ a : Fin 4 → ℚ,
            DenseNodes.HasSupport (weight (integerCayley d A)) i j l (DenseNodes.gaussianNodes q)
              (DenseNodes.coordinateFunctional (fun k => a k)) := by
  constructor
  · intro h n _ _ hn d A i j l hij hil hjl q hq a
    exact remaining_H2_iff_rational_support.mp h n hn (integerCayley d A) i j l hij hil hjl q hq a
  · intro h
    apply remaining_H2_iff_rational_cayley_support.mpr
    intro n _ _ hn qU i j l hij hil hjl q hq a
    obtain ⟨d, A, he⟩ := exists_integer_cayley qU
    rw [← he]
    exact h n hn d A i j l hij hil hjl q hq a

end OMA.MDO4.RationalUnitary
