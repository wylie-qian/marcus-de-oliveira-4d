import MDO4.Closure
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The four-dimensional problem in terms of support of permutation products of
complex matrices of rank at most two. -/

namespace OMA.MDO4.RankTwoSupport

open scoped BigOperators Matrix

/-- The real part of the permutation product, with one entry from each row. -/
noncomputable def score (A : Matrix (Fin 4) (Fin 4) ℂ) (σ : Equiv.Perm (Fin 4)) : ℝ :=
  (∏ i, A i (σ i)).re

/-- A vertex witnesses that the real weighted score lies below the support maximum. -/
def HasSupport (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (A : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∃ s, (∑ σ, weight U σ * score A σ) ≤ score A s

/-- Real permutation-product support for all complex matrices of rank at most two. -/
def Universal : Prop :=
  ∀ (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (A : Matrix (Fin 4) (Fin 4) ℂ),
    A.rank ≤ 2 → HasSupport U A

private def reindexUnitary {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) (U : unitary (Matrix n n ℂ)) : unitary (Matrix m m ℂ) := by
  refine ⟨U.val.submatrix e e, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  change U.val.submatrix e e * (star U.val).submatrix e e = 1
  have h : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
  rw [Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]

private theorem weight_reindex {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) (U : unitary (Matrix n n ℂ)) (σ : Equiv.Perm m) :
    weight (reindexUnitary e U) σ = weight U (e.permCongr σ) := by
  have hprod : (∏ i, U.val (e i) (e (σ i))) = ∏ i, U.val i (e.permCongr σ i) := by
    simpa using Equiv.prod_comp e (fun i => U.val i (e.permCongr σ i))
  unfold weight
  change ((_ : ℂ) * (∏ i, U.val (e i) (e (σ i))) *
    ((star U.val).submatrix e e).det).re = _
  rw [hprod, Matrix.det_submatrix_equiv_self, Equiv.Perm.sign_permCongr]

private noncomputable def functionalMatrix (c : Fin 4 → ℂ)
    (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let α := (f (1, 0) : ℂ) - Complex.I * (f (Complex.I, 0) : ℂ)
  let β := (f (0, 1) : ℂ) - Complex.I * (f (0, Complex.I) : ℂ)
  Matrix.of ![c, fun j => 1 + c j, fun j => α + β * c j, fun _ => 1]

private theorem functionalMatrix_rank (c : Fin 4 → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) :
    (functionalMatrix c f).rank ≤ 2 := by
  let α := (f (1, 0) : ℂ) - Complex.I * (f (Complex.I, 0) : ℂ)
  let β := (f (0, 1) : ℂ) - Complex.I * (f (0, Complex.I) : ℂ)
  let L : Matrix (Fin 4) (Fin 2) ℂ := !![0, 1; 1, 1; α, β; 1, 0]
  let R : Matrix (Fin 2) (Fin 4) ℂ := Matrix.of ![fun _ => 1, c]
  have hf : functionalMatrix c f = L * R := by
    ext i j
    fin_cases i <;> simp [functionalMatrix, L, R, α, β, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hf]
  exact (Matrix.rank_mul_le_left L R).trans L.rank_le_width

private theorem functionalMatrix_score (c : Fin 4 → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ)
    (σ : Equiv.Perm (Fin 4)) :
    score (functionalMatrix c f) σ = f (DenseNodes.liftedVertex 0 1 2 c σ) := by
  let P := c (σ 0) * (1 + c (σ 1))
  let Q := P * c (σ 2)
  let α := (f (1, 0) : ℂ) - Complex.I * (f (Complex.I, 0) : ℂ)
  let β := (f (0, 1) : ℂ) - Complex.I * (f (0, Complex.I) : ℂ)
  have hprod : score (functionalMatrix c f) σ = (α * P + β * Q).re := by
    unfold score
    rw [Fin.prod_univ_four]
    change (c (σ 0) * (1 + c (σ 1)) * (α + β * c (σ 2)) * 1).re = _
    congr 1
    dsimp [P, Q]
    ring
  change score (functionalMatrix c f) σ = f (P, Q)
  rw [hprod, ← DenseNodes.coordinate_evals f (P, Q), DenseNodes.coordinate_apply]
  simp [α, β, Complex.mul_re, Complex.mul_im]
  ring

/-- Support on the fixed lifted order on `Fin 4` suffices for H2. The ordered
rows are chosen using only the index equivalence, before the nodes and functional. -/
theorem remaining_H2_of_fixed_lift_support
    (h : ∀ (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (c : Fin 4 → ℂ)
      (f : (ℂ × ℂ) →ₗ[ℝ] ℝ), DenseNodes.HasSupport (weight U) 0 1 2 c f) :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 := by
  classical
  intro n _ _ hn U
  let e := (Fintype.equivFinOfCardEq hn).symm
  refine ⟨e 3, e 0, e 1, e 2, ?_, by simp, by simp, by simp, ?_⟩
  · ext r
    obtain ⟨q, rfl⟩ := e.surjective r
    fin_cases q <;> simp
  · intro c f s w V _ hmax _ _
    let c₄ := c ∘ e
    obtain ⟨t, ht⟩ := h (reindexUnitary e U) c₄ f
    have hvertex (σ : Equiv.Perm (Fin 4)) : DenseNodes.liftedVertex 0 1 2 c₄ σ = V (e.permCongr σ) := by
      simp [V, c₄, DenseNodes.liftedVertex]
    have hsum : (∑ σ : Equiv.Perm (Fin 4), w (e.permCongr σ) * f (V (e.permCongr σ))) =
        ∑ σ, w σ * f (V σ) := Equiv.sum_comp e.permCongr (fun σ => w σ * f (V σ))
    simp_rw [weight_reindex, hvertex] at ht
    change (∑ σ : Equiv.Perm (Fin 4), w (e.permCongr σ) * f (V (e.permCongr σ))) ≤
      f (V (e.permCongr t)) at ht
    exact (hsum ▸ ht).trans (hmax (e.permCongr t))

/-- The rank-two support inequality suffices for the original H2. -/
theorem remaining_H2_of_universal (h : Universal) :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 := by
  apply remaining_H2_of_fixed_lift_support
  intro U c f
  obtain ⟨t, ht⟩ := h U (functionalMatrix c f) (functionalMatrix_rank c f)
  exact ⟨t, by simpa only [functionalMatrix_score] using ht⟩

/-- The accepted first subsection and rank-two support give the four-dimensional problem. -/
theorem four_of_universal (h : Universal) :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1 :=
  four_of_remaining_H2 (remaining_H2_of_universal h)

/-- For a fixed unitary, the real support condition is closed in all matrix entries. -/
theorem isClosed_hasSupport (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) :
    IsClosed {A | HasSupport U A} := by
  classical
  have hc (σ : Equiv.Perm (Fin 4)) : Continuous (fun A => score A σ) := by
    apply Complex.continuous_re.comp
    apply continuous_finsetProd
    intro i _
    exact (continuous_apply (σ i)).comp (continuous_apply i)
  rw [show {A | HasSupport U A} = ⋃ s, {A | (∑ σ, weight U σ * score A σ) ≤ score A s} by
    ext A
    simp [HasSupport]]
  exact isClosed_iUnion_of_finite (fun s => isClosed_le
    (continuous_finsetSum _ (fun σ _ => continuous_const.mul (hc σ))) (hc s))

private theorem scaled_additive_support_nonzero
    (four : R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1)
    (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (a b c r : Fin 4 → ℂ) (hb : ∀ i, b i ≠ 0) :
    HasSupport U (Matrix.of fun i j => r j * (a i + b i * c j)) := by
  classical
  obtain ⟨k, hk⟩ := four (Fin 4) (by simp) U
  have hsize : 0 < (Finset.univ.erase k).card := by simp
  have full := R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.hull_of_one_erased_row
    (weight U) k (R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.hull_of_real_support
      (weight U) _ hsize hk)
  let A : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => r j * (a i + b i * c j)
  let p (σ : Equiv.Perm (Fin 4)) := ∏ i, (a i / b i + c (σ i))
  let g : ℂ →ₗ[ℝ] ℝ := Complex.reLm.comp (LinearMap.mulLeft ℝ ((∏ j, r j) * ∏ i, b i))
  have he (σ : Equiv.Perm (Fin 4)) : score A σ = g (p σ) := by
    change (∏ i, r (σ i) * (a i + b i * c (σ i))).re = _
    have hr (i j : Fin 4) : r j * (a i + b i * c j) =
        (r j * b i) * (a i / b i + c j) := by
      field_simp [hb i]
    simp_rw [hr]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp σ r]
    rfl
  obtain ⟨s, _, hs⟩ := Finset.univ.exists_max_image (score A) Finset.univ_nonempty
  have hsub : Set.range p ⊆ {z | g z ≤ score A s} := by
    rintro _ ⟨σ, rfl⟩
    change g (p σ) ≤ score A s
    rw [← he]
    exact hs σ (Finset.mem_univ _)
  have hz : (∑ σ, weight U σ • p σ) ∈ convexHull ℝ (Set.range p) := full (fun i => a i / b i) c
  have hbound := convexHull_min hsub (convex_halfSpace_le g.isLinear _) hz
  change g (∑ σ, weight U σ • p σ) ≤ score A s at hbound
  refine ⟨s, ?_⟩
  simpa only [map_sum, map_smul, smul_eq_mul, ← he] using hbound

private theorem scaled_additive_support
    (four : R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1)
    (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (a b c r : Fin 4 → ℂ) :
    HasSupport U (Matrix.of fun i j => r j * (a i + b i * c j)) := by
  let B (t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => r j * (a i + (b i + t) * c j)
  let excluded := Set.range (fun i => -b i)
  have hd : Dense excludedᶜ := (Set.finite_range _).countable.dense_compl ℝ
  have hc : Continuous B := by
    apply continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous (fun t : ℂ => r j * (a i + (b i + t) * c j))
    fun_prop
  have hsub : excludedᶜ ⊆ {t | HasSupport U (B t)} := by
    intro t ht
    apply scaled_additive_support_nonzero four U _ _ _ _
    intro i hi
    apply ht
    refine ⟨i, ?_⟩
    linear_combination -hi
  have hz := closure_minimal hsub ((isClosed_hasSupport U).preimage hc) (hd (0 : ℂ))
  change HasSupport U (B 0) at hz
  simpa [B] using hz

private theorem support_of_two_factors
    (four : R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1)
    (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (L : Matrix (Fin 4) (Fin 2) ℂ)
    (R : Matrix (Fin 2) (Fin 4) ℂ) : HasSupport U (L * R) := by
  classical
  by_cases hzero : ∃ j, R 0 j = 0 ∧ R 1 j = 0
  · obtain ⟨j, h0, h1⟩ := hzero
    have hz (σ : Equiv.Perm (Fin 4)) : score (L * R) σ = 0 := by
      obtain ⟨i, hi⟩ := σ.surjective j
      have hj : (L * R) i (σ i) = 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two, hi, h0, h1]
      unfold score
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hj, Complex.zero_re]
    exact ⟨1, by simp [hz]⟩
  let excluded := Set.range (fun j => -R 1 j / R 0 j)
  have hexcluded : excluded.Finite := Set.finite_range _
  obtain ⟨t, ht⟩ := hexcluded.exists_notMem
  let r (j : Fin 4) := R 1 j + t * R 0 j
  let a (i : Fin 4) := L i 1
  let b (i : Fin 4) := L i 0 - t * L i 1
  let c (j : Fin 4) := R 0 j / r j
  have hr (j : Fin 4) : r j ≠ 0 := by
    intro hz
    by_cases h : R 0 j = 0
    · exact hzero ⟨j, h, by simpa [r, h] using hz⟩
    · apply ht
      refine ⟨j, (div_eq_iff h).mpr ?_⟩
      dsimp [r] at hz
      linear_combination -hz
  have hfac : L * R = Matrix.of fun i j => r j * (a i + b i * c j) := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change L i 0 * R 0 j + L i 1 * R 1 j = r j * (a i + b i * (R 0 j / r j))
    field_simp [hr j]
    dsimp [a, b, r]
    ring
  rw [hfac]
  exact scaled_additive_support four U a b c r

/-- A rank-at-most-two score matrix factors through two columns. -/
theorem exists_two_factors (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2) :
    ∃ (L : Matrix (Fin 4) (Fin 2) ℂ) (R : Matrix (Fin 2) (Fin 4) ℂ), A = L * R := by
  classical
  let W := LinearMap.range A.mulVecLin
  let B : Module.Basis (Fin A.rank) ℂ W := Module.finBasis ℂ W
  let v (j : Fin 4) : W := ⟨A.col j, by
    change A.col j ∈ LinearMap.range A.mulVecLin
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩⟩
  let L : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of fun i k =>
    if hk : k.val < A.rank then (B ⟨k.val, hk⟩).val i else 0
  let R : Matrix (Fin 2) (Fin 4) ℂ := Matrix.of fun k j =>
    if hk : k.val < A.rank then B.repr (v j) ⟨k.val, hk⟩ else 0
  let e := Fin.castLEEmb hA
  refine ⟨L, R, ?_⟩
  ext i j
  have hs : (∑ k : Fin A.rank, (B k).val i * B.repr (v j) k) = A i j := by
    have h := congrArg (fun x : W => x.val i) (B.sum_repr (v j))
    change ((↑(∑ k, B.repr (v j) k • B k) : Fin 4 → ℂ) i) = A i j at h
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

/-- The four-dimensional parent implies support for every matrix of rank at most two. -/
theorem universal_of_four (four : R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1) :
    Universal := by
  intro U A hA
  obtain ⟨L, R, rfl⟩ := exists_two_factors A hA
  exact support_of_two_factors four U L R

/-- The original H2 is equivalent to support for all complex rank-at-most-two matrices. -/
theorem remaining_H2_iff_universal :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 ↔ Universal :=
  ⟨fun h => universal_of_four (four_of_remaining_H2 h), remaining_H2_of_universal⟩

/-- The four-dimensional parent is equivalent to rank-two support. -/
theorem four_iff_universal :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1 ↔ Universal :=
  ⟨universal_of_four, four_of_universal⟩

end OMA.MDO4.RankTwoSupport
