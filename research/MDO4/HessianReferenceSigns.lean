import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Order.IntermediateValue

/-! A rank-twelve symmetric family transports negative principal minors along a connected domain. -/

namespace OMA.MDO4.HessianReferenceSigns

open scoped BigOperators Matrix Polynomial Topology
open Filter Matrix Polynomial Set

private theorem coeff_at_nullity_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) : A.charpoly.coeff (Fintype.card ι - A.rank) ≠ 0 := by
  classical
  let h : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let z := Finset.univ.filter (fun i => h.eigenvalues i = 0)
  let nz := Finset.univ.filter (fun i => h.eigenvalues i ≠ 0)
  have hc : z.card = Fintype.card ι - A.rank := by
    rw [h.rank_eq_card_non_zero_eigs, ← Fintype.card_subtype_compl, Fintype.card_subtype]
    congr 1
    ext i
    simp [z]
  let f (i : ι) : ℝ[X] := X - C (h.eigenvalues i)
  have hsplit : (∏ i, f i) = (∏ i ∈ z, f i) * ∏ i ∈ nz, f i := by
    exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => h.eigenvalues i = 0) f).symm
  have hzero : (∏ i ∈ z, f i) = X ^ z.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    have hz : h.eigenvalues i = 0 := (Finset.mem_filter.mp hi).2
    simp [f, hz]
  have he : A.charpoly = ∏ i, f i := by
    simpa [f] using h.charpoly_eq
  rw [← hc, he, hsplit, hzero, Polynomial.coeff_X_pow_mul', if_pos (le_refl _), Nat.sub_self]
  rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have hn : h.eigenvalues i ≠ 0 := (Finset.mem_filter.mp hi).2
  simp [f, hn]

private theorem coeff_two_eq_sum (A : Matrix (Fin 14) (Fin 14) ℝ) :
    A.charpoly.coeff 2 = ∑ s ∈ (Finset.univ : Finset (Fin 14)).powersetCard 12,
      (A.submatrix (Subtype.val : s → Fin 14) (Subtype.val : s → Fin 14)).det := by
  have h := Matrix.charpoly_coeff_eq_sum_minors A 12 (by simp)
  norm_num at h
  exact h

private theorem continuous_coeff_two {E : Type*} [TopologicalSpace E]
    (A : E → Matrix (Fin 14) (Fin 14) ℝ) (hA : Continuous A) :
    Continuous (fun x => (A x).charpoly.coeff 2) := by
  simp_rw [coeff_two_eq_sum]
  apply continuous_finsetSum _
  intro s _
  rw [show (fun x => ((A x).submatrix (Subtype.val : s → Fin 14) (Subtype.val : s → Fin 14)).det) =
      fun x => ∑ σ : Equiv.Perm s, (Equiv.Perm.sign σ : ℤ) * ∏ i, A x (σ i) i by
    funext x
    rw [Matrix.det_apply']
    rfl]
  exact continuous_finsetSum _ fun σ _ => continuous_const.mul <|
    continuous_finsetProd _ fun i _ => (continuous_apply (i : Fin 14)).comp <|
      (continuous_apply (σ i : Fin 14)).comp hA

/-- A characteristic coefficient sign at a reference point in the closure controls the
existence of a negative principal minor on a preconnected domain of symmetric rank-twelve matrices. -/
theorem exists_negative_minor_on_preconnected {E : Type*} [TopologicalSpace E]
    (A : E → Matrix (Fin 14) (Fin 14) ℝ) (hA : Continuous A) {S : Set E} (hS : IsPreconnected S)
    (hSym : ∀ x ∈ S, (A x).IsSymm) (hRank : ∀ x ∈ S, (A x).rank = 12)
    {x₀ x : E} (hx₀ : x₀ ∈ closure S) (hx : x ∈ S) (href : (A x₀).charpoly.coeff 2 < 0) :
    ∃ e : Fin 12 ⊕ Fin 2 ≃ Fin 14, ((A x).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det < 0 := by
  let f (p : E) := (A p).charpoly.coeff 2
  have hf : Continuous f := continuous_coeff_two A hA
  have hnz (p : E) (hp : p ∈ S) : f p ≠ 0 := by
    have h := coeff_at_nullity_ne_zero (A p) (hSym p hp)
    simpa [f, hRank p hp] using h
  have hnear : ∀ᶠ p in 𝓝 x₀, f p < 0 := (isOpen_Iio.preimage hf).mem_nhds href
  obtain ⟨y, hyS, hyNeg⟩ := ((mem_closure_iff_frequently.mp hx₀).and_eventually hnear).exists
  have hneg : f x < 0 := by
    by_contra! hn
    have h0 : (0 : ℝ) ∈ f '' S := (hS.image f hf.continuousOn).Icc_subset
      ⟨y, hyS, rfl⟩ ⟨x, hx, rfl⟩ ⟨hyNeg.le, hn⟩
    obtain ⟨p, hp, hf0⟩ := h0
    exact hnz p hp hf0
  change (A x).charpoly.coeff 2 < 0 at hneg
  rw [coeff_two_eq_sum] at hneg
  obtain ⟨s, hs, hMinor⟩ : ∃ s ∈ (Finset.univ : Finset (Fin 14)).powersetCard 12,
      ((A x).submatrix (Subtype.val : s → Fin 14) (Subtype.val : s → Fin 14)).det < 0 := by
    by_contra! hbad
    exact hneg.not_ge (Finset.sum_nonneg hbad)
  have hsc : s.card = 12 := (Finset.mem_powersetCard.mp hs).2
  let e₁ : Fin 12 ≃ s := (Finset.equivFinOfCardEq hsc).symm
  let e₂ : Fin 2 ≃ {i : Fin 14 // i ∉ s} := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hsc])).symm
  refine ⟨(e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ s)), ?_⟩
  change ((A x).submatrix (Subtype.val ∘ e₁) (Subtype.val ∘ e₁)).det < 0
  rw [← Matrix.submatrix_submatrix, Matrix.det_submatrix_equiv_self]
  exact hMinor



private abbrev Hessian := Matrix (Fin 14) (Fin 14) ℝ

private theorem minor_eq_reindexed (A : Hessian) (s : Finset (Fin 14)) (e : Fin 12 ≃ s) :
    (A.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e)).det =
      (A.submatrix (Subtype.val : s → Fin 14) (Subtype.val : s → Fin 14)).det := by
  rw [← Matrix.submatrix_submatrix, Matrix.det_submatrix_equiv_self]

/-- A scaled rank-twelve factorization with a negative middle determinant and one
negative principal minor certifies rank twelve and the negative characteristic coefficient. -/
theorem rank_and_sign_of_factorization (A : Hessian) (L : Matrix (Fin 14) (Fin 12) ℝ)
    (B : Matrix (Fin 12) (Fin 12) ℝ) (p : ℝ) (hp : 0 < p)
    (hFactor : p • A = L * B * Lᵀ) (hB : B.det < 0)
    (e : Fin 12 ↪ Fin 14) (hMinor : (A.submatrix e e).det < 0) :
    A.rank = 12 ∧ A.charpoly.coeff 2 < 0 := by
  have hLower : 12 ≤ A.rank := by
    have h := Matrix.rank_submatrix_le A e e
    rw [Matrix.rank_of_det_ne_zero hMinor.ne, Fintype.card_fin] at h
    exact h
  have hUpper : A.rank ≤ 12 := by
    rw [← Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_iff_ne_zero.mpr hp.ne'), hFactor]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width L))
  refine ⟨le_antisymm hUpper hLower, ?_⟩
  have hNeg (f : Fin 12 → Fin 14) : (A.submatrix f f).det ≤ 0 := by
    let F : Matrix (Fin 12) (Fin 12) ℝ := L.submatrix f id
    have h := congrArg (fun M : Hessian => M.submatrix f f) hFactor
    change (p • A).submatrix f f = (L * B * Lᵀ).submatrix f f at h
    rw [Matrix.submatrix_smul, Matrix.submatrix_mul _ _ f id f Function.bijective_id,
      Matrix.submatrix_mul _ _ f id id Function.bijective_id] at h
    change p • A.submatrix f f = F * B * Fᵀ at h
    have hd := congrArg Matrix.det h
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
    apply (mul_le_mul_iff_of_pos_left (pow_pos hp 12)).1
    rw [hd, mul_zero]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg F.det) hB.le]
  let support := (Finset.univ : Finset (Fin 12)).map e
  have hSupport : support ∈ (Finset.univ : Finset (Fin 14)).powersetCard 12 := by
    simp [support, Finset.mem_powersetCard]
  let liftIndex (i : Fin 12) : support := ⟨e i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  let e' : Fin 12 ≃ support := Equiv.ofBijective liftIndex ⟨
    fun _ _ h => e.injective (congrArg Subtype.val h),
    fun j => by
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp j.property
      exact ⟨i, Subtype.ext hi⟩⟩
  have hWitness : (A.submatrix (Subtype.val : support → Fin 14) (Subtype.val : support → Fin 14)).det < 0 := by
    rw [← minor_eq_reindexed A support e']
    exact hMinor
  let value (s : Finset (Fin 14)) :=
    (A.submatrix (Subtype.val : s → Fin 14) (Subtype.val : s → Fin 14)).det
  have hNonpos (s : Finset (Fin 14)) (hs : s ∈ (Finset.univ : Finset (Fin 14)).powersetCard 12) :
      value s ≤ 0 := by
    let f : Fin 12 ≃ s := (Finset.equivFinOfCardEq (Finset.mem_powersetCard.mp hs).2).symm
    change (A.submatrix (Subtype.val : s → Fin 14) (Subtype.val : s → Fin 14)).det ≤ 0
    rw [← minor_eq_reindexed A s f]
    exact hNeg (Subtype.val ∘ f)
  have hsum : -(value support) ≤ -(∑ s ∈ (Finset.univ : Finset (Fin 14)).powersetCard 12, value s) := by
    simpa only [Finset.sum_neg_distrib] using Finset.single_le_sum
      (f := fun s => -(value s)) (fun s hs => neg_nonneg.mpr (hNonpos s hs)) hSupport
  rw [coeff_two_eq_sum]
  exact lt_of_le_of_lt (neg_le_neg_iff.mp hsum) hWitness

end OMA.MDO4.HessianReferenceSigns
