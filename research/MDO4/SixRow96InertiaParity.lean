import MDO4.HessianReferenceSigns
import MDO4.HessianDiagonalCertificate

/-! Determine the principal-minor sign directly from the two observed indices. -/
namespace OMA.MDO4.SixRow96InertiaParity

open scoped Matrix BigOperators Polynomial Topology
open Matrix Polynomial QuadraticForm QuadraticMap Filter Set

private abbrev H := Matrix (Fin 14) (Fin 14) ℝ

private theorem form_apply (A : H) (v : Fin 14 → ℝ) : A.toQuadraticForm' v = v ⬝ᵥ (A *ᵥ v) := by
  simp [Matrix.toQuadraticForm',Matrix.toLinearMap₂'_apply']

private theorem sigNeg_eigenvalues (A : H) (hA : A.IsHermitian) :
    sigNeg A.toQuadraticForm' = (Finset.univ.filter fun i => hA.eigenvalues i < 0).card := by
  let B : H := hA.eigenvectorUnitary
  have hb : Bᵀ*B = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hd : B.det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det hb
    rw [Matrix.det_mul,Matrix.det_transpose,hz,zero_mul,Matrix.det_one] at he
    exact zero_ne_one he
  have hBD : Bᵀ*A*B = diagonal hA.eigenvalues := by
    have he := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at he
    change Bᴴ*A*B = diagonal hA.eigenvalues at he
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at he
  have hInj : Function.Injective B.mulVecLin := Matrix.mulVec_injective_of_det_ne_zero hd
  let E := LinearEquiv.ofBijective B.mulVecLin ⟨hInj,LinearMap.injective_iff_surjective.mp hInj⟩
  have hh : QuadraticMap.Equivalent (weightedSumSquares ℝ hA.eigenvalues) A.toQuadraticForm' := by
    refine ⟨{ toLinearEquiv := E, map_app' := fun v => ?_ }⟩
    change A.toQuadraticForm' (B *ᵥ v) = weightedSumSquares ℝ hA.eigenvalues v
    rw [form_apply]
    calc
      _ = v ⬝ᵥ ((Bᵀ*A*B) *ᵥ v) := by
        simp only [← mulVec_mulVec,dotProduct_transpose_mulVec]
        exact dotProduct_comm _ _
      _ = _ := by
        rw [hBD,weightedSumSquares_apply,dotProduct]
        apply Finset.sum_congr rfl
        intro i _
        rw [Matrix.mulVec_diagonal,smul_eq_mul]
        ring
  rw [← hh.sigNeg_eq,sigNeg_weightedSumSquares]
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

private theorem coeff_two_negative (A : H) (hsym : A.IsSymm) (hr : A.rank = 12)
    (hindex : sigNeg A.toQuadraticForm' = 5) : A.charpoly.coeff 2 < 0 := by
  classical
  let hA : A.IsHermitian := isHermitian_iff_isSymm.mpr hsym
  let Z := Finset.univ.filter (fun i => hA.eigenvalues i = 0)
  let S := Finset.univ.filter (fun i => hA.eigenvalues i ≠ 0)
  let P := Finset.univ.filter (fun i => 0 < hA.eigenvalues i)
  let N := Finset.univ.filter (fun i => hA.eigenvalues i < 0)
  have hS : S.card = 12 := by
    have hc := hA.rank_eq_card_non_zero_eigs
    rw [Fintype.card_subtype,hr] at hc
    exact hc.symm
  have hZ : Z.card = 2 := by
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i => hA.eigenvalues i = 0)
    change Z.card+S.card = _ at hc
    rw [Finset.card_univ,Fintype.card_fin,hS] at hc
    omega
  have hN : N.card = 5 := (sigNeg_eigenvalues A hA).symm.trans hindex
  have hSplit : P ∪ N = S := by
    ext i
    simp [P,N,S,ne_comm]
  have hdis : Disjoint P N := by
    rw [Finset.disjoint_left]
    simp only [P,N,Finset.mem_filter,Finset.mem_univ,true_and]
    exact fun i hp hn => (hp.trans hn).false
  have hP : P.card = 7 := by
    have hc := Finset.card_union_of_disjoint hdis
    rw [hSplit,hS,hN] at hc
    omega
  let f (i : Fin 14) : ℝ[X] := X-C (hA.eigenvalues i)
  have he : A.charpoly = ∏ i, f i := hA.charpoly_eq
  have hz : (∏ i ∈ Z, f i) = X^Z.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    have hv := (Finset.mem_filter.mp hi).2
    simp [f,hv]
  rw [← hZ,he,← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i => hA.eigenvalues i = 0) f]
  change ((∏ i ∈ Z, f i)*(∏ i ∈ S, f i)).coeff Z.card < 0
  rw [hz,Polynomial.coeff_X_pow_mul',if_pos (le_refl _),Nat.sub_self,Polynomial.coeff_zero_eq_eval_zero]
  rw [← Polynomial.coe_evalRingHom,map_prod,← hSplit,Finset.prod_union hdis]
  simp only [f,Polynomial.coe_evalRingHom,eval_sub,eval_X,eval_C,zero_sub]
  apply mul_neg_of_neg_of_pos
  · rw [Finset.prod_neg,hP,show (-1:ℝ)^7 = -1 by norm_num,neg_one_mul]
    exact neg_lt_zero.mpr (Finset.prod_pos fun i hi => (Finset.mem_filter.mp hi).2)
  · exact Finset.prod_pos fun i hi => neg_pos.mpr (Finset.mem_filter.mp hi).2

/-- A rank-twelve real symmetric matrix with five negative eigenvalues has a negative principal minor. -/
theorem negative_minor (A : H) (hsym : A.IsSymm) (hr : A.rank = 12) (hindex : sigNeg A.toQuadraticForm' = 5) :
    ∃ e : Fin 12 ⊕ Fin 2 ≃ Fin 14, ((A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))).det < 0 := by
  exact HessianReferenceSigns.exists_negative_minor_on_preconnected
    (fun _ : ℝ => A) continuous_const (S := univ) isPreconnected_univ
    (fun _ _ => hsym) (fun _ _ => hr) (x₀ := 0) (x := 0)
    (by rw [closure_univ]; trivial) (mem_univ _) (coeff_two_negative A hsym hr hindex)

/-- When a rank-twelve limit is approached by indices five and seven, its own index is five. -/
theorem junction_index (A : ℝ → H) (hA : Continuous A) (hsym : (A 0).IsSymm) (hr : (A 0).rank = 12)
    (h5 : ∃ᶠ t in 𝓝 (0 : ℝ), sigNeg (A t).toQuadraticForm' = 5)
    (h7 : ∃ᶠ t in 𝓝 (0 : ℝ), sigNeg (A t).toQuadraticForm' = 7) : sigNeg (A 0).toQuadraticForm' = 5 := by
  have hv : Continuous (fun p : ℝ × (Fin 14 → ℝ) => (A p.1).toQuadraticForm' p.2) := by
    simp only [form_apply,dotProduct,Matrix.mulVec]
    fun_prop
  have hb := SpectralInertia.sigNeg_eventually_bounds (fun t => (A t).toQuadraticForm') hv 0
  have hker := LinearMap.finrank_range_add_finrank_ker (A 0).mulVecLin
  change (A 0).rank+Module.finrank ℝ (LinearMap.ker (A 0).mulVecLin) = _ at hker
  rw [hr,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hker
  rw [SpectralInertia.radical_eq_ker _ hsym] at hb
  obtain ⟨u,hu,hbu⟩ := (h5.and_eventually hb).exists
  obtain ⟨v,hv,hbv⟩ := (h7.and_eventually hb).exists
  omega

end OMA.MDO4.SixRow96InertiaParity
