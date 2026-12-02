import MDO4.BlockConeGeneration

/-! Joint row and column relabeling carries a strict rank-two support failure into the
canonical exceptional branch while preserving its contacts. -/
namespace OMA.MDO4.BlockGapRelabel

open scoped BigOperators Matrix
open SpectralOrbit (Perm Unitary4)
open RelaxedOrders (permutation)
open BlockGapCoordinates (expectation exceptional exceptionalCoefficient ordinary ordinaryCost
  normalized positiveAxes zeroPermutations)

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

/-- The original matching corresponding to a matching after relabeling. -/
def relabelPerm (row col : Perm) : Perm ≃ Perm where
  toFun σ := col * σ * row⁻¹
  invFun σ := col⁻¹ * σ * row
  left_inv σ := by group
  right_inv σ := by group

/-- The unitary with the new row and column labels evaluated in the original labels. -/
def relabelUnitary (row col : Perm) (U : Unitary4) : Unitary4 := by
  refine ⟨U.val.submatrix row col, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  change U.val.submatrix row col * (star U.val).submatrix col row = 1
  have h : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
  rw [Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]

/-- Permutation products transform by the same matching bijection for every matrix. -/
theorem prod_submatrix (A : Mat) (row col σ : Perm) :
    (∏ i, (A.submatrix row col) i (σ i)) = ∏ i, A i (relabelPerm row col σ i) := by
  simpa [relabelPerm, Equiv.Perm.mul_apply] using
    Equiv.prod_comp row (fun i => A i ((col * σ * row⁻¹) i))

/-- The determinant and matching signs account for both independent relabelings. -/
theorem weight_relabel (U : Unitary4) (row col σ : Perm) :
    weight (relabelUnitary row col U) σ = weight U (relabelPerm row col σ) := by
  have hdet : ((star U.val).submatrix col row).det =
      ((Equiv.Perm.sign col : ℤ) : ℂ) * ((Equiv.Perm.sign row : ℤ) : ℂ) * (star U.val).det := by
    have hsub : (star U.val).submatrix col row =
        ((star U.val).submatrix col id).submatrix id row := rfl
    rw [hsub, Matrix.det_permute', Matrix.det_permute]
    ring
  change (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, (U.val.submatrix row col) i (σ i)) *
    ((star U.val).submatrix col row).det).re = _
  rw [hdet, prod_submatrix]
  unfold weight
  simp only [relabelPerm, Equiv.coe_fn_mk, map_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]
  congr 1
  ring

set_option maxHeartbeats 12000000 in
private theorem permutation_bijective : Function.Bijective permutation := by decide +kernel

/-- The lexicographic permutation enumeration as an equivalence. -/
noncomputable def permutationEquiv : Fin 24 ≃ Perm := Equiv.ofBijective permutation permutation_bijective

/-- The old index of a matching in the new labels. -/
noncomputable def relabelIndex (row col : Perm) : Fin 24 ≃ Fin 24 :=
  permutationEquiv.trans ((relabelPerm row col).trans permutationEquiv.symm)

@[simp] theorem permutation_relabelIndex (row col : Perm) (p : Fin 24) :
    permutation (relabelIndex row col p) = relabelPerm row col (permutation p) := by
  exact permutationEquiv.apply_symm_apply _

/-- A joint relabeling preserves the signed expectation of any transported function. -/
theorem expectation_relabel (U : Unitary4) (row col : Perm) (g : Fin 24 → ℝ) :
    expectation (weight (relabelUnitary row col U)) (g ∘ relabelIndex row col) =
      expectation (weight U) g := by
  change (∑ p, g (relabelIndex row col p) * weight (relabelUnitary row col U) (permutation p)) =
    ∑ p, g p * weight U (permutation p)
  simp only [weight_relabel, ← permutation_relabelIndex]
  exact Equiv.sum_comp (relabelIndex row col) (fun p => g p * weight U (permutation p))

/-- A matching gap in the closed rank-two score model. -/
noncomputable def rankTwoGap (A : Mat) (M : ℝ) (p : Fin 24) : ℝ :=
  M - (SpectralCubic.products A p).re

theorem rankTwoGap_relabel (A : Mat) (M : ℝ) (row col : Perm) :
    rankTwoGap (A.submatrix row col) M = rankTwoGap A M ∘ relabelIndex row col := by
  funext p
  change M - (∏ i, (A.submatrix row col) i (permutation p i)).re =
    M - (∏ i, A i (permutation (relabelIndex row col p) i)).re
  rw [prod_submatrix, permutation_relabelIndex]

/-- A relabeling preserves the number of zero gaps. -/
theorem card_zeroPermutations_comp (g : Fin 24 → ℝ) (e : Fin 24 ≃ Fin 24) :
    (zeroPermutations (g ∘ e)).card = (zeroPermutations g).card := by
  have hmap : (zeroPermutations (g ∘ e)).map e.toEmbedding = zeroPermutations g := by
    ext p
    obtain ⟨r, rfl⟩ := e.surjective p
    simp [zeroPermutations]
  rw [← hmap, Finset.card_map]

/-- In the matching model a negative gap expectation is precisely a strict support failure. -/
theorem expectation_rankTwoGap (U : Unitary4) (A : Mat) (M : ℝ) :
    expectation (weight U) (rankTwoGap A M) =
      M - ∑ σ : Perm, weight U σ * (∏ i, A i (σ i)).re := by
  change (∑ p, (M - (∏ i, A i (permutation p i)).re) * weight U (permutation p)) = _
  have hs := Equiv.sum_comp permutationEquiv
    (fun σ => (M - (∏ i, A i (σ i)).re) * weight U σ)
  change (∑ p, (M - (∏ i, A i (permutation p i)).re) * weight U (permutation p)) = _ at hs
  rw [hs]
  have hm : (∑ σ : Perm, weight U σ) = 1 :=
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hm, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => mul_comm _ _

/-- The matchings whose real permutation products attain the specified height. -/
noncomputable def contactsAt (A : Mat) (M : ℝ) : Finset Perm := by
  classical
  exact Finset.univ.filter fun σ : Perm => (∏ i, A i (σ i)).re = M

theorem card_zeroPermutations_rankTwoGap (A : Mat) (M : ℝ) :
    (zeroPermutations (rankTwoGap A M)).card = (contactsAt A M).card := by
  classical
  have hmap : (zeroPermutations (rankTwoGap A M)).map permutationEquiv.toEmbedding = contactsAt A M := by
    ext σ
    obtain ⟨p, rfl⟩ := permutationEquiv.surjective σ
    have hmem : permutationEquiv p ∈ (zeroPermutations (rankTwoGap A M)).map permutationEquiv.toEmbedding ↔
        rankTwoGap A M p = 0 := by simp [zeroPermutations]
    have hperm : permutationEquiv p = permutation p := rfl
    rw [hmem]
    simp only [rankTwoGap, SpectralCubic.products, contactsAt, Finset.mem_filter, Finset.mem_univ,
      true_and, hperm, sub_eq_zero]
    exact eq_comm
  rw [← hmap, Finset.card_map]

/-- Choose a negative exceptional ray and transport it together with the failing gap. -/
theorem exists_canonical_failure (U : Unitary4) (A : Mat) (M : ℝ) (hA : A.rank ≤ 2)
    (hn : ∀ p, 0 ≤ rankTwoGap A M p) (hf : expectation (weight U) (rankTwoGap A M) < 0) :
    ∃ row col : Perm,
      let V := relabelUnitary row col U
      let B := A.submatrix row col
      let g := rankTwoGap B M
      B.rank ≤ 2 ∧ (∀ p, 0 ≤ g p) ∧ expectation (weight V) g < 0 ∧
        expectation (weight V) exceptional < 0 ∧
        (zeroPermutations g).card = (zeroPermutations (rankTwoGap A M)).card := by
  obtain ⟨center, plus, he, _⟩ := BlockConeGeneration.exists_negative_exceptional U (rankTwoGap A M)
    (BlockGapCoordinates.rankTwo_gap_mem_K A hA M) hn hf
  obtain ⟨left, right, hlabels⟩ := BlockConeGeneration.movedExceptional_canonical_labels center plus
  let e := relabelIndex right left⁻¹
  have hray : exceptional = (fun p => (BlockConeGeneration.movedExceptionalInt center plus p : ℝ)) ∘ e := by
    funext p
    have hp : permutation p = left * permutation (e p) * right := by
      rw [show e = relabelIndex right left⁻¹ from rfl, permutation_relabelIndex]
      change permutation p = left * (left⁻¹ * permutation p * right⁻¹) * right
      group
    change (BlockGapCoordinates.exceptionalInt p : ℝ) =
      (BlockConeGeneration.movedExceptionalInt center plus (e p) : ℝ)
    exact_mod_cast (hlabels (e p) p hp).symm
  refine ⟨right, left⁻¹, ?_⟩
  dsimp only
  rw [Matrix.rank_submatrix, rankTwoGap_relabel]
  refine ⟨hA, fun p => hn (e p), ?_, ?_, card_zeroPermutations_comp _ _⟩
  · rwa [expectation_relabel]
  · rwa [hray, expectation_relabel]

/-- A strict rank-two support failure with at least seven contacts gives a strict canonical budget. -/
theorem exists_canonical_seven_contact_budget (U : Unitary4) (A : Mat) (M : ℝ)
    (hA : A.rank ≤ 2) (hn : ∀ p, 0 ≤ rankTwoGap A M p)
    (hf : expectation (weight U) (rankTwoGap A M) < 0)
    (hseven : 7 ≤ (zeroPermutations (rankTwoGap A M)).card) :
    ∃ row col : Perm,
      let V := relabelUnitary row col U
      let B := A.submatrix row col
      let g := rankTwoGap B M
      B.rank ≤ 2 ∧ expectation (weight V) exceptional < 0 ∧
        0 < exceptionalCoefficient g ∧
        (∀ i, 0 ≤ normalized g i) ∧
        (∀ p, g p = exceptionalCoefficient g *
          (exceptional p + ∑ i, normalized g i * ordinary i p)) ∧
        (∑ i, normalized g i * ordinaryCost (weight V) i) < -expectation (weight V) exceptional ∧
        (positiveAxes g).card ≤ 6 := by
  obtain ⟨row, col, hB, hnonneg, hfail, hneg, hcard⟩ := exists_canonical_failure U A M hA hn hf
  refine ⟨row, col, hB, hneg, ?_⟩
  exact BlockGapCoordinates.seven_contact_budget_of_gap _ _
    (BlockGapCoordinates.rankTwo_gap_mem_K _ hB M) hnonneg hneg hfail (hcard ▸ hseven)

end OMA.MDO4.BlockGapRelabel
