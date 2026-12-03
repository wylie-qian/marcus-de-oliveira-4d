import MDO4.PairMarginal
import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1

/-! The retained product for a column spectrum with at most two values, in every finite dimension. -/

namespace OMA.MDO4.TwoValueRetained

open scoped BigOperators

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The signed expectation of any score depending only on the preimage of one column set
is bounded by its value on an actual permutation. -/
theorem preimage_support (U : unitary (Matrix n n ℂ)) (J : Finset n) (v : Finset n → ℝ) :
    ∃ s : Equiv.Perm n,
      (∑ σ : Equiv.Perm n, weight U σ * v (J.image σ.symm)) ≤ v (J.image s.symm) := by
  classical
  let p (σ : Equiv.Perm n) := J.image σ.symm
  let mass (I : Finset n) := ∑ σ : Equiv.Perm n, if p σ = I then weight U σ else 0
  have himage (I : Finset n) (σ : Equiv.Perm n) : p σ = I ↔ I.image σ = J := by
    constructor
    · rintro rfl
      simp [p, Finset.image_image, Function.comp_def]
    · intro h
      simp [p, ← h, Finset.image_image, Function.comp_def]
  have hmass : (∑ I, mass I) = 1 := by
    unfold mass
    rw [Finset.sum_comm]
    have hw : (∑ σ, weight U σ) = 1 :=
      R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U
    simpa only [Finset.sum_ite_eq, Finset.mem_univ, if_true] using hw
  obtain ⟨s, _, hs⟩ := Finset.univ.exists_max_image (fun σ => v (p σ)) Finset.univ_nonempty
  refine ⟨s, ?_⟩
  change (∑ σ, weight U σ * v (p σ)) ≤ v (p s)
  calc
    _ = ∑ I, mass I * v I := by
      simp_rw [mass, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ ≤ ∑ I, mass I * v (p s) := by
      apply Finset.sum_le_sum
      intro I _
      by_cases h : ∃ τ, p τ = I
      · obtain ⟨τ, hτ⟩ := h
        have hc : I.card = J.card := by
          rw [← hτ]
          exact Finset.card_image_of_injective J τ.symm.injective
        let e : I ≃ J := Fintype.equivOfCardEq (by simpa using hc)
        have hn : 0 ≤ mass I := by
          simp only [mass, himage]
          rw [blockMarginal_eq_normSq_det U I J (Equiv.refl I) e]
          exact Complex.normSq_nonneg _
        exact mul_le_mul_of_nonneg_left (hτ ▸ hs τ (Finset.mem_univ τ)) hn
      · have hz : mass I = 0 := by simp [mass, not_exists.mp h]
        simp [hz]
    _ = _ := by rw [← Finset.sum_mul, hmass, one_mul]

/-- For any retained rows, arbitrary row nodes and a column spectrum with at most two
values, one permutation attains at least the signed unitary average. -/
theorem retained_product (U : unitary (Matrix n n ℂ)) (R : Finset n) (a b : n → ℂ)
    (u v : ℂ) (hb : ∀ j, b j = u ∨ b j = v) :
    ∃ s : Equiv.Perm n,
      (∑ σ : Equiv.Perm n, weight U σ • (∏ i ∈ R, (a i + b (σ i)))).re ≤
        (∏ i ∈ R, (a i + b (s i))).re := by
  classical
  let J := Finset.univ.filter fun j => b j = u
  let value (I : Finset n) := (∏ i ∈ R, (a i + if i ∈ I then u else v)).re
  have identity (σ : Equiv.Perm n) :
      (∏ i ∈ R, (a i + b (σ i))).re = value (J.image σ.symm) := by
    apply congrArg Complex.re
    apply Finset.prod_congr rfl
    intro i _
    have hi : i ∈ J.image σ.symm ↔ σ i ∈ J := by
      constructor
      · rintro h
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
        simpa using hj
      · intro h
        exact Finset.mem_image.mpr ⟨σ i, h, σ.symm_apply_apply i⟩
    by_cases hu : b (σ i) = u
    · simp [hi, J, hu]
    · simp [hi, J, (hb (σ i)).resolve_left hu]
  obtain ⟨s, hs⟩ := preimage_support U J value
  refine ⟨s, ?_⟩
  simpa only [Complex.re_sum, Complex.smul_re, smul_eq_mul, identity] using hs

end OMA.MDO4.TwoValueRetained

#check OMA.MDO4.TwoValueRetained.retained_product
#print axioms OMA.MDO4.TwoValueRetained.retained_product
