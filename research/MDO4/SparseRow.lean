import MDO4.Certificate
import MDO4.LiftedBlocks
import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1

/-! Nonnegative ordered pair masses at one row suffice for a common
probability law on permutations. A two-column row ensures the pair condition
by orthogonality, for arbitrary spectra and all ordered triples. -/

namespace OMA.MDO4.SparseRow

open scoped BigOperators ComplexConjugate
open DenseNodes (liftedVertex)

abbrev Perm := Equiv.Perm (Fin 4)

private def even (σ : Perm) : Bool :=
  ([1234, 1342, 1423, 2143, 2314, 2431, 3124, 3241, 3412, 4132, 4213, 4321] : List ℕ).contains (_root_.MDO4.Certificate.code σ)

private def parity (σ : Perm) : ℤ := if even σ then 1 else -1

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

private theorem even_exists : ∀ k a : Fin 4, ∃ e : Perm, e k = a ∧ even e = true := by decide

private def covers (k j : Fin 4) (e o : Perm) : Prop :=
  ∀ τ : Perm, (τ k = e k ∧ τ j = e j) ↔ (τ = e ∨ τ = o)

private instance (k j : Fin 4) (e o : Perm) : Decidable (covers k j e o) := by
  unfold covers
  infer_instance

private theorem pair_fiber : ∀ (k : Fin 4) (e o : Perm), e k = o k → even e = true →
    even o = false → ∃ j : Fin 4, k ≠ j ∧
      covers k j e o := by decide

private theorem parity_cancels : ∀ (k a : Fin 4) (I J : Finset (Fin 4)),
    (∑ σ : Perm, if σ k = a ∧ I.image σ = J then parity σ else 0) = 0 := by decide

/-- In a fiber fixing the deleted column there are three even and three odd
permutations. Each even-odd sum is one of the supplied two-point marginals. -/
theorem common_law_of_pairs (w : Perm → ℝ) (k : Fin 4) (hmass : ∑ σ, w σ = 1)
    (hpairs : ∀ j : Fin 4, k ≠ j → ∀ a b : Fin 4,
      0 ≤ ∑ σ : Perm, if σ k = a ∧ σ j = b then w σ else 0) :
    ∃ p : Perm → ℝ, (∀ σ, 0 ≤ p σ) ∧ (∑ σ, p σ = 1) ∧
      ∀ I J : Finset (Fin 4), blockMass p I J = blockMass w I J := by
  classical
  have min_even (a : Fin 4) : ∃ e : Perm, e k = a ∧ even e = true ∧
      ∀ t : Perm, t k = a → even t = true → w e ≤ w t := by
    let E := Finset.univ.filter (fun t : Perm => t k = a ∧ even t = true)
    obtain ⟨t, ht⟩ := even_exists k a
    have hne : E.Nonempty := ⟨t, by simpa [E] using ht⟩
    obtain ⟨e, he, hmin⟩ := E.exists_min_image w hne
    obtain ⟨hcol, hpar⟩ : e k = a ∧ even e = true := by simpa [E] using he
    exact ⟨e, hcol, hpar, fun t h1 h2 => hmin t (by simp [E, h1, h2])⟩
  choose e hcol heven hmin using min_even
  let p (σ : Perm) := w σ - w (e (σ k)) * (parity σ : ℝ)
  have hp (σ : Perm) : 0 ≤ p σ := by
    cases hs : even σ with
    | true => simpa [p, parity, hs] using sub_nonneg.mpr (hmin (σ k) σ rfl hs)
    | false =>
      let t := e (σ k)
      obtain ⟨j, hj, heq⟩ := pair_fiber k t σ (hcol _) (heven _) hs
      have hne : t ≠ σ := by
        intro he
        have hx := heven (σ k)
        rw [show e (σ k) = σ from he, hs] at hx
        contradiction
      have htwo : (∑ τ : Perm, if τ k = t k ∧ τ j = t j then w τ else 0) = w t + w σ := by
        calc
          _ = ∑ τ : Perm, ((if τ = t then w t else 0) + (if τ = σ then w σ else 0)) := by
            apply Finset.sum_congr rfl
            intro τ _
            simp only [heq τ]
            by_cases h1 : τ = t <;> by_cases h2 : τ = σ <;> simp_all
          _ = _ := by simp [Finset.sum_add_distrib]
      have h := hpairs j hj (t k) (t j)
      rw [htwo] at h
      simpa [p, parity, hs, add_comm, t] using h
  have hcorr (I J : Finset (Fin 4)) :
      (∑ σ : Perm, if I.image σ = J then w (e (σ k)) * (parity σ : ℝ) else 0) = 0 := by
    calc
      _ = ∑ σ : Perm, ∑ a : Fin 4, w (e a) *
            (if σ k = a ∧ I.image σ = J then (parity σ : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro σ _
        by_cases h : I.image σ = J <;> simp [h, mul_ite]
      _ = ∑ a : Fin 4, w (e a) * ∑ σ : Perm,
            (if σ k = a ∧ I.image σ = J then (parity σ : ℝ) else 0) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = 0 := by
        have hc (a : Fin 4) : (∑ σ : Perm,
            if σ k = a ∧ I.image σ = J then (parity σ : ℝ) else 0) = 0 := by
          exact_mod_cast parity_cancels k a I J
        simp [hc]
  have hb (I J : Finset (Fin 4)) : blockMass p I J = blockMass w I J := by
    unfold blockMass
    calc
      _ = ∑ σ : Perm, ((if I.image σ = J then w σ else 0) -
          (if I.image σ = J then w (e (σ k)) * (parity σ : ℝ) else 0)) := by
        apply Finset.sum_congr rfl
        intro σ _
        by_cases h : I.image σ = J <;> simp [h, p]
      _ = _ := by rw [Finset.sum_sub_distrib, hcorr, sub_zero]
  exact ⟨p, hp, by simpa [blockMass, hmass] using hb ∅ ∅, hb⟩

/-- Orthogonality makes every ordered two-point marginal nonnegative when
the first row of the pair is supported on at most two columns. -/
theorem ordered_nonneg_of_sparse {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) (k x y : n)
    (hs : ∀ z, z ≠ x → z ≠ y → U.val k z = 0)
    (j a b : n) (hkj : k ≠ j) : 0 ≤ orderedPairMass U k j a b := by
  classical
  rw [orderedPairMass_eq U k j a b hkj]
  by_cases ha : U.val k a = 0
  · simp [ha]
  by_cases hb : U.val k b = 0
  · simp only [hb, zero_mul, sub_zero, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  by_cases hab : a = b
  · subst b
    simp
  have hloc (z : n) (hz : U.val k z ≠ 0) : z = x ∨ z = y := by
    by_contra! h
    exact hz (hs z h.1 h.2)
  have hzero (z : n) (hz : z ≠ a) (hz' : z ≠ b) : U.val k z = 0 := by
    by_contra h
    have := hloc z h
    have := hloc a ha
    have := hloc b hb
    grind
  have orth : U.val k a * star (U.val j a) + U.val k b * star (U.val j b) = 0 := by
    have hm : U.val * star U.val = (1 : Matrix n n ℂ) := Unitary.coe_mul_star_self U
    have h := congrArg (fun M : Matrix n n ℂ => M k j) hm
    change (U.val * star U.val) k j = (1 : Matrix n n ℂ) k j at h
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, if_neg hkj] at h
    rw [← h]
    symm
    calc
      _ = ∑ z : n, ((if z = a then U.val k a * star (U.val j a) else 0) +
          (if z = b then U.val k b * star (U.val j b) else 0)) := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases h1 : z = a <;> by_cases h2 : z = b <;> simp_all
      _ = _ := by simp [Finset.sum_add_distrib]
  have cross : (U.val k a * U.val j b) * star (U.val k b * U.val j a) =
      -((U.val k b * U.val j b) * star (U.val k b * U.val j b)) := by
    calc
      _ = (U.val k a * star (U.val j a)) * star (U.val k b) * U.val j b := by
        rw [star_mul]; ring
      _ = _ := by rw [eq_neg_of_add_eq_zero_left orth, star_mul]; ring
  rw [star_sub, mul_sub, cross, sub_neg_eq_add]
  simpa only [Complex.star_def, Complex.mul_conj, Complex.add_re, Complex.ofReal_re] using
    add_nonneg (Complex.normSq_nonneg (U.val k a * U.val j b))
      (Complex.normSq_nonneg (U.val k b * U.val j b))

theorem sparse_row_law (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (k x y : Fin 4)
    (hs : ∀ z, z ≠ x → z ≠ y → U.val k z = 0) :
    ∃ p : Perm → ℝ, (∀ σ, 0 ≤ p σ) ∧ (∑ σ, p σ = 1) ∧
      ∀ I J : Finset (Fin 4), blockMass p I J = blockMass (weight U) I J := by
  apply common_law_of_pairs (weight U) k
    (R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U)
  intro j hj a b
  exact ordered_nonneg_of_sparse U k x y hs j a b hj

/-- The average of the four conditional upper bounds works whenever one row
has nonnegative ordered two-point masses. -/
theorem conditional_support_of_pairs (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (k : Fin 4)
    (hpairs : ∀ j, k ≠ j → ∀ a b, 0 ≤ orderedPairMass U k j a b) (i j l : Fin 4)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (c : Fin 4 → ℂ)
    (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (M : Fin 4 → ℝ)
    (hmax : ∀ σ, f (liftedVertex i j l c σ) ≤ M (σ k)) :
    (∑ σ, weight U σ * f (liftedVertex i j l c σ)) ≤ ∑ a, rowMarginal U k a * M a := by
  obtain ⟨p, hp, _, hb⟩ := common_law_of_pairs (weight U) k
    (R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U) hpairs
  have he := congrArg f (mean_liftedVertex_congr p (weight U) hb i j l hij hil hjl c)
  simp only [map_sum, map_smul, smul_eq_mul] at he
  rw [← he]
  calc
    _ ≤ ∑ σ : Perm, p σ * M (σ k) :=
      Finset.sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left (hmax σ) (hp σ))
    _ = ∑ a : Fin 4, blockMass p {k} {a} * M a := by
      simp only [blockMass, Finset.image_singleton, Finset.singleton_inj, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp [ite_mul]
    _ = _ := by simp only [hb]; simp [blockMass, rowMarginal]

/-- The same probability law controls the H2 score for every spectrum and ordered triple. -/
theorem support_of_sparse_row (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (k x y : Fin 4)
    (hs : ∀ z, z ≠ x → z ≠ y → U.val k z = 0) (i j l : Fin 4)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (c : Fin 4 → ℂ)
    (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (s : Perm)
    (hmax : ∀ σ, f (liftedVertex i j l c σ) ≤ f (liftedVertex i j l c s)) :
    (∑ σ, weight U σ * f (liftedVertex i j l c σ)) ≤ f (liftedVertex i j l c s) := by
  have h := conditional_support_of_pairs U k (fun j hj a b =>
    ordered_nonneg_of_sparse U k x y hs j a b hj) i j l hij hil hjl c f
    (fun _ => f (liftedVertex i j l c s)) hmax
  have hm : ∑ a, rowMarginal U k a = 1 := by
    unfold rowMarginal
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U
  simpa only [← Finset.sum_mul, hm, one_mul] using h

end OMA.MDO4.SparseRow
