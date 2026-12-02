import Mathlib

/-!
# The term bound with a zero permutation diagonal

The real sign pattern below orients every derangement term positively in
the determinant. Signing the entrywise square roots of a nonnegative matrix
with row sums one and zero diagonal gives a matrix with unit row norms.
Hadamard's inequality bounds the sum of the term caps by one. If the signed
weights have total mass one, all of them must therefore be nonnegative.
-/

namespace MDO4

/-- A term cap gives both weighted AM–GM inequalities. For a permutation,
take `x` and `y` to be the products for the two complementary pairs of rows. -/
theorem term_bound_amgm {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : w ^ 2 ≤ x * y)
    (m n : ℝ) :
    0 ≤ m ^ 2 * x + n ^ 2 * y - 2 * m * n * w ∧
      0 ≤ m ^ 2 * x + n ^ 2 * y + 2 * m * n * w := by
  have hsum : 0 ≤ m ^ 2 * x + n ^ 2 * y := by positivity
  have hsquare : (2 * m * n * w) ^ 2 ≤ (m ^ 2 * x + n ^ 2 * y) ^ 2 := by
    apply sub_nonneg.mp
    calc
      _ = (m ^ 2 * x - n ^ 2 * y) ^ 2 + 4 * (m * n) ^ 2 * (x * y - w ^ 2) := by ring
      _ ≥ 0 := add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr hw))
  have habs := sq_le_sq.mp hsquare
  rw [abs_of_nonneg hsum] at habs
  obtain ⟨hlower, hupper⟩ := abs_le.mp habs
  exact ⟨sub_nonneg.mpr hupper, by linarith only [hlower]⟩

end MDO4

namespace MDO4.ZeroDiagonal

open scoped BigOperators Matrix

abbrev Perm := Equiv.Perm (Fin 4)

private def signPattern : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 1, 1; -1, 0, -1, 1; -1, 1, 0, -1; -1, -1, 1, 0]

private theorem sign_entries :
    ∀ r c : Fin 4, r ≠ c → signPattern r c ^ 2 = 1 := by
  decide

private theorem sign_terms : ∀ σ : Perm, (∀ r, σ r ≠ r) →
    (Equiv.Perm.sign σ : ℤ) * ∏ r, signPattern r (σ r) = 1 := by
  decide

private lemma four_prod_le_one {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : a + b + c + d = 4) : a * b * c * d ≤ 1 := by
  have hab : a * b ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hcd : c * d ≤ ((c + d) / 2) ^ 2 := by nlinarith [sq_nonneg (c - d)]
  have hsum : c + d = 4 - (a + b) := by linarith
  have hmeans : (a + b) / 2 * ((c + d) / 2) ≤ 1 := by
    rw [hsum]
    nlinarith [sq_nonneg (a + b - 2)]
  calc
    a * b * c * d = (a * b) * (c * d) := by ring
    _ ≤ ((a + b) / 2) ^ 2 * ((c + d) / 2) ^ 2 :=
      mul_le_mul hab hcd (mul_nonneg hc hd) (sq_nonneg _)
    _ = ((a + b) / 2 * ((c + d) / 2)) ^ 2 := by ring
    _ ≤ 1 := by
      simpa using (pow_le_pow_left₀ (by positivity : 0 ≤ (a + b) / 2 * ((c + d) / 2)) hmeans 2)

private lemma det_le_one_of_unit_rows (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hrow : ∀ r, ∑ c, (A r c) ^ 2 = 1) : A.det ≤ 1 := by
  let G := A * A.transpose
  have hG : G.PosSemidef := by
    simpa [G, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  have htrace : G.trace = 4 := by
    unfold Matrix.trace
    calc
      (∑ i, G i i) = ∑ _ : Fin 4, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        simpa [G, Matrix.mul_apply, pow_two] using hrow i
      _ = 4 := by simp
  let e := hG.isHermitian.eigenvalues
  have he : ∑ i, e i = 4 := by
    rw [hG.isHermitian.trace_eq_sum_eigenvalues] at htrace
    simpa [e] using htrace
  have hprod : ∏ i, e i ≤ 1 := by
    simpa only [Fin.prod_univ_four] using
      four_prod_le_one (hG.eigenvalues_nonneg 0) (hG.eigenvalues_nonneg 1)
        (hG.eigenvalues_nonneg 2) (hG.eigenvalues_nonneg 3)
        (by simpa only [e, Fin.sum_univ_four] using he)
  have hdet : A.det ^ 2 ≤ 1 := by
    calc
      A.det ^ 2 = G.det := by simp [G, Matrix.det_mul, pow_two]
      _ ≤ 1 := by rw [hG.isHermitian.det_eq_prod_eigenvalues]; simpa [e] using hprod
  have habs : |A.det| ≤ 1 := by
    simpa using (sq_le_sq.mp (show A.det ^ 2 ≤ (1 : ℝ) ^ 2 by simpa using hdet))
  exact (le_abs_self _).trans habs

theorem sum_caps_le_one (B : Matrix (Fin 4) (Fin 4) ℝ)
    (hB : ∀ r c, 0 ≤ B r c) (hrow : ∀ r, ∑ c, B r c = 1)
    (hdiag : ∀ r, B r r = 0) :
    ∑ σ : Perm, ∏ r, Real.sqrt (B r (σ r)) ≤ 1 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := fun r c => (signPattern r c : ℝ) * Real.sqrt (B r c)
  have hA (r : Fin 4) : ∑ c, (A r c) ^ 2 = 1 := by
    rw [← hrow r]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : r = c
    · subst c
      simp [A, hdiag]
    · have hs : (signPattern r c : ℝ) ^ 2 = 1 := by exact_mod_cast sign_entries r c h
      simp [A, mul_pow, hs, Real.sq_sqrt (hB r c)]
  have hdet : A.det = ∑ σ : Perm, ∏ r, Real.sqrt (B r (σ r)) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    change ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (∏ r, (signPattern r (σ r) : ℝ) * Real.sqrt (B r (σ r))) = _
    rw [Finset.prod_mul_distrib, ← mul_assoc]
    by_cases h : ∀ r, σ r ≠ r
    · have hs : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r, (signPattern r (σ r) : ℝ) = 1 := by
        exact_mod_cast sign_terms σ h
      rw [hs, one_mul]
    · push Not at h
      obtain ⟨r, hr⟩ := h
      have hz : ∏ j, Real.sqrt (B j (σ j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr, hdiag])
      rw [hz, mul_zero]
  rw [← hdet]
  exact det_le_one_of_unit_rows A hA

theorem weights_nonnegative (B : Matrix (Fin 4) (Fin 4) ℝ) (w : Perm → ℝ)
    (hB : ∀ r c, 0 ≤ B r c) (hrow : ∀ r, ∑ c, B r c = 1)
    (hdiag : ∀ r, B r r = 0) (hmass : ∑ σ : Perm, w σ = 1)
    (hterm : ∀ σ : Perm, w σ ^ 2 ≤ ∏ r, B r (σ r)) : ∀ σ, 0 ≤ w σ := by
  have hbound (σ : Perm) : |w σ| ≤ ∏ r, Real.sqrt (B r (σ r)) := by
    have hnonneg : 0 ≤ ∏ r, Real.sqrt (B r (σ r)) := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    have hsquare : (∏ r, Real.sqrt (B r (σ r))) ^ 2 = ∏ r, B r (σ r) := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl (fun r _ => Real.sq_sqrt (hB r (σ r)))
    rw [← abs_of_nonneg hnonneg]
    exact sq_le_sq.mp (hsquare ▸ hterm σ)
  have hsum : ∑ σ : Perm, |w σ| ≤ 1 :=
    (Finset.sum_le_sum fun σ _ => hbound σ).trans (sum_caps_le_one B hB hrow hdiag)
  intro σ
  by_contra! hσ
  have hlt : ∑ τ : Perm, w τ < ∑ τ : Perm, |w τ| := by
    apply Finset.sum_lt_sum (fun τ _ => le_abs_self (w τ))
    refine ⟨σ, Finset.mem_univ σ, ?_⟩
    rw [abs_of_neg hσ]
    linarith
  linarith

theorem weights_nonnegative_of_zero_transversal (B : Matrix (Fin 4) (Fin 4) ℝ)
    (w : Perm → ℝ) (δ : Perm) (hB : ∀ r c, 0 ≤ B r c)
    (hrow : ∀ r, ∑ c, B r c = 1) (hzeros : ∀ r, B r (δ r) = 0)
    (hmass : ∑ σ : Perm, w σ = 1) (hterm : ∀ σ : Perm, w σ ^ 2 ≤ ∏ r, B r (σ r)) :
    ∀ σ, 0 ≤ w σ := by
  let B' : Matrix (Fin 4) (Fin 4) ℝ := fun r c => B r (δ c)
  let w' : Perm → ℝ := fun τ => w (δ * τ)
  have hrow' (r : Fin 4) : ∑ c, B' r c = 1 := (Equiv.sum_comp δ (B r)).trans (hrow r)
  have hmass' : ∑ τ : Perm, w' τ = 1 := (Equiv.sum_comp (Equiv.mulLeft δ) w).trans hmass
  have hterm' (τ : Perm) : w' τ ^ 2 ≤ ∏ r, B' r (τ r) := hterm (δ * τ)
  intro σ
  simpa [w', ← mul_assoc] using
    weights_nonnegative B' w' (fun r c => hB r (δ c)) hrow' hzeros hmass' hterm' (δ⁻¹ * σ)

end MDO4.ZeroDiagonal
