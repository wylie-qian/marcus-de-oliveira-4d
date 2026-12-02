import MDO4.PairMarginal

/-! A squared-norm identity for the signed variance of arbitrary real assignment costs. -/
namespace OMA.MDO4.AssignmentVariance

open scoped BigOperators ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

private noncomputable def mean (U : unitary (Matrix n n ℂ)) (t : n → n → ℝ) (i : n) : ℝ :=
  ∑ a, t i a * Complex.normSq (U.val i a)

/-- The row-weighted matrix multiplied on the right by the adjoint of the unitary. -/
noncomputable def moment (U : unitary (Matrix n n ℂ)) (t : n → n → ℝ) (i k : n) : ℂ :=
  ∑ a, (t i a : ℂ) * U.val i a * conj (U.val k a)

private theorem first (U : unitary (Matrix n n ℂ)) (i : n) (x : n → ℝ) :
    ∑ σ : Equiv.Perm n, weight U σ * x (σ i) = ∑ a, x a * Complex.normSq (U.val i a) := by
  simp_rw [← rowMarginal_eq_normSq, rowMarginal, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite, mul_comm]

private theorem second (U : unitary (Matrix n n ℂ)) (i j : n) (x y : n → ℝ) :
    ∑ σ : Equiv.Perm n, weight U σ * (x (σ i) * y (σ j)) =
      ∑ a, ∑ b, (x a * y b) * orderedPairMass U i j a b := by
  let z (σ : Equiv.Perm n) (a b : n) := if σ i = a ∧ σ j = b then (x a*y b)*weight U σ else 0
  calc
    _ = ∑ σ, ∑ a, ∑ b, z σ a b := by simp [z, ite_and, mul_comm]
    _ = ∑ a, ∑ b, ∑ σ, z σ a b := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by simp only [z, orderedPairMass, Finset.mul_sum, mul_ite, mul_zero]

private theorem diagonal (U : unitary (Matrix n n ℂ)) (t : n → n → ℝ) (i : n) :
    moment U t i i = (mean U t i : ℂ) := by
  simp [moment, mean, mul_assoc, Complex.mul_conj]

private theorem off_diagonal (U : unitary (Matrix n n ℂ)) (t : n → n → ℝ) {i j : n} (h : i ≠ j) :
    ∑ σ : Equiv.Perm n, weight U σ * (t i (σ i) * t j (σ j)) =
      mean U t i * mean U t j - (moment U t i j * moment U t j i).re := by
  rw [second]
  rw [mul_comm (mean U t i) (mean U t j), mul_comm (moment U t i j) (moment U t j i)]
  unfold mean moment
  simp only [Finset.sum_mul, Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [orderedPairMass_eq U i j a b h]
  simp only [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem row_norm (U : unitary (Matrix n n ℂ)) (t : n → n → ℝ) (i : n) :
    ∑ k, Complex.normSq (moment U t i k) = ∑ a, t i a ^ 2 * Complex.normSq (U.val i a) := by
  let T : Matrix n n ℂ := Matrix.of fun j a => (t j a : ℂ) * U.val j a
  have h : (T * star U.val) * star (T * star U.val) = T * star T := by
    rw [star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc (star U.val), Unitary.coe_star_mul_self, one_mul]
  simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re,
    Complex.normSq_mul, Complex.normSq_ofReal, moment, T, Matrix.of_apply, pow_two] using
    congrArg (fun M : Matrix n n ℂ => (M i i).re) h

private theorem cross (U : unitary (Matrix n n ℂ)) (t : n → n → ℝ) (i j : n) :
    ∑ σ : Equiv.Perm n, weight U σ * (t i (σ i) * t j (σ j)) =
      (if i = j then ∑ k, Complex.normSq (moment U t i k) else 0) +
        mean U t i * mean U t j - (moment U t i j * moment U t j i).re := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, row_norm, diagonal]
    simpa [Complex.mul_re, pow_two] using first U i (fun a => t i a * t i a)
  · simpa [h] using off_diagonal U t h

private theorem first_sum (U : unitary (Matrix n n ℂ)) (t : n → n → ℝ) :
    (∑ σ : Equiv.Perm n, weight U σ * ∑ i, t i (σ i)) = ∑ i, mean U t i := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => first U i (t i))

private theorem second_sum (U : unitary (Matrix n n ℂ)) (t : n → n → ℝ) :
    (∑ σ : Equiv.Perm n, weight U σ * (∑ i, t i (σ i))^2) =
      (∑ i, ∑ j, Complex.normSq (moment U t i j)) + (∑ i, mean U t i)^2 -
        ∑ i, ∑ j, (moment U t i j * moment U t j i).re := by
  calc
    _ = ∑ σ : Equiv.Perm n, ∑ i, ∑ j, weight U σ * (t i (σ i) * t j (σ j)) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, ∑ σ : Equiv.Perm n, weight U σ * (t i (σ i) * t j (σ j)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [cross U t]
      simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, pow_two, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

private theorem norm_difference (a b : ℂ) :
    Complex.normSq (a - conj b) = Complex.normSq a + Complex.normSq b - 2*(a*b).re := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, Complex.mul_re]
  ring

/-- Twice the signed variance of an assignment cost is the squared Frobenius norm
of the difference between its row-weighted moment matrix and the adjoint. -/
theorem twice_variance (U : unitary (Matrix n n ℂ)) (t : n → n → ℝ) :
    2 * ((∑ σ : Equiv.Perm n, weight U σ * (∑ i, t i (σ i))^2) -
        (∑ σ : Equiv.Perm n, weight U σ * ∑ i, t i (σ i))^2) =
      ∑ i, ∑ j, Complex.normSq (moment U t i j - conj (moment U t j i)) := by
  rw [first_sum, second_sum]
  simp_rw [norm_difference, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => Complex.normSq (moment U t j i))]
  ring

theorem mean_sq_le_mean_square (U : unitary (Matrix n n ℂ)) (t : n → n → ℝ) :
    (∑ σ : Equiv.Perm n, weight U σ * ∑ i, t i (σ i))^2 ≤
      ∑ σ : Equiv.Perm n, weight U σ * (∑ i, t i (σ i))^2 := by
  have h := twice_variance U t
  have hpos : 0 ≤ ∑ i, ∑ j, Complex.normSq (moment U t i j - conj (moment U t j i)) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
  linarith

end OMA.MDO4.AssignmentVariance
