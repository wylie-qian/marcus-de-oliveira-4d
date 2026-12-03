import MDO4.AssignmentVarianceWitness
import Mathlib.Algebra.QuadraticDiscriminant

/-! A nonnegative assignment second moment implies every test with two varying rows. -/
namespace OMA.MDO4.JointTwoRowTests

open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Polarizing assignment squares gives the Cauchy bound for two row costs. -/
theorem two_row_cauchy (w : Equiv.Perm n → ℝ)
    (h : ∀ t : n → n → ℝ, 0 ≤ ∑ σ, w σ * (∑ k, t k (σ k))^2)
    (i j : n) (x y : n → ℝ) :
    (∑ σ, w σ * (x (σ i) * y (σ j)))^2 ≤
      (∑ σ, w σ * x (σ i)^2) * (∑ σ, w σ * y (σ j)^2) := by
  let A := ∑ σ, w σ * x (σ i)^2
  let C := ∑ σ, w σ * (x (σ i) * y (σ j))
  let B := ∑ σ, w σ * y (σ j)^2
  have hquad (r : ℝ) : 0 ≤ A*(r*r)+(2*C)*r+B := by
    let t (k a : n) := (if k = i then r*x a else 0) + (if k = j then y a else 0)
    have ht (σ : Equiv.Perm n) : (∑ k, t k (σ k)) = r*x (σ i)+y (σ j) := by
      simp [t, Finset.sum_add_distrib]
    have hsum : (∑ σ, w σ * (r*x (σ i)+y (σ j))^2) = A*(r*r)+(2*C)*r+B := by
      calc
        _ = ∑ σ, ((w σ * x (σ i)^2)*(r*r) +
            (w σ * (x (σ i)*y (σ j)))*(2*r) + w σ * y (σ j)^2) := by
          exact Finset.sum_congr rfl fun σ _ => by ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, A, B, C]
          ring
    simpa only [ht, hsum] using h t
  have hd := discrim_le_zero hquad
  rw [discrim] at hd
  change C^2 ≤ A*B
  nlinarith only [hd]

private theorem singleton_expectation (w : Equiv.Perm n → ℝ) (i : n) (x : n → ℝ) :
    (∑ σ, w σ * x (σ i)) = ∑ a, blockMass w {i} {a} * x a := by
  simp only [blockMass, Finset.image_singleton, Finset.singleton_inj, Finset.sum_mul,
    ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private theorem split_product (f : n → ℝ) {i j : n} (hij : i ≠ j) :
    (∏ k, f k) = (f i * f j) * ∏ k ∈ Finset.univ \ {i, j}, f k := by
  simpa only [Finset.prod_pair hij, mul_comm] using
    (Finset.prod_sdiff (f := f) (Finset.subset_univ ({i, j} : Finset n))).symm

/-- From the second-moment condition, the weighted Hadamard bound holds for
every real test whose rows outside a designated pair are constant. -/
theorem two_row_hadamard (w : Equiv.Perm n → ℝ) (hw : ∑ σ, w σ = 1)
    (h : ∀ t : n → n → ℝ, 0 ≤ ∑ σ, w σ * (∑ k, t k (σ k))^2)
    {i j : n} (hij : i ≠ j) (t : n → n → ℝ)
    (ht : ∀ k ∉ ({i, j} : Finset n), ∀ a, t k a = t k k) :
    (∑ σ, w σ * ∏ k, t k (σ k))^2 ≤
      ∏ k, ∑ a, blockMass w {k} {a} * t k a^2 := by
  let R : Finset n := Finset.univ \ {i, j}
  let c := ∏ k ∈ R, t k k
  let B (k : n) := ∑ a, blockMass w {k} {a} * t k a^2
  have hm (k : n) : (∑ a, blockMass w {k} {a}) = 1 := by
    have he := singleton_expectation w k (fun _ => (1 : ℝ))
    simpa only [mul_one, hw] using he.symm
  have hl (σ : Equiv.Perm n) : (∏ k, t k (σ k)) = (t i (σ i)*t j (σ j))*c := by
    rw [split_product (fun k => t k (σ k)) hij]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    exact ht k (Finset.mem_sdiff.mp hk).2 (σ k)
  have hr (k : n) (hk : k ∈ R) : B k = (t k k)^2 := by
    unfold B
    simp_rw [ht k (Finset.mem_sdiff.mp hk).2]
    rw [← Finset.sum_mul, hm, one_mul]
  have hp : (∏ k, B k) = B i*B j*c^2 := by
    rw [split_product B hij]
    congr 1
    unfold c
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl hr
  change _ ≤ ∏ k, B k
  simp_rw [hl, ← mul_assoc]
  rw [← Finset.sum_mul, mul_pow, hp]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg c)
  have hc := two_row_cauchy w h i j (t i) (t j)
  rw [singleton_expectation w i (fun a => t i a^2),
    singleton_expectation w j (fun a => t j a^2)] at hc
  simpa only [mul_assoc, B] using hc

/-- The signed relaxed witness satisfies the full-amplitude bound for every
choice of two varying rows and every choice of constants in the other rows. -/
theorem relaxed_two_rows {i j : Fin 4} (hij : i ≠ j) (t : Fin 4 → Fin 4 → ℝ)
    (ht : ∀ k ∉ ({i, j} : Finset (Fin 4)), ∀ a, t k a = t k k) :
    (∑ σ : RelaxedWitness.Perm, RelaxedWitness.weight σ * ∏ k, t k (σ k))^2 ≤
      ∏ k, ∑ a, ((RelaxedWitness.table k a : ℝ)/10000) * t k a^2 := by
  have h := two_row_hadamard RelaxedWitness.weight RelaxedWitness.total_weight
    (fun s => (sq_nonneg _).trans (AssignmentVarianceWitness.mean_sq_le_mean_square s))
    hij t ht
  simpa only [RelaxedWitness.block_eq, RelaxedWitness.singleton_num] using h

end OMA.MDO4.JointTwoRowTests
