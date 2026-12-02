import MDO4.RelaxedOrdersData
import MDO4.Weights
import Mathlib.Analysis.Convex.Birkhoff
import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1

/-! Disjoint swaps detect additive assignment scores. This includes the
boundary case in the seven-contact argument. -/

namespace OMA.MDO4.SpectralBoundary

open scoped BigOperators Matrix
open RelaxedOrders (permutation)
open Matrix

abbrev Perm := Equiv.Perm (Fin 4)

/-- Four permutation indices of each of fourteen independent disjoint-swap rectangles. -/
def rectangle : Fin 14 → Fin 4 → Fin 24 :=
  ![![0, 6, 1, 7],
    ![0, 14, 5, 16],
    ![0, 21, 2, 23],
    ![1, 20, 3, 22],
    ![1, 15, 4, 17],
    ![2, 12, 3, 13],
    ![2, 8, 4, 10],
    ![3, 9, 5, 11],
    ![4, 18, 5, 19],
    ![6, 12, 11, 17],
    ![6, 19, 8, 22],
    ![7, 18, 9, 23],
    ![7, 13, 10, 16],
    ![8, 14, 9, 15]]

def difference {K : Type*} [AddCommGroup K] (g : Fin 24 → K) (i : Fin 14) : K :=
  g (rectangle i 0) - g (rectangle i 1) - g (rectangle i 2) + g (rectangle i 3)

/-- The rectangular multiplicative identity holds for all permutation products. -/
theorem product_rectangle (Z : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 14) :
    let v := fun k => ∏ j, Z j (permutation k j)
    v (rectangle i 0) * v (rectangle i 3) = v (rectangle i 1) * v (rectangle i 2) := by
  fin_cases i <;> simp [rectangle, permutation, Fin.prod_univ_four] <;> ring

private def assignment {K : Type*} [CommRing K] (g : Fin 24 → K) : Matrix (Fin 4) (Fin 4) K :=
  !![-g 2 + g 3 + g 4, -g 2 + g 4 + g 9, g 0 - g 1 + g 12 - 2 * g 2 + g 3 + g 4 - g 6 + g 9, g 0 - g 1 + g 18 - 2 * g 2 + g 3 + g 4 - g 6 + g 9;
    -g 0 + g 1 + g 2 - g 4 + g 6 - g 9, g 1 + g 2 - g 3 - g 4, g 2 - g 4, 0;
    g 8 - g 9, g 2 - g 3, g 0 - g 1, 0;
    0, 0, 0, 0]

/-- Vanishing double differences characterize additive assignment scores on
all twenty-four permutations, without a rank assumption on the scores. -/
theorem additive_of_rectangles {K : Type*} [Field K] [CharZero K] (g : Fin 24 → K)
    (hz : ∀ i, difference g i = 0) :
    ∃ a : Matrix (Fin 4) (Fin 4) K, ∀ p, g p = ∑ i, a i (permutation p i) := by
  refine ⟨assignment g, ?_⟩
  intro p
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  have h4 := hz 4
  have h5 := hz 5
  have h6 := hz 6
  have h7 := hz 7
  have h8 := hz 8
  have h9 := hz 9
  have h10 := hz 10
  have h11 := hz 11
  have h12 := hz 12
  have h13 := hz 13
  simp [difference, rectangle] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  fin_cases p
  · simp [assignment, permutation, Fin.sum_univ_four]
  · simp [assignment, permutation, Fin.sum_univ_four]
  · simp [assignment, permutation, Fin.sum_univ_four]
  · simp [assignment, permutation, Fin.sum_univ_four]
  · simp [assignment, permutation, Fin.sum_univ_four]
    ring
  · simp [assignment, permutation, Fin.sum_univ_four]
    linear_combination -1/2 * h0 - 1/2 * h1 + 1/2 * h12 + 1/2 * h13 + 1/2 * h4 + 1/2 * h5 + 1/2 * h6 - 1/2 * h7 - 1/2 * h9
  · simp [assignment, permutation, Fin.sum_univ_four]
    ring
  · simp [assignment, permutation, Fin.sum_univ_four]
    linear_combination h0
  · simp [assignment, permutation, Fin.sum_univ_four]
    ring
  · simp [assignment, permutation, Fin.sum_univ_four]
    ring
  · simp [assignment, permutation, Fin.sum_univ_four]
    linear_combination h6
  · simp [assignment, permutation, Fin.sum_univ_four]
    linear_combination -1/2 * h0 - 1/2 * h1 + 1/2 * h12 + 1/2 * h13 + 1/2 * h4 + 1/2 * h5 + 1/2 * h6 + 1/2 * h7 - 1/2 * h9
  · simp [assignment, permutation, Fin.sum_univ_four]
    ring
  · simp [assignment, permutation, Fin.sum_univ_four]
    linear_combination h5
  · simp [assignment, permutation, Fin.sum_univ_four]
    linear_combination -1/2 * h0 - 1/2 * h1 + 1/2 * h12 - 1/2 * h13 - 1/2 * h4 + 1/2 * h5 + 1/2 * h6 + 1/2 * h7 + 1/2 * h9
  · simp [assignment, permutation, Fin.sum_univ_four]
    linear_combination -1/2 * h0 - 1/2 * h1 + 1/2 * h12 + 1/2 * h13 - 1/2 * h4 + 1/2 * h5 + 1/2 * h6 + 1/2 * h7 + 1/2 * h9
  · simp [assignment, permutation, Fin.sum_univ_four]
    linear_combination -h0 + h12 + h5 + h6
  · simp [assignment, permutation, Fin.sum_univ_four]
    linear_combination -1/2 * h0 - 1/2 * h1 + 1/2 * h12 + 1/2 * h13 + 1/2 * h4 + 1/2 * h5 + 1/2 * h6 + 1/2 * h7 + 1/2 * h9
  · simp [assignment, permutation, Fin.sum_univ_four]
    ring
  · simp [assignment, permutation, Fin.sum_univ_four]
    linear_combination -1/2 * h0 - 1/2 * h1 + 1/2 * h12 + 1/2 * h13 + 1/2 * h4 + 1/2 * h5 + 1/2 * h6 - 1/2 * h7 + h8 - 1/2 * h9
  · simp [assignment, permutation, Fin.sum_univ_four]
    linear_combination -1/2 * h0 - 1/2 * h1 + h10 + 1/2 * h12 + 1/2 * h13 - h3 + 1/2 * h4 + 1/2 * h5 + 1/2 * h6 - 1/2 * h7 + h8 - 1/2 * h9
  · simp [assignment, permutation, Fin.sum_univ_four]
    linear_combination -h0 + h11 - h2
  · simp [assignment, permutation, Fin.sum_univ_four]
    linear_combination -1/2 * h0 - 1/2 * h1 + h10 + 1/2 * h12 + 1/2 * h13 + 1/2 * h4 + 1/2 * h5 + 1/2 * h6 - 1/2 * h7 + h8 - 1/2 * h9
  · simp [assignment, permutation, Fin.sum_univ_four]
    linear_combination -h0 + h11

private theorem expectation (w : Perm → ℝ) (a : Matrix (Fin 4) (Fin 4) ℝ) :
    (∑ σ, w σ * (∑ i, a i (σ i))) =
      ∑ i, ∑ j, (∑ σ, if σ i = j then w σ else 0) * a i j := by
  simp only [Finset.mul_sum, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp

/-- A true unitary's signed law satisfies every additive assignment support bound. -/
theorem additive_support (U : unitary (Matrix (Fin 4) (Fin 4) ℂ))
    (a : Matrix (Fin 4) (Fin 4) ℝ) (M : ℝ) (h : ∀ σ : Perm, ∑ i, a i (σ i) ≤ M) :
    (∑ σ, weight U σ * (∑ i, a i (σ i))) ≤ M := by
  let B : Matrix (Fin 4) (Fin 4) ℝ := rowMarginal U
  have mass : (∑ σ, weight U σ) = 1 :=
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U
  have hB : B ∈ doublyStochastic ℝ (Fin 4) := by
    apply mem_doublyStochastic_iff_sum.mpr
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · change 0 ≤ rowMarginal U i j
      rw [rowMarginal_eq_normSq]
      exact Complex.normSq_nonneg _
    · simp only [B, rowMarginal]
      rw [Finset.sum_comm]
      simpa using mass
    · simp only [B, rowMarginal]
      rw [Finset.sum_comm]
      simpa [← Equiv.eq_symm_apply] using mass
  obtain ⟨p, hp, hmass, he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hB
  have heval (i j : Fin 4) : (∑ σ, if σ i = j then p σ else 0) = B i j := by
    have h' := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j) he
    simpa [Matrix.sum_apply, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, Matrix.smul_apply,
      PEquiv.toMatrix, smul_eq_mul, mul_ite] using h'
  have heq : (∑ σ, weight U σ * (∑ i, a i (σ i))) = ∑ σ, p σ * (∑ i, a i (σ i)) := by
    rw [expectation, expectation]
    simp only [heval]
    rfl
  rw [heq]
  calc
    _ ≤ ∑ σ, p σ * M := Finset.sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left (h σ) (hp σ))
    _ = M := by rw [← Finset.sum_mul, hmass, one_mul]

end OMA.MDO4.SpectralBoundary
