import MDO4.RelaxedWitness
import MDO4.WeightedRowBound

/-! A real four-row test separates the all-orders relaxed law from unitary determinant weights. -/
namespace OMA.MDO4.WeightedRowWitness

open scoped BigOperators Matrix
open RelaxedWitness (Perm numerator table)

def test : Fin 4 → Fin 4 → ℤ :=
  ![![1,1,1,1], ![0,3,-3,-2], ![0,1,6,1], ![1,0,0,0]]

private def energy : Fin 4 → ℤ := ![10000,13663,11526,1203]

private def relabel : Fin 4 → Fin 4 → Fin 4 :=
  ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]]

def retainedTest (k i j : Fin 4) : ℤ := test (relabel k i) (relabel k j)

set_option maxRecDepth 8000 in
theorem all_deleted_rows : ∀ k : Fin 4,
    (∀ j, retainedTest k k j = 1) ∧
    (∑ σ : Perm, numerator σ * ∏ i, retainedTest k i (σ i)) = -4359 ∧
    ∀ i, ∑ j, table i j * retainedTest k i j ^ 2 = energy (relabel k i) := by decide +kernel

private def fourRows : Fin 4 → Fin 4 → ℤ :=
  ![![2,1,3,-2], ![1,2,-2,3], ![1,-3,-5,1], ![3,-1,-1,5]]

set_option maxRecDepth 6000 in
theorem four_row_certificate :
    (∑ σ : Perm, numerator σ * ∏ i, fourRows i (σ i)) = -38948 ∧
      ∀ i, ∑ j, table i j * fourRows i j ^ 2 = (![18381,18381,21064,21064] : Fin 4 → ℤ) i := by
  decide +kernel

set_option maxRecDepth 6000 in
theorem integer_certificate :
    (∑ σ : Perm, numerator σ * ∏ i, test i (σ i)) = -4359 ∧
      ∀ i, ∑ j, table i j * test i j ^ 2 = energy i := by decide +kernel

theorem strict_violation :
    (∏ i, ∑ j, ((table i j : ℝ) / 10000) * (test i j : ℝ) ^ 2) <
      (∑ σ : Perm, RelaxedWitness.weight σ * ∏ i, (test i (σ i) : ℝ)) ^ 2 := by
  have hmean : (∑ σ : Perm, RelaxedWitness.weight σ * ∏ i, (test i (σ i) : ℝ)) =
      (-4359 : ℝ) / 10000 := by
    rw [show (-4359 : ℝ) = ((-4359 : ℤ) : ℝ) by norm_num, ← integer_certificate.1]
    simp only [RelaxedWitness.weight, Int.cast_sum, Int.cast_mul, Int.cast_prod,
      Finset.sum_div, div_mul_eq_mul_div]
  have hrow (i : Fin 4) : (∑ j, ((table i j : ℝ) / 10000) * (test i j : ℝ)^2) =
      (energy i : ℝ) / 10000 := by
    rw [← integer_certificate.2 i]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Finset.sum_div, div_mul_eq_mul_div]
  simp_rw [hmean, hrow]
  rw [Fin.prod_univ_four, show energy 0 = 10000 from rfl, show energy 1 = 13663 from rfl,
    show energy 2 = 11526 from rfl, show energy 3 = 1203 from rfl]
  norm_num

/-- This strict test alone excludes realization of the fixed signed law. -/
theorem no_unitary_law :
    ¬ ∃ U : unitary (Matrix (Fin 4) (Fin 4) ℂ), ∀ σ, weight U σ = RelaxedWitness.weight σ := by
  rintro ⟨U,hU⟩
  have hB (i j : Fin 4) : rowMarginal U i j = (table i j : ℝ) / 10000 := by
    have h := RelaxedWitness.block_eq {i} {j}
    simpa [rowMarginal, blockMass, hU, RelaxedWitness.singleton_num] using h
  have bound := WeightedRowBound.weighted_product_sq_le U (fun i j => (test i j : ℝ))
  simp only [hU, hB] at bound
  exact (not_lt_of_ge bound) strict_violation

end OMA.MDO4.WeightedRowWitness
