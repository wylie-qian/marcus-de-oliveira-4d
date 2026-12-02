import MDO4.BudgetSymmetry

/-! Singular Hessians and the cubic equation for a normalized two-axis gap. -/
namespace OMA.MDO4.OrdinaryPairBudget

open scoped BigOperators Matrix
open Matrix SpectralCubic SpectralMatching
open BlockGapCoordinates (exceptional ordinary)
open BlockGapRelabel (Mat rankTwoGap)
open BudgetSymmetry (BudgetOn)
open SevenContactTarget (positiveSupport)

abbrev Vec := Fin 14 → ℝ

/-- Fourteen coordinates of the exceptional gap with two added ordinary blocks. -/
def pairGap (i j : Fin 13) (a b : ℝ) : Vec :=
  fun s => exceptional (basisIndex s) + a * ordinary i (basisIndex s) + b * ordinary j (basisIndex s)

private theorem cubic_smul_real (a : ℝ) (v : Vec) : cubic (a • v) = a^3 * cubic v := by
  simp only [cubic, polar, hessian_smul, smul_mulVec, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

/-- A positive rescaling of the gap preserves both equations for the real score. -/
theorem normalized_constraints (A : Mat) (M μ : ℝ) (g : Vec) (hA : A.rank ≤ 2) (hμ : 0 < μ)
    (hgap : ∀ s, M - (coordinates A s).re = μ * g s) :
    3 * (M / μ) * quadratic g = cubic g ∧ (hessian ((M / μ) • ones - g)).det = 0 := by
  let v : Vec := fun i => (coordinates A i).re
  have he : (M / μ) • ones - g = μ⁻¹ • v := by
    funext s
    change M/μ * 1 - g s = μ⁻¹ * (coordinates A s).re
    field_simp
    linarith only [hgap s]
  have ⟨hc,hd⟩ := real_constraints_of_rank_le_two A hA
  change cubic v = 0 at hc
  change (hessian v).det = 0 at hd
  have hz : cubic ((M/μ) • ones - g) = 0 := by rw [he, cubic_smul_real, hc, mul_zero]
  rw [cubic_negShift] at hz
  refine ⟨sub_eq_zero.mp hz, ?_⟩
  rw [he, hessian_smul, Matrix.det_smul, hd, mul_zero]

/-- Only the two retained axis contributions occur at the matching basis indices. -/
theorem pair_equations_of_support {S : Finset (Fin 13)} {i j : Fin 13} (hij : i ≠ j)
    (hs : S ⊆ {i,j}) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ t, 0 ≤ x t)
    (hg : ∀ p, rankTwoGap A M p = μ*(exceptional p + ∑ t, x t * ordinary t p))
    (hS : positiveSupport x = S) :
    3 * (M / μ) * quadratic (pairGap i j (x i) (x j)) = cubic (pairGap i j (x i) (x j)) ∧
      (hessian ((M / μ) • ones - pairGap i j (x i) (x j))).det = 0 := by
  classical
  apply normalized_constraints A M μ _ hA hμ
  intro s
  change rankTwoGap A M (basisIndex s) = _
  rw [hg]
  have he (p : Fin 24) : (∑ t, x t * ordinary t p) =
      ∑ t ∈ ({i,j} : Finset (Fin 13)), x t * ordinary t p := by
    apply Eq.symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ h
    have hn : ¬ 0 < x t := fun hp => h (hs (hS ▸ (by simpa [positiveSupport] using hp)))
    rw [le_antisymm (le_of_not_gt hn) (hx t), zero_mul]
  rw [he]
  simp [pairGap, hij, add_assoc]

/-- Nonsingularity at the forced height closes the budget on this support and all its faces. -/
theorem budgetOn_of_pair_nonsingular {i j : Fin 13} (hij : i ≠ j)
    (hn : ∀ a b m : ℝ, 0 ≤ a → 0 ≤ b →
      3*m*quadratic (pairGap i j a b) = cubic (pairGap i j a b) →
      (hessian (m • ones - pairGap i j a b)).det ≠ 0)
    {S : Finset (Fin 13)} (hs : S ⊆ {i,j}) : BudgetOn S := by
  intro U A M μ x hA hμ hx hg hS _
  have ⟨hc,hd⟩ := pair_equations_of_support hij hs A M μ x hA hμ hx hg hS
  exact False.elim (hn _ _ _ (hx _) (hx _) hc hd)

end OMA.MDO4.OrdinaryPairBudget
