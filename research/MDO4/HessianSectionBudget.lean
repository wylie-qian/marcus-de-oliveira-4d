import MDO4.SectionBudget
import MDO4.SpectralTangent

/-! Excluding real matching lifts on section roots gives the original support budget. -/

namespace OMA.MDO4.HessianSectionBudget

open Matrix SpectralCubic
open SectionBudget (evaluate evaluate_sectionGap)
open BlockGapRelabel (Mat rankTwoGap)
open SpectralCoefficientBound (sectionGap)
open SpectralTangent (heightScore)
open SpectralMatching (basisIndex hessian)
open BlockGapCoordinates (ordinary ordinaryCost expectation exceptional)
open SevenContactTarget (positiveSupport)
open SpectralOrbit (Unitary4)
open scoped BigOperators Matrix

private theorem cubic_scale (a : ℝ) (g : Fin 14 → ℝ) : cubic (a • g) = a^3 * cubic g := by
  simp only [cubic, polar, SpectralCubic.hessian_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- A strict budget failure gives a positive section root. A normalized lift exclusion can
use any additional information about the restricted ordinary coefficients. -/
theorem contradiction_of_root_exclusion {s : ℕ} (axes : Fin s ↪ Fin 13) (q : MvPolynomial (Fin s) ℤ)
    (hSquare : SpectralEliminant.eliminant (sectionGap axes) =
      -(432 : MvPolynomial (Fin s) ℤ) * q^2)
    (U : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ) (hr : A.rank ≤ 2) (hμ : 0 < μ)
    (hx : ∀ i, 0 ≤ x i) (hgap : ∀ p, rankTwoGap A M p = μ * (exceptional p + ∑ i, x i * ordinary i p))
    (hs : positiveSupport x = Finset.univ.map axes)
    (hFailure : (∑ i, x i * ordinaryCost (weight U) i) < -expectation (weight U) exceptional)
    (hExclude : ∀ y : Fin s → ℝ, y = x ∘ axes → (∀ i, 0 < y i) →
      (∑ a, y a * ordinaryCost (weight U) (axes a)) < -expectation (weight U) exceptional →
      evaluate y q = 0 →
      let g := evaluate y ∘ sectionGap axes
      quadratic g ≠ 0 ∧ ¬ ∃ z : Fin 14 → ℂ,
        (fun i => (z i).re) = heightScore g ∧ hessian z *ᵥ z = 0) : False := by
  let y : Fin s → ℝ := x ∘ axes
  have hy (i : Fin s) : 0 < y i := by
    have hm : axes i ∈ positiveSupport x := by
      rw [hs]
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    change 0 < x (axes i)
    simpa [positiveSupport] using hm
  have hsum (v : Fin 13 → ℝ) : (∑ i, x i * v i) = ∑ i : Fin s, y i * v (axes i) := by
    have h : (∑ i, x i * v i) = ∑ i ∈ Finset.univ.map axes, x i * v i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hn : ¬ 0 < x i := fun hp => hi (hs ▸ (by simpa [positiveSupport] using hp : i ∈ positiveSupport x))
      rw [le_antisymm (le_of_not_gt hn) (hx i), zero_mul]
    rw [h, Finset.sum_map]
    rfl
  let g := evaluate y ∘ sectionGap axes
  have hg (i : Fin 14) : M - (coordinates A i).re = μ * g i := by
    have h := hgap (basisIndex i)
    change M - (coordinates A i).re = _ at h
    unfold g
    rw [Function.comp_apply, evaluate_sectionGap, ← hsum (fun j => ordinary j (basisIndex i))]
    exact h
  have he := SpectralEliminant.map_eliminant (evaluate y) (sectionGap axes)
  change evaluate y (SpectralEliminant.eliminant (sectionGap axes)) = SpectralEliminant.eliminant g at he
  rw [SectionBudget.eliminant_zero_of_scaled_gap A M μ g hr hμ hg, hSquare,
    map_mul, map_neg, map_ofNat, map_pow] at he
  have hq : evaluate y q = 0 := by
    by_contra h
    exact (mul_ne_zero (by norm_num) (pow_ne_zero _ h)) he
  rw [hsum] at hFailure
  obtain ⟨hk, hno⟩ := hExclude y rfl hy hFailure hq
  have hscores : (fun i => (coordinates A i).re) = μ • ((M/μ) • ones - g) := by
    funext i
    change (coordinates A i).re = μ * ((M/μ)*1 - g i)
    calc
      _ = M - μ * g i := by linarith only [hg i]
      _ = _ := by field_simp [hμ.ne']
  have hc := (real_constraints_of_rank_le_two A hr).1
  rw [hscores, cubic_scale] at hc
  have hc' := (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ hμ.ne')
  have hheight : M/μ = cubic g / (3*quadratic g) := by
    rw [cubic_negShift] at hc'
    apply (eq_div_iff (mul_ne_zero (by norm_num) hk)).mpr
    nlinarith only [hc']
  rw [hheight] at hscores
  exact SpectralTangent.no_scaled_rank_two_of_no_matching_lift (heightScore g) hno μ hμ.ne' A hr hscores

/-- Excluding complex matching lifts on all positive section roots gives the budget independently
of the ordinary costs. -/
theorem budgetOn_of_root_exclusion {s : ℕ} (axes : Fin s ↪ Fin 13) (q : MvPolynomial (Fin s) ℤ)
    (hSquare : SpectralEliminant.eliminant (sectionGap axes) =
      -(432 : MvPolynomial (Fin s) ℤ) * q^2)
    (hExclude : ∀ y : Fin s → ℝ, (∀ i, 0 < y i) → evaluate y q = 0 →
      let g := evaluate y ∘ sectionGap axes
      quadratic g ≠ 0 ∧ ¬ ∃ z : Fin 14 → ℂ,
        (fun i => (z i).re) = heightScore g ∧ hessian z *ᵥ z = 0) :
    BudgetSymmetry.BudgetOn (Finset.univ.map axes) := by
  intro U A M μ x hr hμ hx hgap hs _
  by_contra! hFailure
  exact contradiction_of_root_exclusion axes q hSquare U A M μ x hr hμ hx hgap hs hFailure
    (fun y _ hy _ hz => hExclude y hy hz)

end OMA.MDO4.HessianSectionBudget
