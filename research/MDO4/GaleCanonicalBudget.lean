import MDO4.GaleCanonicalMatching
import MDO4.GaleIndexedGap
import MDO4.GaleQuarticContinuity
import MDO4.SevenContactTarget

/-! The signed quartic on normalized rank-two gaps and the canonical unitary inequality. -/
namespace OMA.MDO4.GaleCanonicalBudget

open scoped BigOperators
open BlockGapCoordinates (exceptional ordinary ordinaryCost expectation)
open BlockGapRelabel (Mat rankTwoGap)
open GaleIndexedQuartic (indexedQuartic)
open GaleMatchingCoordinates (extend)
open SevenContactTarget (CanonicalBudgetSupport positiveSupport)
open SpectralCubic (coordinates cubic ones quadratic)
open SpectralMatching (basisIndex)
open SpectralOrbit (Unitary4)

/-- The fourteen coordinates of the normalized canonical gap before restricting its support. -/
noncomputable def normalizedScores (x : Fin 13 → ℝ) (j : Fin 14) : ℝ :=
  exceptional (basisIndex j) + ∑ i, x i * ordinary i (basisIndex j)

/-- A division-free identity for a proposed signed polynomial on all matching coordinates. -/
def ClearedIdentity (q : (Fin 14 → ℝ) → ℝ) : Prop :=
  ∀ g, indexedQuartic ((cubic g/6) • ones - (quadratic g/2) • g) =
    -12 * (quadratic g/2)^7 * (extend g 2 * q g)

/-- A continuous factor of the cleared equation vanishes on every genuine normalized gap,
including those of zero quadratic height. -/
theorem zero_on_canonical_gap (q : (Fin 14 → ℝ) → ℝ) (hq : Continuous q)
    (hdiv : ClearedIdentity q) (A : Mat) (hA : A.rank ≤ 2) (M μ : ℝ) (hμ : 0 < μ)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hgap : ∀ p, rankTwoGap A M p = μ * (exceptional p + ∑ i, x i * ordinary i p)) :
    q (normalizedScores x) = 0 := by
  have hg (j : Fin 14) : M - (coordinates A j).re = μ * normalizedScores x j :=
    hgap (basisIndex j)
  obtain ⟨B,hB,hscore⟩ := GaleIndexedGap.exists_normalized A hA M μ hμ.ne' _ hg
  have he : Continuous (fun g : Fin 14 → ℝ => extend g 2) := by
    unfold extend
    fun_prop
  have h := GaleQuarticContinuity.factor_zero (fun g => extend g 2 * q g) (he.mul hq)
    (fun g => (GaleIndexedQuartic.indexedQuartic_eq_quartic _).symm.trans (hdiv g))
    B hB _ _ hscore
  exact (mul_eq_zero.mp h).resolve_left (GaleCanonicalMatching.canonical_neg x hx).ne

/-- A case can use either its signed polynomial or a separate exclusion of rank-two realization. -/
theorem canonical_budget_of_sign_or_exclusion (q : (Fin 14 → ℝ) → ℝ) (hq : Continuous q)
    (hdiv : ClearedIdentity q)
    (cases : ∀ (U : Unitary4) (x : Fin 13 → ℝ), (∀ i, 0 ≤ x i) →
      (positiveSupport x).card ≤ 6 → expectation (weight U) exceptional < 0 →
      (∑ i, x i * ordinaryCost (weight U) i) < -expectation (weight U) exceptional →
      q (normalizedScores x) ≠ 0 ∨
        ¬ ∃ (B : Mat) (t : ℝ), B.rank ≤ 2 ∧
          (fun i => (coordinates B i).re) = t • ones - normalizedScores x) :
    CanonicalBudgetSupport := by
  intro U A M μ x hA hμ hx hgap hs he
  apply le_of_not_gt
  intro hlt
  rcases cases U x hx hs he hlt with hn | h
  · exact hn (zero_on_canonical_gap q hq hdiv A hA M μ hμ x hx hgap)
  · have hg (j : Fin 14) : M - (coordinates A j).re = μ * normalizedScores x j :=
      hgap (basisIndex j)
    obtain ⟨B,hB,hscore⟩ := GaleIndexedGap.exists_normalized A hA M μ hμ.ne' _ hg
    exact h ⟨B,M/μ,hB,hscore⟩

/-- Nonvanishing on each strict unitary budget with at most six positive ordinary
coefficients suffices for the canonical inequality. -/
theorem canonical_budget_of_nonzero (q : (Fin 14 → ℝ) → ℝ) (hq : Continuous q)
    (hdiv : ClearedIdentity q)
    (hn : ∀ (U : Unitary4) (x : Fin 13 → ℝ), (∀ i, 0 ≤ x i) →
      (positiveSupport x).card ≤ 6 → expectation (weight U) exceptional < 0 →
      (∑ i, x i * ordinaryCost (weight U) i) < -expectation (weight U) exceptional →
      q (normalizedScores x) ≠ 0) : CanonicalBudgetSupport := by
  exact canonical_budget_of_sign_or_exclusion q hq hdiv fun U x hx hs he hlt =>
    Or.inl (hn U x hx hs he hlt)

end OMA.MDO4.GaleCanonicalBudget
