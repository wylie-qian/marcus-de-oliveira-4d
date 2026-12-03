import MDO4.GaleCanonicalBudget

/-! Canonical support tests using the two scalar equations at the actual spectral height. -/
namespace OMA.MDO4.GaleLocalHeight

open scoped BigOperators
open BlockGapCoordinates (exceptional ordinaryCost expectation)
open BlockGapRelabel (Mat)
open GaleCanonicalBudget (normalizedScores)
open GaleIndexedQuartic (indexedQuartic)
open SevenContactTarget (CanonicalBudgetSupport positiveSupport)
open SpectralCubic (coordinates cubic ones quadratic)
open SpectralOrbit (Unitary4)

/-- A matching score excludes every common root of the height equation and the quartic. -/
def HeightObstruction (g : Fin 14 → ℝ) : Prop :=
  ∀ t : ℝ, cubic g/6 = (quadratic g/2)*t → indexedQuartic (t • ones - g) ≠ 0

/-- A nonzero local height numerator certifies the obstruction, including when
the quadratic invariant vanishes. The four coefficients may depend on this score. -/
theorem of_pencil (g : Fin 14 → ℝ) (a b d e : ℝ)
    (pencil : ∀ t : ℝ, indexedQuartic (t • ones - g) =
      a+t*b+t^2*((quadratic g/2)*d)+t^3*((quadratic g/2)^2*e))
    (hn : (quadratic g/2)*a+(cubic g/6)*b+(cubic g/6)^2*d+(cubic g/6)^3*e ≠ 0) :
    HeightObstruction g := by
  intro t ht hz
  rw [pencil] at hz
  exact hn (GaleQuarticHeight.eliminate _ _ _ _ _ _ _ ht hz)

/-- A section-specific polynomial identity can also certify that the two
height equations have no common solution. The multiplier may be chosen locally. -/
theorem of_section_identity (g : Fin 14 → ℝ) (z : ℝ) (multiplier : ℝ → ℝ) (hz : z ≠ 0)
    (hi : ∀ t : ℝ, 3*quadratic g*indexedQuartic (t • ones - g) + z =
      (3*quadratic g*t-cubic g)*multiplier t) : HeightObstruction g := by
  intro t ht hzero
  have he : 3*quadratic g*t-cubic g = 0 := by linarith only [ht]
  have h := hi t
  rw [he, zero_mul, hzero, mul_zero, zero_add] at h
  exact hz h

theorem excludes_rank_two (g : Fin 14 → ℝ) (hh : HeightObstruction g) :
    ¬ ∃ (B : Mat) (t : ℝ), B.rank ≤ 2 ∧ (fun i => (coordinates B i).re) = t • ones - g := by
  rintro ⟨B,t,hB,hs⟩
  have zero := GaleIndexedGap.zero_on_scores B hB
  rw [hs] at zero
  exact hh t (GaleQuarticHeight.height_of_rank_two B hB g t hs) zero

/-- Only strict unitary budgets on canonical supports need a height obstruction
or a direct exclusion of a normalized rank-two realization. -/
def LocalCases : Prop :=
  ∀ (U : Unitary4) (x : Fin 13 → ℝ), (∀ i, 0 ≤ x i) →
    (positiveSupport x).card ≤ 6 → expectation (weight U) exceptional < 0 →
    (∑ i, x i * ordinaryCost (weight U) i) < -expectation (weight U) exceptional →
    HeightObstruction (normalizedScores x) ∨
      ¬ ∃ (B : Mat) (t : ℝ), B.rank ≤ 2 ∧ (fun i => (coordinates B i).re) = t • ones - normalizedScores x

theorem canonical_budget (cases : LocalCases) : CanonicalBudgetSupport := by
  intro U A M μ x hA hμ hx hgap hs he
  apply le_of_not_gt
  intro hlt
  have hg (j : Fin 14) : M - (coordinates A j).re = μ*normalizedScores x j :=
    hgap (SpectralMatching.basisIndex j)
  obtain ⟨B,hB,hscore⟩ := GaleIndexedGap.exists_normalized A hA M μ hμ.ne' _ hg
  have excludes := (cases U x hx hs he hlt).elim (excludes_rank_two _) id
  exact excludes ⟨B,M/μ,hB,hscore⟩

/-- The remaining original branch under the finite local height exclusions. -/
theorem originalH2 (cases : LocalCases) :
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 :=
  SevenContactTarget.remaining_H2_of_canonical_budget_support
    CurveContactGrowth.grow_below_seven (canonical_budget cases)

/-- The four-dimensional parent under the same finite local height exclusions. -/
theorem four (cases : LocalCases) : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1 :=
  four_of_remaining_H2 (originalH2 cases)

end OMA.MDO4.GaleLocalHeight
