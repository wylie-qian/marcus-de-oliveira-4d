import MDO4.GaleNumeratorBudget
import MDO4.GaleNumeratorSectionSixVerified

/-! Apply the verified signed matching numerator to closed faces and open six-axis sections. -/
namespace OMA.MDO4.GaleSixBudget

open scoped BigOperators
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open BudgetSymmetry (BudgetOn)
open SixSectionData (axes terms)
open SpectralOrbit (Unitary4)

/-- A closed unitary sign certificate covers every support contained in these axes. -/
theorem budgetOn_closed (j : Fin 103) {S : Finset (Fin 13)} (hs : S ⊆ Finset.univ.map (axes j))
    (hp : SectionFactorBudget.PositiveOnBudget (axes j) (terms j)) : BudgetOn S :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes j) hs (terms j)
    (GaleNumeratorSection.Six.Peeling.verified_identity j) hp

/-- An interior unitary sign certificate covers the full support of these axes. -/
theorem budgetOn_interior (j : Fin 103) (hp : ∀ (U : Unitary4) (x : Fin 6 → ℝ),
    (∀ i, 0 < x i) →
    (∑ a, x a * ordinaryCost (weight U) (axes j a)) < -expectation (weight U) exceptional →
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (terms j))) :
    BudgetOn (Finset.univ.map (axes j)) := by
  apply GaleNumeratorBudget.budgetOn_of_nonzero (axes j) (Finset.Subset.refl _)
    (GaleNumeratorSection.Six.Peeling.verified_identity j)
  intro U x _ hx hc
  have hp' := hp U x (fun a => hx a (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)) hc
  simpa only [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] using hp'.ne'

end OMA.MDO4.GaleSixBudget
