import MDO4.PairedPrincipalBudget
import MDO4.PairedSingletonBudget
import MDO4.PairedPrincipalCycle
import MDO4.SixKroneckerValue

/-! Share the normalized matching lift and the existing square certificate between paired sections. -/
namespace OMA.MDO4.PairedSectionBudget

open BlockGapCoordinates (ordinary ordinaryCost expectation exceptional)
open BlockGapRelabel (Mat)
open BudgetSymmetry (BudgetOn)
open SixSectionData (axes terms)
open SpectralCubic (products)
open SpectralOrbit (Unitary4)
open scoped BigOperators

theorem of_exclusion (j : Fin 103) {S : Finset (Fin 13)} (hs : S ⊆ Finset.univ.map (axes j))
    (hn : ∀ (U : Unitary4) (A : Mat) (m : ℝ) (x : Fin 6 → ℝ), A.rank ≤ 2 →
      (∀ i, 0 ≤ x i) → (∀ i, axes j i ∈ S → 0 < x i) →
      (∑ i, x i*ordinaryCost (weight U) (axes j i)) < -expectation (weight U) exceptional →
      (∀ p, (products A p).re = m-(exceptional p+∑ i, x i*ordinary (axes j i) p)) →
      SectionPolynomial.value x (terms j) = 0 → False) : BudgetOn S := by
  apply SectionBudget.budgetOn_of_square_exclusion (axes j) hs _ (SixKroneckerValue.square j)
  intro U A m x hA hx hp hc h hz
  exact hn U A m x hA hx hp hc h (by
    simpa only [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] using hz)

theorem principal {S : Finset (Fin 13)} (hs : S ⊆ Finset.univ.map (axes 10)) : BudgetOn S := by
  apply of_exclusion 10 hs
  intro U A m x hA hx _ hc h hz
  exact PairedPrincipalBudget.excluded_of_unitary_root U A m x hA hx hc h hz

theorem singleton : BudgetOn (Finset.univ.map (axes 63)) := by
  apply of_exclusion 63 (Finset.Subset.refl _)
  intro U A m x hA _ hx hc h hz
  exact PairedSingletonBudget.excluded_of_unitary_root U A m x hA
    (fun i => hx i (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)) hc h hz

theorem cycle : BudgetOn (Finset.univ.map (axes 87)) := by
  apply of_exclusion 87 (Finset.Subset.refl _)
  intro _ A m x hA _ hx _ h hz
  exact PairedPrincipalCycle.no_matching_of_zero A hA m x
    (fun i => hx i (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)) h hz

end OMA.MDO4.PairedSectionBudget
