import MDO4.Paired96Signs
import MDO4.Paired96Budget

/-! The entire three-singleton section under its genuine CCF budget. -/
namespace OMA.MDO4.Paired96Certified

open BlockGapCoordinates (exceptional ordinary ordinaryCost expectation)
open BlockGapRelabel (Mat)
open BudgetSymmetry (BudgetOn)
open GaleNumeratorBudget (SectionIdentity)
open SixRow96Radial (axes terms)
open SpectralCubic (products)
open SpectralOrbit (Unitary4)
open scoped BigOperators

/-- The genuine matching exclusion, using any proof of its signed root equation. -/
theorem no_matching_of_root (hroot : Paired96Budget.MatchingRoot) (U : Unitary4) (A : Mat) (m : ℝ)
    (x : Fin 6 → ℝ) (hA : A.rank ≤ 2) (hx : ∀ i, 0 ≤ x i)
    (hU : (∑ i, x i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional)
    (h : ∀ p, (products A p).re = m-(exceptional p+∑ i, x i*ordinary (axes i) p)) : False :=
  Paired96Budget.excluded_of_charts_from_root Paired96Signs.monotone hroot U A m x hA hx hU h

/-- Any support contained in the six axes of section 96 passes its genuine unitary budget. -/
theorem budgetOn (hid : SectionIdentity axes (fun y => SectionPolynomial.value y terms))
    {S : Finset (Fin 13)} (hS : S ⊆ Finset.univ.map axes) : BudgetOn S :=
  Paired96Budget.budgetOn_of_charts Paired96Signs.monotone hid hS

end OMA.MDO4.Paired96Certified
