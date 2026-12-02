import MDO4.SixPrincipalSingletonHarmonic
import MDO4.SixPrincipalSingletonCcf
import MDO4.SixPrincipalSingletonCcfCheckLow
import MDO4.SixPrincipalSingletonCcfHigh0
import MDO4.SixPrincipalSingletonCcfHigh1
import MDO4.SixPrincipalSingletonCcfHigh2
import MDO4.SixPrincipalSingletonCcfHigh3
import MDO4.SixPrincipalSingletonCcfLarge0
import MDO4.SixPrincipalSingletonCcfLarge1
import MDO4.SixPrincipalSingletonCcfLarge2
import MDO4.SixPrincipalSingletonCcfLarge3
import MDO4.SixKroneckerValue

/-! The complete strict unitary budget for residual six-axis section 2. -/

namespace OMA.MDO4.SixPrincipalSingleton

open SpectralOrbit (Unitary4)
open SixPrincipalSingletonCosts (Within)
open SixSectionData (axes terms)
open SixPrincipalSingletonCcfSlices (increment face_le_fast face_le_of_increments)

private theorem high_increments (p : Fin 4) (k : Bool) (z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i) :
    0 ≤ (increment p 1 k).value z := by
  fin_cases p
  · exact SixPrincipalSingletonCcfHigh0.nonneg_increment k z hz
  · exact SixPrincipalSingletonCcfHigh1.nonneg_increment k z hz
  · exact SixPrincipalSingletonCcfHigh2.nonneg_increment k z hz
  · exact SixPrincipalSingletonCcfHigh3.nonneg_increment k z hz

private theorem large_increments (p : Fin 4) (k : Bool) (z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i) :
    0 ≤ (increment p 2 k).value z := by
  fin_cases p
  · exact SixPrincipalSingletonCcfLarge0.nonneg_increment k z hz
  · exact SixPrincipalSingletonCcfLarge1.nonneg_increment k z hz
  · exact SixPrincipalSingletonCcfLarge2.nonneg_increment k z hz
  · exact SixPrincipalSingletonCcfLarge3.nonneg_increment k z hz

private theorem faceBound : SixPrincipalSingletonCcf.FaceBound := by
  intro p q z hz
  fin_cases q
  · exact face_le_fast p 0 z hz (SixPrincipalSingletonCcfCheckLow.checked p)
  · exact face_le_of_increments p 1 z hz fun k => high_increments p k z hz
  · exact face_le_of_increments p 2 z hz fun k => large_increments p k z hz

/-- The matching factor has strict sign throughout the genuine interior budget. -/
theorem evaluate_pos (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (h : Within U x) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (terms 2)) := by
  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial]
  by_cases ha : 1 ≤ x 0
  · exact SixPrincipalSingletonHarmonic.evaluate_pos U x hx h ha
  · exact SixPrincipalSingletonCcf.evaluate_pos faceBound U x hx h (lt_of_not_ge ha)

/-- The canonical seven-contact budget for the three-principal, two-singleton support. -/
theorem budgetOn : BudgetSymmetry.BudgetOn (SectionSupportTable.activeSet (axes 2)) :=
  SectionBudget.budgetOn_of_interior_square (axes 2) _ (SixKroneckerValue.square 2) evaluate_pos

end OMA.MDO4.SixPrincipalSingleton
