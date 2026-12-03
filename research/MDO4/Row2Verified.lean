import MDO4.Row2Budget
import MDO4.Row2EndpointChecks
import MDO4.Row2VertexChecks

/-! The verified section 2 budget from the quadratic endpoint checks. -/
namespace OMA.MDO4.Row2Verified

open SixPrincipalSingletonCosts (Within)
open SpectralOrbit (Unitary4)

theorem evaluate_pos (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (hc : Within U x) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (SixSectionData.terms 2)) :=
  Row2Budget.evaluate_pos_of_checks Row2EndpointChecks.all_checked Row2VertexChecks.all_checked U x hx hc

end OMA.MDO4.Row2Verified
