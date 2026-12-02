import MDO4.SixPrincipalDFFCapLarge
import MDO4.SixPrincipalDFFCapSmall

/-! The two pivot regions cover the genuine budget of six-axis section 4. -/
namespace OMA.MDO4.SixPrincipalDFFCap

/-- Strict positivity of the signed polynomial in all genuine unitary budgets for section 4. -/
theorem evaluate_pos : SectionFactorBudget.PositiveOnBudget (SixSectionData.axes 4) (SixSectionData.terms 4) := by
  intro U x hx hc
  rcases lt_or_ge (x 2) 1 with h | h
  · exact SixPrincipalDFFCapSmall.evaluate_pos U x hx hc h
  · exact SixPrincipalDFFCapLarge.evaluate_pos U x hx hc h

end OMA.MDO4.SixPrincipalDFFCap
