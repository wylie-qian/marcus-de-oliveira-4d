import MDO4.MixedCapHigh
import MDO4.MixedCapLow

/-! The complete positive sign of the mixed section on axes (0,1,3,4,9,11). -/
namespace OMA.MDO4.SixMixedCap

theorem evaluate_pos : SectionFactorBudget.PositiveOnBudget (SixSectionData.axes 22)
    (SixSectionData.terms 22) := by
  intro U x hx hc
  by_cases low : x 1*x 2 ≤ 1-x 0*x 1
  · exact MixedCapLow.evaluate_pos_of_cap U x hx hc low
  rcases (hx 5).eq_or_lt with h | h
  · exact MixedCapLow.evaluate_pos_of_zero U x hx hc h.symm
  · exact MixedCapHigh.evaluate_pos_of_high U x hx hc h (lt_of_not_ge low)

end OMA.MDO4.SixMixedCap
