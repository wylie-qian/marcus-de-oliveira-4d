import MDO4.GaleNumeratorSectionSixPeelingData

/-! Kernel comparisons for group 0 of the six-axis sections. -/

namespace OMA.MDO4.GaleNumeratorSection.Six.Peeling

set_option maxRecDepth 36000
set_option maxHeartbeats 0

theorem group0 : RowsChecked 0 := by
  intro i r
  fin_cases i <;> fin_cases r <;> decide +kernel

end OMA.MDO4.GaleNumeratorSection.Six.Peeling
