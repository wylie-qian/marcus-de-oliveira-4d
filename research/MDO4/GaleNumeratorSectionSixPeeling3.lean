import MDO4.GaleNumeratorSectionSixPeelingData

/-! Kernel comparisons for group 3 of the six-axis sections. -/

namespace OMA.MDO4.GaleNumeratorSection.Six.Peeling

set_option maxRecDepth 36000
set_option maxHeartbeats 0

theorem group3 : RowsChecked 3 := by
  intro i r
  fin_cases i <;> fin_cases r <;> decide +kernel

end OMA.MDO4.GaleNumeratorSection.Six.Peeling
