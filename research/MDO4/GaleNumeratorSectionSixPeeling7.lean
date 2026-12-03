import MDO4.GaleNumeratorSectionSixPeelingData

/-! Kernel comparisons for group 7 of the six-axis sections. -/

namespace OMA.MDO4.GaleNumeratorSection.Six.Peeling

set_option maxRecDepth 36000
set_option maxHeartbeats 0

theorem group7 : RowsChecked 7 := by
  intro i r
  fin_cases i <;> fin_cases r <;> decide +kernel

end OMA.MDO4.GaleNumeratorSection.Six.Peeling
