import MDO4.CompactSharedFactors

namespace OMA.MDO4.CompactShared26
open CompactSharedCharts CompactSharedFactors

set_option maxRecDepth 96000
set_option maxHeartbeats 0

private def a : Data 9 where
  row := ![f28,f29,f27,f4,f7,f31,f12,f46,f65]
  numerator := digits 1 0x16030180200801
  denominator := digits 1 0x20c4e070180006
  coordinateBox := digits 4 0x2ddc25441544021100010221
  coordinateWidth := ![6,3,5,15,15,41]
  clearing := digits 3 0x410136042026c00403d820409b020813600101ec10003d810007b0
  box := digits 5 0x3c1f03358d2a52a341ef2b58d2252a2bdee2318c
  width := ![40,47,34,43,50,34,43,51]
  shape := fun _ => 0

private def test (k : Fin 8) := signTest a .high k

private theorem h0 : test 0 = true := by
  apply plain_checked a .high 0 <;> decide +kernel

private theorem h1 : test 1 = true := by
  apply plain_checked a .high 1 <;> decide +kernel

private theorem h2 : test 2 = true := by
  apply plain_checked a .high 2 <;> decide +kernel

private theorem h3 : test 3 = true := by
  apply plain_checked a .high 3 <;> decide +kernel

private theorem h4 : test 4 = true := by
  apply plain_checked a .high 4 <;> decide +kernel

private theorem h5 : test 5 = true := by
  apply plain_checked a .high 5 <;> decide +kernel

private theorem h6 : test 6 = true := by
  apply plain_checked a .high 6 <;> decide +kernel

private theorem h7 : test 7 = true := by
  apply plain_checked a .high 7 <;> decide +kernel

theorem signs : SharedSingletonChart.Signs .bac .large .high := by
  apply CompactSharedCharts.signs a
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  · intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7

end OMA.MDO4.CompactShared26
