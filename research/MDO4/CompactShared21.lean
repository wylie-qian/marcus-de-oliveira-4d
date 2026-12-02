import MDO4.CompactSharedFactors

namespace OMA.MDO4.CompactShared21
open CompactSharedCharts CompactSharedFactors

set_option maxRecDepth 96000
set_option maxHeartbeats 0

private def a : Data 8 where
  row := ![f16,f1,f17,f14,f15,f18,f41,f56]
  numerator := digits 1 0x40200801
  denominator := digits 1 0x80061206
  coordinateBox := digits 3 0x3b6091092092
  coordinateWidth := ![10,8,9,28,2,2]
  clearing := digits 3 0x4020a04020e84021304020e8602130602130402130602130
  box := digits 4 0x288829992aaa29993ccc3ccc2aaa3ccc
  width := ![57,47,57,58,43,47,43,38]
  shape := fun _ => 0

private def test (k : Fin 8) := signTest a .low k

private theorem h0 : test 0 = true := by
  apply plain_checked a .low 0 <;> decide +kernel

private theorem h1 : test 1 = true := by
  apply plain_checked a .low 1 <;> decide +kernel

private theorem h2 : test 2 = true := by
  apply plain_checked a .low 2 <;> decide +kernel

private theorem h3 : test 3 = true := by
  apply plain_checked a .low 3 <;> decide +kernel

private theorem h4 : test 4 = true := by
  apply plain_checked a .low 4 <;> decide +kernel

private theorem h5 : test 5 = true := by
  apply plain_checked a .low 5 <;> decide +kernel

private theorem h6 : test 6 = true := by
  apply plain_checked a .low 6 <;> decide +kernel

private theorem h7 : test 7 = true := by
  apply plain_checked a .low 7 <;> decide +kernel

theorem signs : SharedSingletonChart.Signs .bac .smallTwo .low := by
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

end OMA.MDO4.CompactShared21
