import MDO4.CompactSharedFactors

namespace OMA.MDO4.CompactShared15
open CompactSharedCharts CompactSharedFactors

set_option maxRecDepth 96000
set_option maxHeartbeats 0

private def a : Data 5 where
  row := ![f27,f4,f29,f28,f30]
  numerator := digits 1 0x2041
  denominator := digits 1 0x814a0
  coordinateBox := digits 2 0x7f292501
  coordinateWidth := ![3,5,6,11,2,2]
  clearing := digits 3 0x4186840d081a1046208c4110823104
  box := digits 4 0x25572667266626683779377826683779
  width := ![26,22,26,27,23,20,22,19]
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

theorem signs : SharedSingletonChart.Signs .acb .large .low := by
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

end OMA.MDO4.CompactShared15
