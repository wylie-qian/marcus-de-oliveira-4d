import MDO4.CompactSharedFactors

namespace OMA.MDO4.CompactShared09
open CompactSharedCharts CompactSharedFactors

set_option maxRecDepth 96000
set_option maxHeartbeats 0

private def a : Data 7 where
  row := ![f0,f1,f4,f3,f2,f5,f6]
  numerator := digits 1 0x4040201
  denominator := digits 1 0x8028502
  coordinateBox := digits 3 0x3b6091089092
  coordinateWidth := ![5,5,6,16,2,2]
  clearing := digits 3 0x403102020a10106080828604183020c101060c0830
  box := digits 4 0x288829992aaa29993ccc3ccc2aaa3ccc
  width := ![33,28,33,34,27,27,26,23]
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

theorem signs : SharedSingletonChart.Signs .acb .smallOne .low := by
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

end OMA.MDO4.CompactShared09
