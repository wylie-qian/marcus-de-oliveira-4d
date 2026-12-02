import MDO4.CompactSharedFactors

namespace OMA.MDO4.CompactShared17
open CompactSharedCharts CompactSharedFactors

set_option maxRecDepth 96000
set_option maxHeartbeats 0

private def a : Data 8 where
  row := ![f27,f4,f29,f28,f7,f46,f12,f50]
  numerator := digits 1 0x303030080201
  denominator := digits 1 0x854d0d050500
  coordinateBox := digits 4 0x2a9a25541554022102110001
  coordinateWidth := ![3,5,6,16,16,34]
  clearing := digits 3 0x4809c72809c70807864409c72409c7040786400786200786
  box := digits 4 0x7fdf6dcd599a6fdf5dcd499a5dbe4bac
  width := ![37,42,32,43,48,32,43,48]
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

theorem signs : SharedSingletonChart.Signs .acb .large .high := by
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

end OMA.MDO4.CompactShared17
