import MDO4.CompactSharedFactors

namespace OMA.MDO4.CompactShared02
open CompactSharedCharts CompactSharedFactors

set_option maxRecDepth 96000
set_option maxHeartbeats 0

private def a : Data 10 where
  row := ![f0,f1,f2,f3,f4,f7,f8,f12,f5,f13]
  numerator := digits 1 0x580601801001001
  denominator := digits 1 0x8089a0680a02802
  coordinateBox := digits 5 0x14210118a5098a5008210084100842
  coordinateWidth := ![5,6,5,17,17,45]
  clearing := digits 4 0x20200460801020046080002003608020100460801010046080001003607020000360801000036070
  box := digits 5 0x3ca3233dcf2ad6b34a322bdcf2294a2c631235ad
  width := ![43,53,36,48,56,38,48,56]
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

theorem signs : SharedSingletonChart.Signs .abc .smallOne .high := by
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

end OMA.MDO4.CompactShared02
