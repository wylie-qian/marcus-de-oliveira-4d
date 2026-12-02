import MDO4.CompactSharedFactors

namespace OMA.MDO4.CompactShared05
open CompactSharedCharts CompactSharedFactors

set_option maxRecDepth 96000
set_option maxHeartbeats 0

private def a : Data 11 where
  row := ![f14,f1,f15,f16,f17,f18,f7,f21,f12,f19,f26]
  numerator := digits 1 0x1600c018008004001
  denominator := digits 1 0x20313206404809006
  coordinateBox := digits 5 0x14210118c5098c5008410084200842
  coordinateWidth := ![8,10,9,27,27,70]
  clearing := digits 4 0x2020046048010200460380002003602802010046048010100460380001003602702000036048010000360370
  box := digits 5 0x3ca5133dee2ad6b34a512bdee2294a2c631235ad
  width := ![66,81,53,73,86,54,73,86]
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

theorem signs : SharedSingletonChart.Signs .abc .smallTwo .high := by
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

end OMA.MDO4.CompactShared05
