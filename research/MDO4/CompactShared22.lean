import MDO4.CompactSharedFactors

namespace OMA.MDO4.CompactShared22
open CompactSharedCharts CompactSharedFactors

set_option maxRecDepth 96000
set_option maxHeartbeats 0

private def a : Data 13 where
  row := ![f16,f1,f17,f14,f15,f18,f7,f41,f21,f57,f58,f59,f60]
  numerator := digits 1 0x3800000e00080010001
  denominator := digits 1 0x38040001030018024006
  coordinateBox := digits 4 0x1ccc00002ccc022102220222
  coordinateWidth := ![10,8,9,55,2,54]
  clearing := digits 4 0x22220000204601112000020460000200002046022230000205701113000020570000300002056022230000206801113000020670
  box := digits 5 0x24a521bdef1318c2dad624e731bdef2def724e73
  width := ![93,109,72,90,105,54,71,87]
  shape := ![0x7f3266393527275263e49c931f31939c94c9f2664e627c629a798c64,0x1f4d2731e49a693e4a69398c7f332533327c5398c9c4f13929fc53266392789e4c724,0x7f3192c64cb1e3b14c9c9c4,0x1f4e49e4a724f8c9d27c4a63a69273929cd3392698,0x1fc9c9399394d32732713e4cc74a653a698c9f24ca763d27127264,0x1e934c74d2718,0x1fc9327138f18c79327927264,0x7f24e64e4a749b2534e49e927c9a692724]

private def test (k : Fin 8) := signTest a .middle k

private theorem h0 : test 0 = true := by
  apply horner_checked a .middle 0 <;> decide +kernel

private theorem h1 : test 1 = true := by
  apply horner_checked a .middle 1 <;> decide +kernel

private theorem h2 : test 2 = true := by
  apply horner_checked a .middle 2 <;> decide +kernel

private theorem h3 : test 3 = true := by
  apply horner_checked a .middle 3 <;> decide +kernel

private theorem h4 : test 4 = true := by
  apply horner_checked a .middle 4 <;> decide +kernel

private theorem h5 : test 5 = true := by
  apply horner_checked a .middle 5 <;> decide +kernel

private theorem h6 : test 6 = true := by
  apply horner_checked a .middle 6 <;> decide +kernel

private theorem h7 : test 7 = true := by
  apply horner_checked a .middle 7 <;> decide +kernel

theorem signs : SharedSingletonChart.Signs .bac .smallTwo .middle := by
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

end OMA.MDO4.CompactShared22
