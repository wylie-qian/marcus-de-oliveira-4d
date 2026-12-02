import MDO4.CompactSharedFactors

namespace OMA.MDO4.CompactShared04
open CompactSharedCharts CompactSharedFactors

set_option maxRecDepth 96000
set_option maxHeartbeats 0

private def a : Data 13 where
  row := ![f14,f1,f15,f16,f17,f18,f7,f19,f21,f22,f23,f24,f25]
  numerator := digits 1 0x3800000e00080010001
  denominator := digits 1 0x38040001030048024006
  coordinateBox := digits 4 0x1ccc00002ccc022102220222
  coordinateWidth := ![8,10,9,52,2,52]
  clearing := digits 4 0x22220000402601112000040260000200004026022230000403701113000040370000300004036022230000404801113000040470
  box := digits 5 0x24a521bdef1318c2dad624e731bdef2def724e73
  width := ![86,101,68,85,98,53,68,81]
  shape := ![0x7f24e4c9cc9cd2726393c94c9f26539c9331f31c999331e4f1c98c64,0x1e9a4f98e49d32799274998f13c99327e4c9d398c9c4f8a789c94e29f194ec724c724,0x7e98e3264f264d927939198,0x1f3c5274c9c4f329ce638993a6931f129e64e52698,0x1fd29c98f27253274a713f27264a653a698cc7c4ca79c4e4d27264,0x1e632794a7314,0x1f4a64e27a718cc9e4cc69c64,0x7d29a93929f98d349a724e94d29ca729c4]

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

theorem signs : SharedSingletonChart.Signs .abc .smallTwo .middle := by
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

end OMA.MDO4.CompactShared04
