import MDO4.CompactSharedFactors

namespace OMA.MDO4.CompactShared19
open CompactSharedCharts CompactSharedFactors

set_option maxRecDepth 96000
set_option maxHeartbeats 0

private def a : Data 12 where
  row := ![f2,f1,f3,f0,f4,f7,f36,f8,f52,f43,f53,f54]
  numerator := digits 1 0xe00000e0010008001
  denominator := digits 1 0xe02000106006002006
  coordinateBox := digits 4 0x1ccb00002ccb021102220221
  coordinateWidth := ![6,5,5,35,2,35]
  clearing := digits 4 0x222200000460111200000460000200000460222300000570111300000570000300000560222300000680111300000670
  box := digits 5 0x24a521bdef1318b2dad524e731bdee2def524e72
  width := ![61,71,47,60,69,35,47,57]
  shape := ![0x7e64e4e63527275263e49c931f26539c94c9e4f3266331e29a798c64,0x1f4d2727a4ca693e4a69398c7f332531e4c9d398c9c4c9f31a714e29e329ec724c724,0x7f3192c64cb1f1d8a64c9c4,0x1f4e49e4d3927264e4f129e3a69273929f99264c64,0x1fc9c9399394d327327134d39929f24f26949f24ca7e7127132724,0x1e634c74c9c98,0x1f931c4f19331cd269f313264,0x7e49d4993d298e5274e4a729e9d3252724]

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

theorem signs : SharedSingletonChart.Signs .bac .smallOne .middle := by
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

end OMA.MDO4.CompactShared19
