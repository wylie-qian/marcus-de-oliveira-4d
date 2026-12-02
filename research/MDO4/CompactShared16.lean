import MDO4.CompactSharedFactors

namespace OMA.MDO4.CompactShared16
open CompactSharedCharts CompactSharedFactors

set_option maxRecDepth 96000
set_option maxHeartbeats 0

private def a : Data 9 where
  row := ![f27,f4,f29,f28,f7,f46,f47,f48,f49]
  numerator := digits 1 0x6000180200401
  denominator := digits 1 0x30a00228140a00
  coordinateBox := digits 4 0x187800002878022102110001
  coordinateWidth := ![3,5,6,26,2,26]
  clearing := digits 3 0x490028a4a0051404008224c0186258030c03005152600c312c0186
  box := digits 5 0x2352e1ad0c120c92c1712394f1ad0c2c1712394f
  width := ![43,47,34,44,48,25,34,38]
  shape := ![0x7e49c93e4d2724e4a7d3a7189f4c64ce4998e4f4c6627c4c9a798998,0x1e9e4d31c93a64f32639331f93a64d27a631d398c714f13e4a714c9e6329cc7c4c9c4,0x7c63931e9d299361e6349c4,0x1f9e293c93924f9264f894c74e62798c9f99264998,0x1fa53931e3a4c98f31c4f3a78d231c4e4e949f24ca7e71271331c4,0x1e63c9949d318,0x1f1a64f4c7198c7c99349e498,0x7cc6693e4d271d2934e49e29e9d31929c4]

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

theorem signs : SharedSingletonChart.Signs .acb .large .middle := by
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

end OMA.MDO4.CompactShared16
