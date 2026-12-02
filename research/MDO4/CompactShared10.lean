import MDO4.CompactSharedFactors

namespace OMA.MDO4.CompactShared10
open CompactSharedCharts CompactSharedFactors

set_option maxRecDepth 96000
set_option maxHeartbeats 0

private def a : Data 11 where
  row := ![f0,f1,f4,f3,f2,f7,f5,f36,f37,f38,f39]
  numerator := digits 1 0x700001c004002001
  denominator := digits 1 0x30100020402805002
  coordinateBox := digits 4 0x1cac00002cbc022102110222
  coordinateWidth := ![5,5,6,33,2,33]
  clearing := digits 4 0x2220000406011200004060002000040602230000407011300004070003000040602230000408011300004070
  box := digits 5 0x249921bd6f1314c2d9f624dd31bd8f2de1724dd3
  width := ![54,63,44,54,61,34,43,51]
  shape := ![0x7f18e4c9cd1cd27263a3c64b1f9329b92998e63c99a331c9f1c98998,0x1e9a4f98e49d327cd139198f13c992c7e4c9e398c718f18f29b18e31e4c9d8e527264,0x7e98e3264f264d327934998,0x1f3c5274c9c4f329d8c78a63a6631e4c9e68e52698,0x1fd31d18f27263474a713d34ccc725371392c7c4ca79c4e64a7264,0x1e632794a7314,0x1f4c64e27c998cd1e4cc69c68,0x7d31a93931f98d3499a64e94d31ca729c4]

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

theorem signs : SharedSingletonChart.Signs .acb .smallOne .middle := by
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

end OMA.MDO4.CompactShared10
