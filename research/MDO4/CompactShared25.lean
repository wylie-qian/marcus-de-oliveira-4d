import MDO4.CompactSharedFactors

namespace OMA.MDO4.CompactShared25
open CompactSharedCharts CompactSharedFactors

set_option maxRecDepth 96000
set_option maxHeartbeats 0

private def a : Data 10 where
  row := ![f28,f29,f27,f4,f7,f31,f46,f63,f43,f64]
  numerator := digits 1 0x1c0001c00801001
  denominator := digits 1 0xc18002180600006
  coordinateBox := digits 4 0x1aa900002aa9021100010221
  coordinateWidth := ![6,3,5,31,2,30]
  clearing := digits 3 0x490004809400120010004812600168258005a00600168498006c096001b0
  box := digits 5 0x242101b5ad1294a2d293246311b9ce2d6b424a52
  width := ![55,62,43,52,59,30,40,48]
  shape := ![0x7e4998f3a52724e4c7a69c93cd3193349e53d3c4c7989e3262726c64,0x1e9a4e4fd2718c9c9b19331f2749c4f34c634e631f24e53c94e49e539329b272731c4,0x7e634cc64cb1f3314c9c9c4,0x1f9c98e4d3927318e4f129f272639c94c7c9b18998,0x1fc9c63993d2529f18e134d39929e53ec72527c9324e49f19331c4,0x1e94ce278a718,0x1f3194e939331f1932749e498,0x7c93e49c64f137127a724f127c9b1929c4]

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

theorem signs : SharedSingletonChart.Signs .bac .large .middle := by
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

end OMA.MDO4.CompactShared25
