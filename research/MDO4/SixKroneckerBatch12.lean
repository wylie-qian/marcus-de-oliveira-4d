import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 12 through 16. -/

namespace OMA.MDO4.SixKroneckerBatch12

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check12_0 : Checked 12 0 := by
  change CheckedAt ![0, 1, 3, 4, 5, 7] (SixSectionData.terms 12) 0
  decide +kernel

private theorem check12_1 : Checked 12 1 := by
  change CheckedAt ![0, 1, 3, 4, 5, 7] (SixSectionData.terms 12) 1
  decide +kernel

private theorem check12_2 : Checked 12 2 := by
  change CheckedAt ![0, 1, 3, 4, 5, 7] (SixSectionData.terms 12) 2
  decide +kernel

private theorem check13_0 : Checked 13 0 := by
  change CheckedAt ![0, 1, 3, 4, 5, 8] (SixSectionData.terms 13) 0
  decide +kernel

private theorem check13_1 : Checked 13 1 := by
  change CheckedAt ![0, 1, 3, 4, 5, 8] (SixSectionData.terms 13) 1
  decide +kernel

private theorem check13_2 : Checked 13 2 := by
  change CheckedAt ![0, 1, 3, 4, 5, 8] (SixSectionData.terms 13) 2
  decide +kernel

private theorem check14_0 : Checked 14 0 := by
  change CheckedAt ![0, 1, 3, 4, 5, 9] (SixSectionData.terms 14) 0
  decide +kernel

private theorem check14_1 : Checked 14 1 := by
  change CheckedAt ![0, 1, 3, 4, 5, 9] (SixSectionData.terms 14) 1
  decide +kernel

private theorem check14_2 : Checked 14 2 := by
  change CheckedAt ![0, 1, 3, 4, 5, 9] (SixSectionData.terms 14) 2
  decide +kernel

private theorem check15_0 : Checked 15 0 := by
  change CheckedAt ![0, 1, 3, 4, 5, 10] (SixSectionData.terms 15) 0
  decide +kernel

private theorem check15_1 : Checked 15 1 := by
  change CheckedAt ![0, 1, 3, 4, 5, 10] (SixSectionData.terms 15) 1
  decide +kernel

private theorem check15_2 : Checked 15 2 := by
  change CheckedAt ![0, 1, 3, 4, 5, 10] (SixSectionData.terms 15) 2
  decide +kernel

private theorem check16_0 : Checked 16 0 := by
  change CheckedAt ![0, 1, 3, 4, 7, 8] (SixSectionData.terms 16) 0
  decide +kernel

private theorem check16_1 : Checked 16 1 := by
  change CheckedAt ![0, 1, 3, 4, 7, 8] (SixSectionData.terms 16) 1
  decide +kernel

private theorem check16_2 : Checked 16 2 := by
  change CheckedAt ![0, 1, 3, 4, 7, 8] (SixSectionData.terms 16) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 5) (i : Fin 3) : Checked ⟨j.val + 12, by omega⟩ i := by
  fin_cases j <;> fin_cases i
  · exact check12_0
  · exact check12_1
  · exact check12_2
  · exact check13_0
  · exact check13_1
  · exact check13_2
  · exact check14_0
  · exact check14_1
  · exact check14_2
  · exact check15_0
  · exact check15_1
  · exact check15_2
  · exact check16_0
  · exact check16_1
  · exact check16_2

end OMA.MDO4.SixKroneckerBatch12
