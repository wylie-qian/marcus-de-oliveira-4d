import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 22 through 26. -/

namespace OMA.MDO4.SixKroneckerBatch22

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check22_0 : Checked 22 0 := by
  change CheckedAt ![0, 1, 3, 4, 9, 11] (SixSectionData.terms 22) 0
  decide +kernel

private theorem check22_1 : Checked 22 1 := by
  change CheckedAt ![0, 1, 3, 4, 9, 11] (SixSectionData.terms 22) 1
  decide +kernel

private theorem check22_2 : Checked 22 2 := by
  change CheckedAt ![0, 1, 3, 4, 9, 11] (SixSectionData.terms 22) 2
  decide +kernel

private theorem check23_0 : Checked 23 0 := by
  change CheckedAt ![0, 1, 3, 4, 10, 11] (SixSectionData.terms 23) 0
  decide +kernel

private theorem check23_1 : Checked 23 1 := by
  change CheckedAt ![0, 1, 3, 4, 10, 11] (SixSectionData.terms 23) 1
  decide +kernel

private theorem check23_2 : Checked 23 2 := by
  change CheckedAt ![0, 1, 3, 4, 10, 11] (SixSectionData.terms 23) 2
  decide +kernel

private theorem check24_0 : Checked 24 0 := by
  change CheckedAt ![0, 1, 3, 4, 11, 12] (SixSectionData.terms 24) 0
  decide +kernel

private theorem check24_1 : Checked 24 1 := by
  change CheckedAt ![0, 1, 3, 4, 11, 12] (SixSectionData.terms 24) 1
  decide +kernel

private theorem check24_2 : Checked 24 2 := by
  change CheckedAt ![0, 1, 3, 4, 11, 12] (SixSectionData.terms 24) 2
  decide +kernel

private theorem check25_0 : Checked 25 0 := by
  change CheckedAt ![0, 1, 3, 6, 7, 8] (SixSectionData.terms 25) 0
  decide +kernel

private theorem check25_1 : Checked 25 1 := by
  change CheckedAt ![0, 1, 3, 6, 7, 8] (SixSectionData.terms 25) 1
  decide +kernel

private theorem check25_2 : Checked 25 2 := by
  change CheckedAt ![0, 1, 3, 6, 7, 8] (SixSectionData.terms 25) 2
  decide +kernel

private theorem check26_0 : Checked 26 0 := by
  change CheckedAt ![0, 1, 3, 6, 7, 9] (SixSectionData.terms 26) 0
  decide +kernel

private theorem check26_1 : Checked 26 1 := by
  change CheckedAt ![0, 1, 3, 6, 7, 9] (SixSectionData.terms 26) 1
  decide +kernel

private theorem check26_2 : Checked 26 2 := by
  change CheckedAt ![0, 1, 3, 6, 7, 9] (SixSectionData.terms 26) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 5) (i : Fin 3) : Checked ⟨j.val + 22, by omega⟩ i := by
  fin_cases j <;> fin_cases i
  · exact check22_0
  · exact check22_1
  · exact check22_2
  · exact check23_0
  · exact check23_1
  · exact check23_2
  · exact check24_0
  · exact check24_1
  · exact check24_2
  · exact check25_0
  · exact check25_1
  · exact check25_2
  · exact check26_0
  · exact check26_1
  · exact check26_2

end OMA.MDO4.SixKroneckerBatch22
