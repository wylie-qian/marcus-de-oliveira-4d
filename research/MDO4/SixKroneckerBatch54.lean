import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 54 through 58. -/

namespace OMA.MDO4.SixKroneckerBatch54

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check54_0 : Checked 54 0 := by
  change CheckedAt ![0, 3, 4, 5, 8, 9] (SixSectionData.terms 54) 0
  decide +kernel

private theorem check54_1 : Checked 54 1 := by
  change CheckedAt ![0, 3, 4, 5, 8, 9] (SixSectionData.terms 54) 1
  decide +kernel

private theorem check54_2 : Checked 54 2 := by
  change CheckedAt ![0, 3, 4, 5, 8, 9] (SixSectionData.terms 54) 2
  decide +kernel

private theorem check55_0 : Checked 55 0 := by
  change CheckedAt ![0, 3, 4, 5, 8, 10] (SixSectionData.terms 55) 0
  decide +kernel

private theorem check55_1 : Checked 55 1 := by
  change CheckedAt ![0, 3, 4, 5, 8, 10] (SixSectionData.terms 55) 1
  decide +kernel

private theorem check55_2 : Checked 55 2 := by
  change CheckedAt ![0, 3, 4, 5, 8, 10] (SixSectionData.terms 55) 2
  decide +kernel

private theorem check56_0 : Checked 56 0 := by
  change CheckedAt ![0, 3, 4, 5, 8, 11] (SixSectionData.terms 56) 0
  decide +kernel

private theorem check56_1 : Checked 56 1 := by
  change CheckedAt ![0, 3, 4, 5, 8, 11] (SixSectionData.terms 56) 1
  decide +kernel

private theorem check56_2 : Checked 56 2 := by
  change CheckedAt ![0, 3, 4, 5, 8, 11] (SixSectionData.terms 56) 2
  decide +kernel

private theorem check57_0 : Checked 57 0 := by
  change CheckedAt ![0, 3, 4, 5, 9, 10] (SixSectionData.terms 57) 0
  decide +kernel

private theorem check57_1 : Checked 57 1 := by
  change CheckedAt ![0, 3, 4, 5, 9, 10] (SixSectionData.terms 57) 1
  decide +kernel

private theorem check57_2 : Checked 57 2 := by
  change CheckedAt ![0, 3, 4, 5, 9, 10] (SixSectionData.terms 57) 2
  decide +kernel

private theorem check58_0 : Checked 58 0 := by
  change CheckedAt ![0, 3, 4, 7, 8, 9] (SixSectionData.terms 58) 0
  decide +kernel

private theorem check58_1 : Checked 58 1 := by
  change CheckedAt ![0, 3, 4, 7, 8, 9] (SixSectionData.terms 58) 1
  decide +kernel

private theorem check58_2 : Checked 58 2 := by
  change CheckedAt ![0, 3, 4, 7, 8, 9] (SixSectionData.terms 58) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 5) (i : Fin 3) : Checked ⟨j.val + 54, by omega⟩ i := by
  fin_cases j <;> fin_cases i
  · exact check54_0
  · exact check54_1
  · exact check54_2
  · exact check55_0
  · exact check55_1
  · exact check55_2
  · exact check56_0
  · exact check56_1
  · exact check56_2
  · exact check57_0
  · exact check57_1
  · exact check57_2
  · exact check58_0
  · exact check58_1
  · exact check58_2

end OMA.MDO4.SixKroneckerBatch54
