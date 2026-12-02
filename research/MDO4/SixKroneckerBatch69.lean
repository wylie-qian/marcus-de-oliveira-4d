import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 69 through 73. -/

namespace OMA.MDO4.SixKroneckerBatch69

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check69_0 : Checked 69 0 := by
  change CheckedAt ![0, 3, 5, 7, 9, 10] (SixSectionData.terms 69) 0
  decide +kernel

private theorem check69_1 : Checked 69 1 := by
  change CheckedAt ![0, 3, 5, 7, 9, 10] (SixSectionData.terms 69) 1
  decide +kernel

private theorem check69_2 : Checked 69 2 := by
  change CheckedAt ![0, 3, 5, 7, 9, 10] (SixSectionData.terms 69) 2
  decide +kernel

private theorem check70_0 : Checked 70 0 := by
  change CheckedAt ![0, 3, 5, 7, 9, 11] (SixSectionData.terms 70) 0
  decide +kernel

private theorem check70_1 : Checked 70 1 := by
  change CheckedAt ![0, 3, 5, 7, 9, 11] (SixSectionData.terms 70) 1
  decide +kernel

private theorem check70_2 : Checked 70 2 := by
  change CheckedAt ![0, 3, 5, 7, 9, 11] (SixSectionData.terms 70) 2
  decide +kernel

private theorem check71_0 : Checked 71 0 := by
  change CheckedAt ![0, 3, 5, 7, 9, 12] (SixSectionData.terms 71) 0
  decide +kernel

private theorem check71_1 : Checked 71 1 := by
  change CheckedAt ![0, 3, 5, 7, 9, 12] (SixSectionData.terms 71) 1
  decide +kernel

private theorem check71_2 : Checked 71 2 := by
  change CheckedAt ![0, 3, 5, 7, 9, 12] (SixSectionData.terms 71) 2
  decide +kernel

private theorem check72_0 : Checked 72 0 := by
  change CheckedAt ![0, 3, 5, 7, 10, 11] (SixSectionData.terms 72) 0
  decide +kernel

private theorem check72_1 : Checked 72 1 := by
  change CheckedAt ![0, 3, 5, 7, 10, 11] (SixSectionData.terms 72) 1
  decide +kernel

private theorem check72_2 : Checked 72 2 := by
  change CheckedAt ![0, 3, 5, 7, 10, 11] (SixSectionData.terms 72) 2
  decide +kernel

private theorem check73_0 : Checked 73 0 := by
  change CheckedAt ![0, 3, 5, 7, 10, 12] (SixSectionData.terms 73) 0
  decide +kernel

private theorem check73_1 : Checked 73 1 := by
  change CheckedAt ![0, 3, 5, 7, 10, 12] (SixSectionData.terms 73) 1
  decide +kernel

private theorem check73_2 : Checked 73 2 := by
  change CheckedAt ![0, 3, 5, 7, 10, 12] (SixSectionData.terms 73) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 5) (i : Fin 3) : Checked ⟨j.val + 69, by omega⟩ i := by
  fin_cases j <;> fin_cases i
  · exact check69_0
  · exact check69_1
  · exact check69_2
  · exact check70_0
  · exact check70_1
  · exact check70_2
  · exact check71_0
  · exact check71_1
  · exact check71_2
  · exact check72_0
  · exact check72_1
  · exact check72_2
  · exact check73_0
  · exact check73_1
  · exact check73_2

end OMA.MDO4.SixKroneckerBatch69
