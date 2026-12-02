import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 59 through 63. -/

namespace OMA.MDO4.SixKroneckerBatch59

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check59_0 : Checked 59 0 := by
  change CheckedAt ![0, 3, 4, 7, 8, 10] (SixSectionData.terms 59) 0
  decide +kernel

private theorem check59_1 : Checked 59 1 := by
  change CheckedAt ![0, 3, 4, 7, 8, 10] (SixSectionData.terms 59) 1
  decide +kernel

private theorem check59_2 : Checked 59 2 := by
  change CheckedAt ![0, 3, 4, 7, 8, 10] (SixSectionData.terms 59) 2
  decide +kernel

private theorem check60_0 : Checked 60 0 := by
  change CheckedAt ![0, 3, 4, 7, 8, 11] (SixSectionData.terms 60) 0
  decide +kernel

private theorem check60_1 : Checked 60 1 := by
  change CheckedAt ![0, 3, 4, 7, 8, 11] (SixSectionData.terms 60) 1
  decide +kernel

private theorem check60_2 : Checked 60 2 := by
  change CheckedAt ![0, 3, 4, 7, 8, 11] (SixSectionData.terms 60) 2
  decide +kernel

private theorem check61_0 : Checked 61 0 := by
  change CheckedAt ![0, 3, 4, 7, 9, 10] (SixSectionData.terms 61) 0
  decide +kernel

private theorem check61_1 : Checked 61 1 := by
  change CheckedAt ![0, 3, 4, 7, 9, 10] (SixSectionData.terms 61) 1
  decide +kernel

private theorem check61_2 : Checked 61 2 := by
  change CheckedAt ![0, 3, 4, 7, 9, 10] (SixSectionData.terms 61) 2
  decide +kernel

private theorem check62_0 : Checked 62 0 := by
  change CheckedAt ![0, 3, 4, 7, 9, 11] (SixSectionData.terms 62) 0
  decide +kernel

private theorem check62_1 : Checked 62 1 := by
  change CheckedAt ![0, 3, 4, 7, 9, 11] (SixSectionData.terms 62) 1
  decide +kernel

private theorem check62_2 : Checked 62 2 := by
  change CheckedAt ![0, 3, 4, 7, 9, 11] (SixSectionData.terms 62) 2
  decide +kernel

private theorem check63_0 : Checked 63 0 := by
  change CheckedAt ![0, 3, 4, 7, 9, 12] (SixSectionData.terms 63) 0
  decide +kernel

private theorem check63_1 : Checked 63 1 := by
  change CheckedAt ![0, 3, 4, 7, 9, 12] (SixSectionData.terms 63) 1
  decide +kernel

private theorem check63_2 : Checked 63 2 := by
  change CheckedAt ![0, 3, 4, 7, 9, 12] (SixSectionData.terms 63) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 5) (i : Fin 3) : Checked ⟨j.val + 59, by omega⟩ i := by
  fin_cases j <;> fin_cases i
  · exact check59_0
  · exact check59_1
  · exact check59_2
  · exact check60_0
  · exact check60_1
  · exact check60_2
  · exact check61_0
  · exact check61_1
  · exact check61_2
  · exact check62_0
  · exact check62_1
  · exact check62_2
  · exact check63_0
  · exact check63_1
  · exact check63_2

end OMA.MDO4.SixKroneckerBatch59
