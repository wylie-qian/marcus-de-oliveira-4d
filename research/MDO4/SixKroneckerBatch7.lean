import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 7 through 10. -/

namespace OMA.MDO4.SixKroneckerBatch7

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check7_0 : Checked 7 0 := by
  change CheckedAt ![0, 1, 2, 3, 8, 10] (SixSectionData.terms 7) 0
  decide +kernel

private theorem check7_1 : Checked 7 1 := by
  change CheckedAt ![0, 1, 2, 3, 8, 10] (SixSectionData.terms 7) 1
  decide +kernel

private theorem check7_2 : Checked 7 2 := by
  change CheckedAt ![0, 1, 2, 3, 8, 10] (SixSectionData.terms 7) 2
  decide +kernel

private theorem check8_0 : Checked 8 0 := by
  change CheckedAt ![0, 1, 2, 7, 8, 9] (SixSectionData.terms 8) 0
  decide +kernel

private theorem check8_1 : Checked 8 1 := by
  change CheckedAt ![0, 1, 2, 7, 8, 9] (SixSectionData.terms 8) 1
  decide +kernel

private theorem check8_2 : Checked 8 2 := by
  change CheckedAt ![0, 1, 2, 7, 8, 9] (SixSectionData.terms 8) 2
  decide +kernel

private theorem check9_0 : Checked 9 0 := by
  change CheckedAt ![0, 1, 2, 7, 9, 11] (SixSectionData.terms 9) 0
  decide +kernel

private theorem check9_1 : Checked 9 1 := by
  change CheckedAt ![0, 1, 2, 7, 9, 11] (SixSectionData.terms 9) 1
  decide +kernel

private theorem check9_2 : Checked 9 2 := by
  change CheckedAt ![0, 1, 2, 7, 9, 11] (SixSectionData.terms 9) 2
  decide +kernel

private theorem check10_0 : Checked 10 0 := by
  change CheckedAt ![0, 1, 2, 7, 9, 12] (SixSectionData.terms 10) 0
  decide +kernel

private theorem check10_1 : Checked 10 1 := by
  change CheckedAt ![0, 1, 2, 7, 9, 12] (SixSectionData.terms 10) 1
  decide +kernel

private theorem check10_2 : Checked 10 2 := by
  change CheckedAt ![0, 1, 2, 7, 9, 12] (SixSectionData.terms 10) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 4) (i : Fin 3) : Checked ⟨j.val + 7, by omega⟩ i := by
  fin_cases j <;> fin_cases i
  · exact check7_0
  · exact check7_1
  · exact check7_2
  · exact check8_0
  · exact check8_1
  · exact check8_2
  · exact check9_0
  · exact check9_1
  · exact check9_2
  · exact check10_0
  · exact check10_1
  · exact check10_2

end OMA.MDO4.SixKroneckerBatch7
