import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 32 through 36. -/

namespace OMA.MDO4.SixKroneckerBatch32

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check32_0 : Checked 32 0 := by
  change CheckedAt ![0, 1, 3, 7, 8, 10] (SixSectionData.terms 32) 0
  decide +kernel

private theorem check32_1 : Checked 32 1 := by
  change CheckedAt ![0, 1, 3, 7, 8, 10] (SixSectionData.terms 32) 1
  decide +kernel

private theorem check32_2 : Checked 32 2 := by
  change CheckedAt ![0, 1, 3, 7, 8, 10] (SixSectionData.terms 32) 2
  decide +kernel

private theorem check33_0 : Checked 33 0 := by
  change CheckedAt ![0, 1, 3, 7, 9, 10] (SixSectionData.terms 33) 0
  decide +kernel

private theorem check33_1 : Checked 33 1 := by
  change CheckedAt ![0, 1, 3, 7, 9, 10] (SixSectionData.terms 33) 1
  decide +kernel

private theorem check33_2 : Checked 33 2 := by
  change CheckedAt ![0, 1, 3, 7, 9, 10] (SixSectionData.terms 33) 2
  decide +kernel

private theorem check34_0 : Checked 34 0 := by
  change CheckedAt ![0, 1, 3, 7, 9, 11] (SixSectionData.terms 34) 0
  decide +kernel

private theorem check34_1 : Checked 34 1 := by
  change CheckedAt ![0, 1, 3, 7, 9, 11] (SixSectionData.terms 34) 1
  decide +kernel

private theorem check34_2 : Checked 34 2 := by
  change CheckedAt ![0, 1, 3, 7, 9, 11] (SixSectionData.terms 34) 2
  decide +kernel

private theorem check35_0 : Checked 35 0 := by
  change CheckedAt ![0, 1, 3, 7, 9, 12] (SixSectionData.terms 35) 0
  decide +kernel

private theorem check35_1 : Checked 35 1 := by
  change CheckedAt ![0, 1, 3, 7, 9, 12] (SixSectionData.terms 35) 1
  decide +kernel

private theorem check35_2 : Checked 35 2 := by
  change CheckedAt ![0, 1, 3, 7, 9, 12] (SixSectionData.terms 35) 2
  decide +kernel

private theorem check36_0 : Checked 36 0 := by
  change CheckedAt ![0, 1, 3, 7, 10, 12] (SixSectionData.terms 36) 0
  decide +kernel

private theorem check36_1 : Checked 36 1 := by
  change CheckedAt ![0, 1, 3, 7, 10, 12] (SixSectionData.terms 36) 1
  decide +kernel

private theorem check36_2 : Checked 36 2 := by
  change CheckedAt ![0, 1, 3, 7, 10, 12] (SixSectionData.terms 36) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 5) (i : Fin 3) : Checked ⟨j.val + 32, by omega⟩ i := by
  fin_cases j <;> fin_cases i
  · exact check32_0
  · exact check32_1
  · exact check32_2
  · exact check33_0
  · exact check33_1
  · exact check33_2
  · exact check34_0
  · exact check34_1
  · exact check34_2
  · exact check35_0
  · exact check35_1
  · exact check35_2
  · exact check36_0
  · exact check36_1
  · exact check36_2

end OMA.MDO4.SixKroneckerBatch32
