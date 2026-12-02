import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 27 through 31. -/

namespace OMA.MDO4.SixKroneckerBatch27

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check27_0 : Checked 27 0 := by
  change CheckedAt ![0, 1, 3, 6, 8, 9] (SixSectionData.terms 27) 0
  decide +kernel

private theorem check27_1 : Checked 27 1 := by
  change CheckedAt ![0, 1, 3, 6, 8, 9] (SixSectionData.terms 27) 1
  decide +kernel

private theorem check27_2 : Checked 27 2 := by
  change CheckedAt ![0, 1, 3, 6, 8, 9] (SixSectionData.terms 27) 2
  decide +kernel

private theorem check28_0 : Checked 28 0 := by
  change CheckedAt ![0, 1, 3, 6, 9, 10] (SixSectionData.terms 28) 0
  decide +kernel

private theorem check28_1 : Checked 28 1 := by
  change CheckedAt ![0, 1, 3, 6, 9, 10] (SixSectionData.terms 28) 1
  decide +kernel

private theorem check28_2 : Checked 28 2 := by
  change CheckedAt ![0, 1, 3, 6, 9, 10] (SixSectionData.terms 28) 2
  decide +kernel

private theorem check29_0 : Checked 29 0 := by
  change CheckedAt ![0, 1, 3, 6, 9, 11] (SixSectionData.terms 29) 0
  decide +kernel

private theorem check29_1 : Checked 29 1 := by
  change CheckedAt ![0, 1, 3, 6, 9, 11] (SixSectionData.terms 29) 1
  decide +kernel

private theorem check29_2 : Checked 29 2 := by
  change CheckedAt ![0, 1, 3, 6, 9, 11] (SixSectionData.terms 29) 2
  decide +kernel

private theorem check30_0 : Checked 30 0 := by
  change CheckedAt ![0, 1, 3, 6, 9, 12] (SixSectionData.terms 30) 0
  decide +kernel

private theorem check30_1 : Checked 30 1 := by
  change CheckedAt ![0, 1, 3, 6, 9, 12] (SixSectionData.terms 30) 1
  decide +kernel

private theorem check30_2 : Checked 30 2 := by
  change CheckedAt ![0, 1, 3, 6, 9, 12] (SixSectionData.terms 30) 2
  decide +kernel

private theorem check31_0 : Checked 31 0 := by
  change CheckedAt ![0, 1, 3, 7, 8, 9] (SixSectionData.terms 31) 0
  decide +kernel

private theorem check31_1 : Checked 31 1 := by
  change CheckedAt ![0, 1, 3, 7, 8, 9] (SixSectionData.terms 31) 1
  decide +kernel

private theorem check31_2 : Checked 31 2 := by
  change CheckedAt ![0, 1, 3, 7, 8, 9] (SixSectionData.terms 31) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 5) (i : Fin 3) : Checked ⟨j.val + 27, by omega⟩ i := by
  fin_cases j <;> fin_cases i
  · exact check27_0
  · exact check27_1
  · exact check27_2
  · exact check28_0
  · exact check28_1
  · exact check28_2
  · exact check29_0
  · exact check29_1
  · exact check29_2
  · exact check30_0
  · exact check30_1
  · exact check30_2
  · exact check31_0
  · exact check31_1
  · exact check31_2

end OMA.MDO4.SixKroneckerBatch27
