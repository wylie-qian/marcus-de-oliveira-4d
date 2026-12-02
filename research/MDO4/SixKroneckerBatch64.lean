import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 64 through 68. -/

namespace OMA.MDO4.SixKroneckerBatch64

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check64_0 : Checked 64 0 := by
  change CheckedAt ![0, 3, 4, 7, 10, 11] (SixSectionData.terms 64) 0
  decide +kernel

private theorem check64_1 : Checked 64 1 := by
  change CheckedAt ![0, 3, 4, 7, 10, 11] (SixSectionData.terms 64) 1
  decide +kernel

private theorem check64_2 : Checked 64 2 := by
  change CheckedAt ![0, 3, 4, 7, 10, 11] (SixSectionData.terms 64) 2
  decide +kernel

private theorem check65_0 : Checked 65 0 := by
  change CheckedAt ![0, 3, 4, 7, 10, 12] (SixSectionData.terms 65) 0
  decide +kernel

private theorem check65_1 : Checked 65 1 := by
  change CheckedAt ![0, 3, 4, 7, 10, 12] (SixSectionData.terms 65) 1
  decide +kernel

private theorem check65_2 : Checked 65 2 := by
  change CheckedAt ![0, 3, 4, 7, 10, 12] (SixSectionData.terms 65) 2
  decide +kernel

private theorem check66_0 : Checked 66 0 := by
  change CheckedAt ![0, 3, 5, 7, 8, 9] (SixSectionData.terms 66) 0
  decide +kernel

private theorem check66_1 : Checked 66 1 := by
  change CheckedAt ![0, 3, 5, 7, 8, 9] (SixSectionData.terms 66) 1
  decide +kernel

private theorem check66_2 : Checked 66 2 := by
  change CheckedAt ![0, 3, 5, 7, 8, 9] (SixSectionData.terms 66) 2
  decide +kernel

private theorem check67_0 : Checked 67 0 := by
  change CheckedAt ![0, 3, 5, 7, 8, 11] (SixSectionData.terms 67) 0
  decide +kernel

private theorem check67_1 : Checked 67 1 := by
  change CheckedAt ![0, 3, 5, 7, 8, 11] (SixSectionData.terms 67) 1
  decide +kernel

private theorem check67_2 : Checked 67 2 := by
  change CheckedAt ![0, 3, 5, 7, 8, 11] (SixSectionData.terms 67) 2
  decide +kernel

private theorem check68_0 : Checked 68 0 := by
  change CheckedAt ![0, 3, 5, 7, 8, 12] (SixSectionData.terms 68) 0
  decide +kernel

private theorem check68_1 : Checked 68 1 := by
  change CheckedAt ![0, 3, 5, 7, 8, 12] (SixSectionData.terms 68) 1
  decide +kernel

private theorem check68_2 : Checked 68 2 := by
  change CheckedAt ![0, 3, 5, 7, 8, 12] (SixSectionData.terms 68) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 5) (i : Fin 3) : Checked ⟨j.val + 64, by omega⟩ i := by
  fin_cases j <;> fin_cases i
  · exact check64_0
  · exact check64_1
  · exact check64_2
  · exact check65_0
  · exact check65_1
  · exact check65_2
  · exact check66_0
  · exact check66_1
  · exact check66_2
  · exact check67_0
  · exact check67_1
  · exact check67_2
  · exact check68_0
  · exact check68_1
  · exact check68_2

end OMA.MDO4.SixKroneckerBatch64
