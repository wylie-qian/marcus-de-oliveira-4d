import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 88 through 92. -/

namespace OMA.MDO4.SixKroneckerBatch88

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check88_0 : Checked 88 0 := by
  change CheckedAt ![0, 7, 8, 9, 11, 12] (SixSectionData.terms 88) 0
  decide +kernel

private theorem check88_1 : Checked 88 1 := by
  change CheckedAt ![0, 7, 8, 9, 11, 12] (SixSectionData.terms 88) 1
  decide +kernel

private theorem check88_2 : Checked 88 2 := by
  change CheckedAt ![0, 7, 8, 9, 11, 12] (SixSectionData.terms 88) 2
  decide +kernel

private theorem check89_0 : Checked 89 0 := by
  change CheckedAt ![3, 4, 5, 6, 7, 8] (SixSectionData.terms 89) 0
  decide +kernel

private theorem check89_1 : Checked 89 1 := by
  change CheckedAt ![3, 4, 5, 6, 7, 8] (SixSectionData.terms 89) 1
  decide +kernel

private theorem check89_2 : Checked 89 2 := by
  change CheckedAt ![3, 4, 5, 6, 7, 8] (SixSectionData.terms 89) 2
  decide +kernel

private theorem check90_0 : Checked 90 0 := by
  change CheckedAt ![3, 4, 5, 6, 7, 9] (SixSectionData.terms 90) 0
  decide +kernel

private theorem check90_1 : Checked 90 1 := by
  change CheckedAt ![3, 4, 5, 6, 7, 9] (SixSectionData.terms 90) 1
  decide +kernel

private theorem check90_2 : Checked 90 2 := by
  change CheckedAt ![3, 4, 5, 6, 7, 9] (SixSectionData.terms 90) 2
  decide +kernel

private theorem check91_0 : Checked 91 0 := by
  change CheckedAt ![3, 4, 5, 7, 8, 9] (SixSectionData.terms 91) 0
  decide +kernel

private theorem check91_1 : Checked 91 1 := by
  change CheckedAt ![3, 4, 5, 7, 8, 9] (SixSectionData.terms 91) 1
  decide +kernel

private theorem check91_2 : Checked 91 2 := by
  change CheckedAt ![3, 4, 5, 7, 8, 9] (SixSectionData.terms 91) 2
  decide +kernel

private theorem check92_0 : Checked 92 0 := by
  change CheckedAt ![3, 4, 5, 7, 8, 10] (SixSectionData.terms 92) 0
  decide +kernel

private theorem check92_1 : Checked 92 1 := by
  change CheckedAt ![3, 4, 5, 7, 8, 10] (SixSectionData.terms 92) 1
  decide +kernel

private theorem check92_2 : Checked 92 2 := by
  change CheckedAt ![3, 4, 5, 7, 8, 10] (SixSectionData.terms 92) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 5) (i : Fin 3) : Checked ⟨j.val + 88, by omega⟩ i := by
  fin_cases j <;> fin_cases i
  · exact check88_0
  · exact check88_1
  · exact check88_2
  · exact check89_0
  · exact check89_1
  · exact check89_2
  · exact check90_0
  · exact check90_1
  · exact check90_2
  · exact check91_0
  · exact check91_1
  · exact check91_2
  · exact check92_0
  · exact check92_1
  · exact check92_2

end OMA.MDO4.SixKroneckerBatch88
