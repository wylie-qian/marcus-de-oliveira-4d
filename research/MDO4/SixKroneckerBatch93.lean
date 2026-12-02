import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 93 through 97. -/

namespace OMA.MDO4.SixKroneckerBatch93

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check93_0 : Checked 93 0 := by
  change CheckedAt ![3, 4, 5, 7, 9, 11] (SixSectionData.terms 93) 0
  decide +kernel

private theorem check93_1 : Checked 93 1 := by
  change CheckedAt ![3, 4, 5, 7, 9, 11] (SixSectionData.terms 93) 1
  decide +kernel

private theorem check93_2 : Checked 93 2 := by
  change CheckedAt ![3, 4, 5, 7, 9, 11] (SixSectionData.terms 93) 2
  decide +kernel

private theorem check94_0 : Checked 94 0 := by
  change CheckedAt ![3, 4, 5, 7, 9, 12] (SixSectionData.terms 94) 0
  decide +kernel

private theorem check94_1 : Checked 94 1 := by
  change CheckedAt ![3, 4, 5, 7, 9, 12] (SixSectionData.terms 94) 1
  decide +kernel

private theorem check94_2 : Checked 94 2 := by
  change CheckedAt ![3, 4, 5, 7, 9, 12] (SixSectionData.terms 94) 2
  decide +kernel

private theorem check95_0 : Checked 95 0 := by
  change CheckedAt ![3, 4, 5, 7, 10, 12] (SixSectionData.terms 95) 0
  decide +kernel

private theorem check95_1 : Checked 95 1 := by
  change CheckedAt ![3, 4, 5, 7, 10, 12] (SixSectionData.terms 95) 1
  decide +kernel

private theorem check95_2 : Checked 95 2 := by
  change CheckedAt ![3, 4, 5, 7, 10, 12] (SixSectionData.terms 95) 2
  decide +kernel

private theorem check96_0 : Checked 96 0 := by
  change CheckedAt ![3, 4, 5, 8, 9, 11] (SixSectionData.terms 96) 0
  decide +kernel

private theorem check96_1 : Checked 96 1 := by
  change CheckedAt ![3, 4, 5, 8, 9, 11] (SixSectionData.terms 96) 1
  decide +kernel

private theorem check96_2 : Checked 96 2 := by
  change CheckedAt ![3, 4, 5, 8, 9, 11] (SixSectionData.terms 96) 2
  decide +kernel

private theorem check97_0 : Checked 97 0 := by
  change CheckedAt ![3, 4, 7, 8, 9, 10] (SixSectionData.terms 97) 0
  decide +kernel

private theorem check97_1 : Checked 97 1 := by
  change CheckedAt ![3, 4, 7, 8, 9, 10] (SixSectionData.terms 97) 1
  decide +kernel

private theorem check97_2 : Checked 97 2 := by
  change CheckedAt ![3, 4, 7, 8, 9, 10] (SixSectionData.terms 97) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 5) (i : Fin 3) : Checked ⟨j.val + 93, by omega⟩ i := by
  fin_cases j <;> fin_cases i
  · exact check93_0
  · exact check93_1
  · exact check93_2
  · exact check94_0
  · exact check94_1
  · exact check94_2
  · exact check95_0
  · exact check95_1
  · exact check95_2
  · exact check96_0
  · exact check96_1
  · exact check96_2
  · exact check97_0
  · exact check97_1
  · exact check97_2

end OMA.MDO4.SixKroneckerBatch93
