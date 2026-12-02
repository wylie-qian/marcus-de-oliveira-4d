import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 79 through 83. -/

namespace OMA.MDO4.SixKroneckerBatch79

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check79_0 : Checked 79 0 := by
  change CheckedAt ![0, 3, 7, 8, 9, 11] (SixSectionData.terms 79) 0
  decide +kernel

private theorem check79_1 : Checked 79 1 := by
  change CheckedAt ![0, 3, 7, 8, 9, 11] (SixSectionData.terms 79) 1
  decide +kernel

private theorem check79_2 : Checked 79 2 := by
  change CheckedAt ![0, 3, 7, 8, 9, 11] (SixSectionData.terms 79) 2
  decide +kernel

private theorem check80_0 : Checked 80 0 := by
  change CheckedAt ![0, 3, 7, 8, 9, 12] (SixSectionData.terms 80) 0
  decide +kernel

private theorem check80_1 : Checked 80 1 := by
  change CheckedAt ![0, 3, 7, 8, 9, 12] (SixSectionData.terms 80) 1
  decide +kernel

private theorem check80_2 : Checked 80 2 := by
  change CheckedAt ![0, 3, 7, 8, 9, 12] (SixSectionData.terms 80) 2
  decide +kernel

private theorem check81_0 : Checked 81 0 := by
  change CheckedAt ![0, 3, 7, 8, 10, 11] (SixSectionData.terms 81) 0
  decide +kernel

private theorem check81_1 : Checked 81 1 := by
  change CheckedAt ![0, 3, 7, 8, 10, 11] (SixSectionData.terms 81) 1
  decide +kernel

private theorem check81_2 : Checked 81 2 := by
  change CheckedAt ![0, 3, 7, 8, 10, 11] (SixSectionData.terms 81) 2
  decide +kernel

private theorem check82_0 : Checked 82 0 := by
  change CheckedAt ![0, 3, 7, 8, 10, 12] (SixSectionData.terms 82) 0
  decide +kernel

private theorem check82_1 : Checked 82 1 := by
  change CheckedAt ![0, 3, 7, 8, 10, 12] (SixSectionData.terms 82) 1
  decide +kernel

private theorem check82_2 : Checked 82 2 := by
  change CheckedAt ![0, 3, 7, 8, 10, 12] (SixSectionData.terms 82) 2
  decide +kernel

private theorem check83_0 : Checked 83 0 := by
  change CheckedAt ![0, 3, 7, 8, 11, 12] (SixSectionData.terms 83) 0
  decide +kernel

private theorem check83_1 : Checked 83 1 := by
  change CheckedAt ![0, 3, 7, 8, 11, 12] (SixSectionData.terms 83) 1
  decide +kernel

private theorem check83_2 : Checked 83 2 := by
  change CheckedAt ![0, 3, 7, 8, 11, 12] (SixSectionData.terms 83) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 5) (i : Fin 3) : Checked ⟨j.val + 79, by omega⟩ i := by
  fin_cases j <;> fin_cases i
  · exact check79_0
  · exact check79_1
  · exact check79_2
  · exact check80_0
  · exact check80_1
  · exact check80_2
  · exact check81_0
  · exact check81_1
  · exact check81_2
  · exact check82_0
  · exact check82_1
  · exact check82_2
  · exact check83_0
  · exact check83_1
  · exact check83_2

end OMA.MDO4.SixKroneckerBatch79
