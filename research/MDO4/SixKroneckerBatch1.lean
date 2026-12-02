import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 1 through 3. -/

namespace OMA.MDO4.SixKroneckerBatch1

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check1_0 : Checked 1 0 := by
  change CheckedAt ![0, 1, 2, 3, 4, 7] (SixSectionData.terms 1) 0
  decide +kernel

private theorem check1_1 : Checked 1 1 := by
  change CheckedAt ![0, 1, 2, 3, 4, 7] (SixSectionData.terms 1) 1
  decide +kernel

private theorem check1_2 : Checked 1 2 := by
  change CheckedAt ![0, 1, 2, 3, 4, 7] (SixSectionData.terms 1) 2
  decide +kernel

private theorem check2_0 : Checked 2 0 := by
  change CheckedAt ![0, 1, 2, 3, 4, 9] (SixSectionData.terms 2) 0
  decide +kernel

private theorem check2_1 : Checked 2 1 := by
  change CheckedAt ![0, 1, 2, 3, 4, 9] (SixSectionData.terms 2) 1
  decide +kernel

private theorem check2_2 : Checked 2 2 := by
  change CheckedAt ![0, 1, 2, 3, 4, 9] (SixSectionData.terms 2) 2
  decide +kernel

private theorem check3_0 : Checked 3 0 := by
  change CheckedAt ![0, 1, 2, 3, 4, 10] (SixSectionData.terms 3) 0
  decide +kernel

private theorem check3_1 : Checked 3 1 := by
  change CheckedAt ![0, 1, 2, 3, 4, 10] (SixSectionData.terms 3) 1
  decide +kernel

private theorem check3_2 : Checked 3 2 := by
  change CheckedAt ![0, 1, 2, 3, 4, 10] (SixSectionData.terms 3) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 3) (i : Fin 3) : Checked ⟨j.val + 1, by omega⟩ i := by
  fin_cases j <;> fin_cases i
  · exact check1_0
  · exact check1_1
  · exact check1_2
  · exact check2_0
  · exact check2_1
  · exact check2_2
  · exact check3_0
  · exact check3_1
  · exact check3_2

end OMA.MDO4.SixKroneckerBatch1
