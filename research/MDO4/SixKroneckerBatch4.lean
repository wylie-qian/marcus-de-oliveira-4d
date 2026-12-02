import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 4 through 6. -/

namespace OMA.MDO4.SixKroneckerBatch4

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check4_0 : Checked 4 0 := by
  change CheckedAt ![0, 1, 2, 3, 7, 8] (SixSectionData.terms 4) 0
  decide +kernel

private theorem check4_1 : Checked 4 1 := by
  change CheckedAt ![0, 1, 2, 3, 7, 8] (SixSectionData.terms 4) 1
  decide +kernel

private theorem check4_2 : Checked 4 2 := by
  change CheckedAt ![0, 1, 2, 3, 7, 8] (SixSectionData.terms 4) 2
  decide +kernel

private theorem check5_0 : Checked 5 0 := by
  change CheckedAt ![0, 1, 2, 3, 7, 9] (SixSectionData.terms 5) 0
  decide +kernel

private theorem check5_1 : Checked 5 1 := by
  change CheckedAt ![0, 1, 2, 3, 7, 9] (SixSectionData.terms 5) 1
  decide +kernel

private theorem check5_2 : Checked 5 2 := by
  change CheckedAt ![0, 1, 2, 3, 7, 9] (SixSectionData.terms 5) 2
  decide +kernel

private theorem check6_0 : Checked 6 0 := by
  change CheckedAt ![0, 1, 2, 3, 7, 10] (SixSectionData.terms 6) 0
  decide +kernel

private theorem check6_1 : Checked 6 1 := by
  change CheckedAt ![0, 1, 2, 3, 7, 10] (SixSectionData.terms 6) 1
  decide +kernel

private theorem check6_2 : Checked 6 2 := by
  change CheckedAt ![0, 1, 2, 3, 7, 10] (SixSectionData.terms 6) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 3) (i : Fin 3) : Checked ⟨j.val + 4, by omega⟩ i := by
  fin_cases j <;> fin_cases i
  · exact check4_0
  · exact check4_1
  · exact check4_2
  · exact check5_0
  · exact check5_1
  · exact check5_2
  · exact check6_0
  · exact check6_1
  · exact check6_2

end OMA.MDO4.SixKroneckerBatch4
