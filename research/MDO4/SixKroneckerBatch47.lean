import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 47 through 51. -/

namespace OMA.MDO4.SixKroneckerBatch47

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check47_0 : Checked 47 0 := by
  change CheckedAt ![0, 3, 4, 5, 6, 7] (SixSectionData.terms 47) 0
  decide +kernel

private theorem check47_1 : Checked 47 1 := by
  change CheckedAt ![0, 3, 4, 5, 6, 7] (SixSectionData.terms 47) 1
  decide +kernel

private theorem check47_2 : Checked 47 2 := by
  change CheckedAt ![0, 3, 4, 5, 6, 7] (SixSectionData.terms 47) 2
  decide +kernel

private theorem check48_0 : Checked 48 0 := by
  change CheckedAt ![0, 3, 4, 5, 6, 9] (SixSectionData.terms 48) 0
  decide +kernel

private theorem check48_1 : Checked 48 1 := by
  change CheckedAt ![0, 3, 4, 5, 6, 9] (SixSectionData.terms 48) 1
  decide +kernel

private theorem check48_2 : Checked 48 2 := by
  change CheckedAt ![0, 3, 4, 5, 6, 9] (SixSectionData.terms 48) 2
  decide +kernel

private theorem check49_0 : Checked 49 0 := by
  change CheckedAt ![0, 3, 4, 5, 7, 8] (SixSectionData.terms 49) 0
  decide +kernel

private theorem check49_1 : Checked 49 1 := by
  change CheckedAt ![0, 3, 4, 5, 7, 8] (SixSectionData.terms 49) 1
  decide +kernel

private theorem check49_2 : Checked 49 2 := by
  change CheckedAt ![0, 3, 4, 5, 7, 8] (SixSectionData.terms 49) 2
  decide +kernel

private theorem check50_0 : Checked 50 0 := by
  change CheckedAt ![0, 3, 4, 5, 7, 9] (SixSectionData.terms 50) 0
  decide +kernel

private theorem check50_1 : Checked 50 1 := by
  change CheckedAt ![0, 3, 4, 5, 7, 9] (SixSectionData.terms 50) 1
  decide +kernel

private theorem check50_2 : Checked 50 2 := by
  change CheckedAt ![0, 3, 4, 5, 7, 9] (SixSectionData.terms 50) 2
  decide +kernel

private theorem check51_0 : Checked 51 0 := by
  change CheckedAt ![0, 3, 4, 5, 7, 10] (SixSectionData.terms 51) 0
  decide +kernel

private theorem check51_1 : Checked 51 1 := by
  change CheckedAt ![0, 3, 4, 5, 7, 10] (SixSectionData.terms 51) 1
  decide +kernel

private theorem check51_2 : Checked 51 2 := by
  change CheckedAt ![0, 3, 4, 5, 7, 10] (SixSectionData.terms 51) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 5) (i : Fin 3) : Checked ⟨j.val + 47, by omega⟩ i := by
  fin_cases j <;> fin_cases i
  · exact check47_0
  · exact check47_1
  · exact check47_2
  · exact check48_0
  · exact check48_1
  · exact check48_2
  · exact check49_0
  · exact check49_1
  · exact check49_2
  · exact check50_0
  · exact check50_1
  · exact check50_2
  · exact check51_0
  · exact check51_1
  · exact check51_2

end OMA.MDO4.SixKroneckerBatch47
