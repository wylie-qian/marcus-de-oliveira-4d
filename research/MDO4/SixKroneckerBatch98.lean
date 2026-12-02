import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 98 through 100. -/

namespace OMA.MDO4.SixKroneckerBatch98

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check98_0 : Checked 98 0 := by
  change CheckedAt ![3, 4, 7, 8, 9, 11] (SixSectionData.terms 98) 0
  decide +kernel

private theorem check98_1 : Checked 98 1 := by
  change CheckedAt ![3, 4, 7, 8, 9, 11] (SixSectionData.terms 98) 1
  decide +kernel

private theorem check98_2 : Checked 98 2 := by
  change CheckedAt ![3, 4, 7, 8, 9, 11] (SixSectionData.terms 98) 2
  decide +kernel

private theorem check99_0 : Checked 99 0 := by
  change CheckedAt ![3, 4, 7, 9, 10, 11] (SixSectionData.terms 99) 0
  decide +kernel

private theorem check99_1 : Checked 99 1 := by
  change CheckedAt ![3, 4, 7, 9, 10, 11] (SixSectionData.terms 99) 1
  decide +kernel

private theorem check99_2 : Checked 99 2 := by
  change CheckedAt ![3, 4, 7, 9, 10, 11] (SixSectionData.terms 99) 2
  decide +kernel

private theorem check100_0 : Checked 100 0 := by
  change CheckedAt ![3, 4, 7, 9, 10, 12] (SixSectionData.terms 100) 0
  decide +kernel

private theorem check100_1 : Checked 100 1 := by
  change CheckedAt ![3, 4, 7, 9, 10, 12] (SixSectionData.terms 100) 1
  decide +kernel

private theorem check100_2 : Checked 100 2 := by
  change CheckedAt ![3, 4, 7, 9, 10, 12] (SixSectionData.terms 100) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 3) (i : Fin 3) : Checked ⟨j.val + 98, by omega⟩ i := by
  fin_cases j <;> fin_cases i
  · exact check98_0
  · exact check98_1
  · exact check98_2
  · exact check99_0
  · exact check99_1
  · exact check99_2
  · exact check100_0
  · exact check100_1
  · exact check100_2

end OMA.MDO4.SixKroneckerBatch98
