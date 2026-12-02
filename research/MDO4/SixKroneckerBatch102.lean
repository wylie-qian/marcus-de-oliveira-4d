import MDO4.SixKroneckerKernel

/-! Integer determinant checks for the section of six four-cycle axes. -/

namespace OMA.MDO4.SixKroneckerBatch102

open SixKroneckerKernel (Checked CheckedAt)

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check0 : Checked 102 0 := by
  change CheckedAt ![7, 8, 9, 10, 11, 12] (SixSectionData.terms 102) 0
  decide +kernel

private theorem check1 : Checked 102 1 := by
  change CheckedAt ![7, 8, 9, 10, 11, 12] (SixSectionData.terms 102) 1
  decide +kernel

private theorem check2 : Checked 102 2 := by
  change CheckedAt ![7, 8, 9, 10, 11, 12] (SixSectionData.terms 102) 2
  decide +kernel

/-- The determinant identity holds at all three integer bases. -/
theorem checked (i : Fin 3) : Checked 102 i := by
  fin_cases i
  · exact check0
  · exact check1
  · exact check2

end OMA.MDO4.SixKroneckerBatch102
