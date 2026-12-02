import MDO4.SixKroneckerKernel

/-! Integer determinant checks for the section of one principal axis and five four-cycle axes. -/

namespace OMA.MDO4.SixKroneckerBatch87

open SixKroneckerKernel (Checked CheckedAt)

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check0 : Checked 87 0 := by
  change CheckedAt ![0, 7, 8, 9, 10, 11] (SixSectionData.terms 87) 0
  decide +kernel

private theorem check1 : Checked 87 1 := by
  change CheckedAt ![0, 7, 8, 9, 10, 11] (SixSectionData.terms 87) 1
  decide +kernel

private theorem check2 : Checked 87 2 := by
  change CheckedAt ![0, 7, 8, 9, 10, 11] (SixSectionData.terms 87) 2
  decide +kernel

/-- The determinant identity holds at all three integer bases. -/
theorem checked (i : Fin 3) : Checked 87 i := by
  fin_cases i
  · exact check0
  · exact check1
  · exact check2

end OMA.MDO4.SixKroneckerBatch87
