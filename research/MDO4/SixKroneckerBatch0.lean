import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 0 through 0. -/

namespace OMA.MDO4.SixKroneckerBatch0

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check0_0 : Checked 0 0 := by
  change CheckedAt ![5, 1, 2, 3, 4, 0] (SixSectionData.terms 0) 0
  decide +kernel

private theorem check0_1 : Checked 0 1 := by
  change CheckedAt ![5, 1, 2, 3, 4, 0] (SixSectionData.terms 0) 1
  decide +kernel

private theorem check0_2 : Checked 0 2 := by
  change CheckedAt ![5, 1, 2, 3, 4, 0] (SixSectionData.terms 0) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 1) (i : Fin 3) : Checked ⟨j.val + 0, by omega⟩ i := by
  fin_cases j
  fin_cases i
  · exact check0_0
  · exact check0_1
  · exact check0_2

end OMA.MDO4.SixKroneckerBatch0
