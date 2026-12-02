import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 52 through 52. -/

namespace OMA.MDO4.SixKroneckerBatch52

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check52_0 : Checked 52 0 := by
  change CheckedAt ![0, 3, 4, 5, 7, 11] (SixSectionData.terms 52) 0
  decide +kernel

private theorem check52_1 : Checked 52 1 := by
  change CheckedAt ![0, 3, 4, 5, 7, 11] (SixSectionData.terms 52) 1
  decide +kernel

private theorem check52_2 : Checked 52 2 := by
  change CheckedAt ![0, 3, 4, 5, 7, 11] (SixSectionData.terms 52) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 1) (i : Fin 3) : Checked ⟨j.val + 52, by omega⟩ i := by
  fin_cases j
  fin_cases i
  · exact check52_0
  · exact check52_1
  · exact check52_2

end OMA.MDO4.SixKroneckerBatch52
