import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 11 through 11. -/

namespace OMA.MDO4.SixKroneckerBatch11

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check11_0 : Checked 11 0 := by
  change CheckedAt ![6, 1, 3, 4, 5, 0] (SixSectionData.terms 11) 0
  decide +kernel

private theorem check11_1 : Checked 11 1 := by
  change CheckedAt ![6, 1, 3, 4, 5, 0] (SixSectionData.terms 11) 1
  decide +kernel

private theorem check11_2 : Checked 11 2 := by
  change CheckedAt ![6, 1, 3, 4, 5, 0] (SixSectionData.terms 11) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 1) (i : Fin 3) : Checked ⟨j.val + 11, by omega⟩ i := by
  fin_cases j
  fin_cases i
  · exact check11_0
  · exact check11_1
  · exact check11_2

end OMA.MDO4.SixKroneckerBatch11
