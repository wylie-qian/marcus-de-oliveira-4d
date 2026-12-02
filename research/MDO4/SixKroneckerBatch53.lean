import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 53 through 53. -/

namespace OMA.MDO4.SixKroneckerBatch53

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check53_0 : Checked 53 0 := by
  change CheckedAt ![0, 3, 4, 5, 7, 12] (SixSectionData.terms 53) 0
  decide +kernel

private theorem check53_1 : Checked 53 1 := by
  change CheckedAt ![0, 3, 4, 5, 7, 12] (SixSectionData.terms 53) 1
  decide +kernel

private theorem check53_2 : Checked 53 2 := by
  change CheckedAt ![0, 3, 4, 5, 7, 12] (SixSectionData.terms 53) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 1) (i : Fin 3) : Checked ⟨j.val + 53, by omega⟩ i := by
  fin_cases j
  fin_cases i
  · exact check53_0
  · exact check53_1
  · exact check53_2

end OMA.MDO4.SixKroneckerBatch53
