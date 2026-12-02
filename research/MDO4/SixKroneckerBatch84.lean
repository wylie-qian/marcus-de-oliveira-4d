import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 84 through 86. -/

namespace OMA.MDO4.SixKroneckerBatch84

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check84_0 : Checked 84 0 := by
  change CheckedAt ![0, 3, 7, 9, 10, 11] (SixSectionData.terms 84) 0
  decide +kernel

private theorem check84_1 : Checked 84 1 := by
  change CheckedAt ![0, 3, 7, 9, 10, 11] (SixSectionData.terms 84) 1
  decide +kernel

private theorem check84_2 : Checked 84 2 := by
  change CheckedAt ![0, 3, 7, 9, 10, 11] (SixSectionData.terms 84) 2
  decide +kernel

private theorem check85_0 : Checked 85 0 := by
  change CheckedAt ![0, 3, 7, 9, 10, 12] (SixSectionData.terms 85) 0
  decide +kernel

private theorem check85_1 : Checked 85 1 := by
  change CheckedAt ![0, 3, 7, 9, 10, 12] (SixSectionData.terms 85) 1
  decide +kernel

private theorem check85_2 : Checked 85 2 := by
  change CheckedAt ![0, 3, 7, 9, 10, 12] (SixSectionData.terms 85) 2
  decide +kernel

private theorem check86_0 : Checked 86 0 := by
  change CheckedAt ![0, 3, 8, 9, 10, 12] (SixSectionData.terms 86) 0
  decide +kernel

private theorem check86_1 : Checked 86 1 := by
  change CheckedAt ![0, 3, 8, 9, 10, 12] (SixSectionData.terms 86) 1
  decide +kernel

private theorem check86_2 : Checked 86 2 := by
  change CheckedAt ![0, 3, 8, 9, 10, 12] (SixSectionData.terms 86) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 3) (i : Fin 3) : Checked ⟨j.val + 84, by omega⟩ i := by
  fin_cases j <;> fin_cases i
  · exact check84_0
  · exact check84_1
  · exact check84_2
  · exact check85_0
  · exact check85_1
  · exact check85_2
  · exact check86_0
  · exact check86_1
  · exact check86_2

end OMA.MDO4.SixKroneckerBatch84
