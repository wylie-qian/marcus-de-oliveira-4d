import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 17 through 21. -/

namespace OMA.MDO4.SixKroneckerBatch17

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check17_0 : Checked 17 0 := by
  change CheckedAt ![0, 1, 3, 4, 7, 9] (SixSectionData.terms 17) 0
  decide +kernel

private theorem check17_1 : Checked 17 1 := by
  change CheckedAt ![0, 1, 3, 4, 7, 9] (SixSectionData.terms 17) 1
  decide +kernel

private theorem check17_2 : Checked 17 2 := by
  change CheckedAt ![0, 1, 3, 4, 7, 9] (SixSectionData.terms 17) 2
  decide +kernel

private theorem check18_0 : Checked 18 0 := by
  change CheckedAt ![0, 1, 3, 4, 7, 10] (SixSectionData.terms 18) 0
  decide +kernel

private theorem check18_1 : Checked 18 1 := by
  change CheckedAt ![0, 1, 3, 4, 7, 10] (SixSectionData.terms 18) 1
  decide +kernel

private theorem check18_2 : Checked 18 2 := by
  change CheckedAt ![0, 1, 3, 4, 7, 10] (SixSectionData.terms 18) 2
  decide +kernel

private theorem check19_0 : Checked 19 0 := by
  change CheckedAt ![0, 1, 3, 4, 7, 11] (SixSectionData.terms 19) 0
  decide +kernel

private theorem check19_1 : Checked 19 1 := by
  change CheckedAt ![0, 1, 3, 4, 7, 11] (SixSectionData.terms 19) 1
  decide +kernel

private theorem check19_2 : Checked 19 2 := by
  change CheckedAt ![0, 1, 3, 4, 7, 11] (SixSectionData.terms 19) 2
  decide +kernel

private theorem check20_0 : Checked 20 0 := by
  change CheckedAt ![0, 1, 3, 4, 7, 12] (SixSectionData.terms 20) 0
  decide +kernel

private theorem check20_1 : Checked 20 1 := by
  change CheckedAt ![0, 1, 3, 4, 7, 12] (SixSectionData.terms 20) 1
  decide +kernel

private theorem check20_2 : Checked 20 2 := by
  change CheckedAt ![0, 1, 3, 4, 7, 12] (SixSectionData.terms 20) 2
  decide +kernel

private theorem check21_0 : Checked 21 0 := by
  change CheckedAt ![0, 1, 3, 4, 9, 10] (SixSectionData.terms 21) 0
  decide +kernel

private theorem check21_1 : Checked 21 1 := by
  change CheckedAt ![0, 1, 3, 4, 9, 10] (SixSectionData.terms 21) 1
  decide +kernel

private theorem check21_2 : Checked 21 2 := by
  change CheckedAt ![0, 1, 3, 4, 9, 10] (SixSectionData.terms 21) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 5) (i : Fin 3) : Checked ⟨j.val + 17, by omega⟩ i := by
  fin_cases j <;> fin_cases i
  · exact check17_0
  · exact check17_1
  · exact check17_2
  · exact check18_0
  · exact check18_1
  · exact check18_2
  · exact check19_0
  · exact check19_1
  · exact check19_2
  · exact check20_0
  · exact check20_1
  · exact check20_2
  · exact check21_0
  · exact check21_1
  · exact check21_2

end OMA.MDO4.SixKroneckerBatch17
