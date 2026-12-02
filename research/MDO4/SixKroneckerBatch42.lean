import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 42 through 46. -/

namespace OMA.MDO4.SixKroneckerBatch42

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check42_0 : Checked 42 0 := by
  change CheckedAt ![0, 1, 3, 9, 10, 12] (SixSectionData.terms 42) 0
  decide +kernel

private theorem check42_1 : Checked 42 1 := by
  change CheckedAt ![0, 1, 3, 9, 10, 12] (SixSectionData.terms 42) 1
  decide +kernel

private theorem check42_2 : Checked 42 2 := by
  change CheckedAt ![0, 1, 3, 9, 10, 12] (SixSectionData.terms 42) 2
  decide +kernel

private theorem check43_0 : Checked 43 0 := by
  change CheckedAt ![0, 1, 7, 8, 9, 10] (SixSectionData.terms 43) 0
  decide +kernel

private theorem check43_1 : Checked 43 1 := by
  change CheckedAt ![0, 1, 7, 8, 9, 10] (SixSectionData.terms 43) 1
  decide +kernel

private theorem check43_2 : Checked 43 2 := by
  change CheckedAt ![0, 1, 7, 8, 9, 10] (SixSectionData.terms 43) 2
  decide +kernel

private theorem check44_0 : Checked 44 0 := by
  change CheckedAt ![0, 1, 7, 8, 9, 11] (SixSectionData.terms 44) 0
  decide +kernel

private theorem check44_1 : Checked 44 1 := by
  change CheckedAt ![0, 1, 7, 8, 9, 11] (SixSectionData.terms 44) 1
  decide +kernel

private theorem check44_2 : Checked 44 2 := by
  change CheckedAt ![0, 1, 7, 8, 9, 11] (SixSectionData.terms 44) 2
  decide +kernel

private theorem check45_0 : Checked 45 0 := by
  change CheckedAt ![0, 1, 7, 9, 10, 11] (SixSectionData.terms 45) 0
  decide +kernel

private theorem check45_1 : Checked 45 1 := by
  change CheckedAt ![0, 1, 7, 9, 10, 11] (SixSectionData.terms 45) 1
  decide +kernel

private theorem check45_2 : Checked 45 2 := by
  change CheckedAt ![0, 1, 7, 9, 10, 11] (SixSectionData.terms 45) 2
  decide +kernel

private theorem check46_0 : Checked 46 0 := by
  change CheckedAt ![0, 1, 9, 10, 11, 12] (SixSectionData.terms 46) 0
  decide +kernel

private theorem check46_1 : Checked 46 1 := by
  change CheckedAt ![0, 1, 9, 10, 11, 12] (SixSectionData.terms 46) 1
  decide +kernel

private theorem check46_2 : Checked 46 2 := by
  change CheckedAt ![0, 1, 9, 10, 11, 12] (SixSectionData.terms 46) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 5) (i : Fin 3) : Checked ⟨j.val + 42, by omega⟩ i := by
  fin_cases j <;> fin_cases i
  · exact check42_0
  · exact check42_1
  · exact check42_2
  · exact check43_0
  · exact check43_1
  · exact check43_2
  · exact check44_0
  · exact check44_1
  · exact check44_2
  · exact check45_0
  · exact check45_1
  · exact check45_2
  · exact check46_0
  · exact check46_1
  · exact check46_2

end OMA.MDO4.SixKroneckerBatch42
