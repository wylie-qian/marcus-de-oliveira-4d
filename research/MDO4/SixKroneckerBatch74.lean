import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 74 through 78. -/

namespace OMA.MDO4.SixKroneckerBatch74

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check74_0 : Checked 74 0 := by
  change CheckedAt ![0, 3, 5, 7, 11, 12] (SixSectionData.terms 74) 0
  decide +kernel

private theorem check74_1 : Checked 74 1 := by
  change CheckedAt ![0, 3, 5, 7, 11, 12] (SixSectionData.terms 74) 1
  decide +kernel

private theorem check74_2 : Checked 74 2 := by
  change CheckedAt ![0, 3, 5, 7, 11, 12] (SixSectionData.terms 74) 2
  decide +kernel

private theorem check75_0 : Checked 75 0 := by
  change CheckedAt ![0, 3, 5, 9, 10, 11] (SixSectionData.terms 75) 0
  decide +kernel

private theorem check75_1 : Checked 75 1 := by
  change CheckedAt ![0, 3, 5, 9, 10, 11] (SixSectionData.terms 75) 1
  decide +kernel

private theorem check75_2 : Checked 75 2 := by
  change CheckedAt ![0, 3, 5, 9, 10, 11] (SixSectionData.terms 75) 2
  decide +kernel

private theorem check76_0 : Checked 76 0 := by
  change CheckedAt ![0, 3, 5, 9, 10, 12] (SixSectionData.terms 76) 0
  decide +kernel

private theorem check76_1 : Checked 76 1 := by
  change CheckedAt ![0, 3, 5, 9, 10, 12] (SixSectionData.terms 76) 1
  decide +kernel

private theorem check76_2 : Checked 76 2 := by
  change CheckedAt ![0, 3, 5, 9, 10, 12] (SixSectionData.terms 76) 2
  decide +kernel

private theorem check77_0 : Checked 77 0 := by
  change CheckedAt ![0, 3, 5, 9, 11, 12] (SixSectionData.terms 77) 0
  decide +kernel

private theorem check77_1 : Checked 77 1 := by
  change CheckedAt ![0, 3, 5, 9, 11, 12] (SixSectionData.terms 77) 1
  decide +kernel

private theorem check77_2 : Checked 77 2 := by
  change CheckedAt ![0, 3, 5, 9, 11, 12] (SixSectionData.terms 77) 2
  decide +kernel

private theorem check78_0 : Checked 78 0 := by
  change CheckedAt ![0, 3, 7, 8, 9, 10] (SixSectionData.terms 78) 0
  decide +kernel

private theorem check78_1 : Checked 78 1 := by
  change CheckedAt ![0, 3, 7, 8, 9, 10] (SixSectionData.terms 78) 1
  decide +kernel

private theorem check78_2 : Checked 78 2 := by
  change CheckedAt ![0, 3, 7, 8, 9, 10] (SixSectionData.terms 78) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 5) (i : Fin 3) : Checked ⟨j.val + 74, by omega⟩ i := by
  fin_cases j <;> fin_cases i
  · exact check74_0
  · exact check74_1
  · exact check74_2
  · exact check75_0
  · exact check75_1
  · exact check75_2
  · exact check76_0
  · exact check76_1
  · exact check76_2
  · exact check77_0
  · exact check77_1
  · exact check77_2
  · exact check78_0
  · exact check78_1
  · exact check78_2

end OMA.MDO4.SixKroneckerBatch74
