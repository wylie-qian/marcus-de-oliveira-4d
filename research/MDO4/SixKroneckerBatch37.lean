import MDO4.SixKroneckerKernel

/-! Integer certificates for residual six-axis supports 37 through 41. -/

namespace OMA.MDO4.SixKroneckerBatch37

open SixKroneckerKernel

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check37_0 : Checked 37 0 := by
  change CheckedAt ![0, 1, 3, 8, 9, 10] (SixSectionData.terms 37) 0
  decide +kernel

private theorem check37_1 : Checked 37 1 := by
  change CheckedAt ![0, 1, 3, 8, 9, 10] (SixSectionData.terms 37) 1
  decide +kernel

private theorem check37_2 : Checked 37 2 := by
  change CheckedAt ![0, 1, 3, 8, 9, 10] (SixSectionData.terms 37) 2
  decide +kernel

private theorem check38_0 : Checked 38 0 := by
  change CheckedAt ![0, 1, 3, 8, 9, 11] (SixSectionData.terms 38) 0
  decide +kernel

private theorem check38_1 : Checked 38 1 := by
  change CheckedAt ![0, 1, 3, 8, 9, 11] (SixSectionData.terms 38) 1
  decide +kernel

private theorem check38_2 : Checked 38 2 := by
  change CheckedAt ![0, 1, 3, 8, 9, 11] (SixSectionData.terms 38) 2
  decide +kernel

private theorem check39_0 : Checked 39 0 := by
  change CheckedAt ![0, 1, 3, 8, 9, 12] (SixSectionData.terms 39) 0
  decide +kernel

private theorem check39_1 : Checked 39 1 := by
  change CheckedAt ![0, 1, 3, 8, 9, 12] (SixSectionData.terms 39) 1
  decide +kernel

private theorem check39_2 : Checked 39 2 := by
  change CheckedAt ![0, 1, 3, 8, 9, 12] (SixSectionData.terms 39) 2
  decide +kernel

private theorem check40_0 : Checked 40 0 := by
  change CheckedAt ![0, 1, 3, 8, 10, 12] (SixSectionData.terms 40) 0
  decide +kernel

private theorem check40_1 : Checked 40 1 := by
  change CheckedAt ![0, 1, 3, 8, 10, 12] (SixSectionData.terms 40) 1
  decide +kernel

private theorem check40_2 : Checked 40 2 := by
  change CheckedAt ![0, 1, 3, 8, 10, 12] (SixSectionData.terms 40) 2
  decide +kernel

private theorem check41_0 : Checked 41 0 := by
  change CheckedAt ![0, 1, 3, 9, 10, 11] (SixSectionData.terms 41) 0
  decide +kernel

private theorem check41_1 : Checked 41 1 := by
  change CheckedAt ![0, 1, 3, 9, 10, 11] (SixSectionData.terms 41) 1
  decide +kernel

private theorem check41_2 : Checked 41 2 := by
  change CheckedAt ![0, 1, 3, 9, 10, 11] (SixSectionData.terms 41) 2
  decide +kernel

/-- The checked range at all three integer bases. -/
theorem checked (j : Fin 5) (i : Fin 3) : Checked ⟨j.val + 37, by omega⟩ i := by
  fin_cases j <;> fin_cases i
  · exact check37_0
  · exact check37_1
  · exact check37_2
  · exact check38_0
  · exact check38_1
  · exact check38_2
  · exact check39_0
  · exact check39_1
  · exact check39_2
  · exact check40_0
  · exact check40_1
  · exact check40_2
  · exact check41_0
  · exact check41_1
  · exact check41_2

end OMA.MDO4.SixKroneckerBatch37
