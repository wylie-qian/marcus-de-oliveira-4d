import MDO4.SixKroneckerKernel

/-! Three kernel checks for the matching section of one singleton and five four-cycles. -/

namespace OMA.MDO4.MixedSingletonValues

open SixKroneckerKernel (Checked CheckedAt)

set_option maxRecDepth 96000
set_option maxHeartbeats 500000000
set_option Elab.async false

private theorem check0 : Checked 101 0 := by
  change CheckedAt ![3, 7, 8, 9, 10, 11] (SixSectionData.terms 101) 0
  decide +kernel

private theorem check1 : Checked 101 1 := by
  change CheckedAt ![3, 7, 8, 9, 10, 11] (SixSectionData.terms 101) 1
  decide +kernel

private theorem check2 : Checked 101 2 := by
  change CheckedAt ![3, 7, 8, 9, 10, 11] (SixSectionData.terms 101) 2
  decide +kernel

/-- Actual determinant checks for the mixed singleton section at all three bases. -/
theorem checked (i : Fin 3) : Checked 101 i := by
  fin_cases i
  · exact check0
  · exact check1
  · exact check2

end OMA.MDO4.MixedSingletonValues
