import MDO4.SixRow96PackedReuse

/-! Exact signs for the five sets of section 96 chart coefficients. -/
namespace OMA.MDO4.SixRow96Signs

open SixRow96PackedReuse (checkedSigns checkedSlices)

set_option maxRecDepth 70000
set_option maxHeartbeats 0
set_option Elab.async false

theorem signs0 : checkedSigns 0 = true := by decide +kernel
theorem signs1 : checkedSigns 1 = true := by decide +kernel
theorem signs2 : checkedSigns 2 = true := by decide +kernel
theorem signs3 : checkedSlices 3 = true := by decide +kernel
theorem signs4 : checkedSlices 4 = true := by decide +kernel

end OMA.MDO4.SixRow96Signs
