import MDO4.SixPrincipalSingletonCcfSlices

/-! Packed signs for CCF chart type 0 on each of the four principal charts. -/

namespace OMA.MDO4.SixPrincipalSingletonCcfCheckLow

open SixPrincipalSingletonCcfSlices (sliceCheck)

set_option Elab.async false
set_option maxRecDepth 96000
set_option maxHeartbeats 0

private theorem check0false : sliceCheck 0 0 false = true := by
  decide +kernel

private theorem check0true : sliceCheck 0 0 true = true := by
  decide +kernel

private theorem check1false : sliceCheck 1 0 false = true := by
  decide +kernel

private theorem check1true : sliceCheck 1 0 true = true := by
  decide +kernel

private theorem check2false : sliceCheck 2 0 false = true := by
  decide +kernel

private theorem check2true : sliceCheck 2 0 true = true := by
  decide +kernel

private theorem check3false : sliceCheck 3 0 false = true := by
  decide +kernel

private theorem check3true : sliceCheck 3 0 true = true := by
  decide +kernel

theorem checked (p : Fin 4) (k : Bool) : sliceCheck p 0 k = true := by
  fin_cases p <;> cases k
  · exact check0false
  · exact check0true
  · exact check1false
  · exact check1true
  · exact check2false
  · exact check2true
  · exact check3false
  · exact check3true

end OMA.MDO4.SixPrincipalSingletonCcfCheckLow
