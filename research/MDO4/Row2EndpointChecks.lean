import MDO4.Row2EndpointData

/-! Exact integer endpoint signs using the original section 2 term list. -/
namespace OMA.MDO4.Row2EndpointChecks

open Row2EndpointData (box chart checked clearing numerator terms)

private def metadata (j : Fin 4) (high : Bool) : Bool :=
  SectionExpression.checkBounds (box j high) (if high then 51 else 42) (numerator j high)

private def sign (j : Fin 4) (high : Bool) : Bool :=
  PackedSignCertificate.checkBox (box j high) (if high then 51 else 42)
    (LaurentFastValue.evaluate (chart j high) (clearing high) terms)

private theorem combined (j : Fin 4) (high : Bool) (hm : metadata j high = true)
    (hs : sign j high = true) : checked j high = true := by
  simp only [metadata,SectionExpression.checkBounds,Bool.and_eq_true] at hm
  simp only [checked,SectionExpression.checkNonnegativeAtWith,Bool.and_eq_true]
  exact ⟨hm.1,hm.2,hs⟩

section

set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option Elab.async false

private theorem largeMeta0 : metadata 0 false = true := by decide +kernel
private theorem largeMeta1 : metadata 1 false = true := by decide +kernel
private theorem largeMeta2 : metadata 2 false = true := by decide +kernel
private theorem largeMeta3 : metadata 3 false = true := by decide +kernel
private theorem highMeta0 : metadata 0 true = true := by decide +kernel
private theorem highMeta1 : metadata 1 true = true := by decide +kernel
private theorem highMeta2 : metadata 2 true = true := by decide +kernel
private theorem highMeta3 : metadata 3 true = true := by decide +kernel

private theorem largeSign0 : sign 0 false = true := by decide +kernel
private theorem largeSign1 : sign 1 false = true := by decide +kernel
private theorem largeSign2 : sign 2 false = true := by decide +kernel
private theorem largeSign3 : sign 3 false = true := by decide +kernel
private theorem highSign0 : sign 0 true = true := by decide +kernel
private theorem highSign1 : sign 1 true = true := by decide +kernel
private theorem highSign2 : sign 2 true = true := by decide +kernel
private theorem highSign3 : sign 3 true = true := by decide +kernel

end

theorem all_checked (j : Fin 4) (b : Bool) : checked j b = true := by
  cases b
  · fin_cases j
    · exact combined _ _ largeMeta0 largeSign0
    · exact combined _ _ largeMeta1 largeSign1
    · exact combined _ _ largeMeta2 largeSign2
    · exact combined _ _ largeMeta3 largeSign3
  · fin_cases j
    · exact combined _ _ highMeta0 highSign0
    · exact combined _ _ highMeta1 highSign1
    · exact combined _ _ highMeta2 highSign2
    · exact combined _ _ highMeta3 highSign3

end OMA.MDO4.Row2EndpointChecks
