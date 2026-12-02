import MDO4.SixRow96PackedReuse

/-! Individual degree and coefficient-height tests for the section 96 charts. -/
namespace OMA.MDO4.SixRow96Bounds

open SixRow96ChartsData (box bits)
open SixRow96Packed (expression)
open SixRow96PackedReuse (checkedBounds)

private abbrev Good (c k : Fin 5) := SectionExpression.checkBounds (box c) (bits c) (expression c k) = true

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem bound00 : Good 0 0 := by decide +kernel
private theorem bound01 : Good 0 1 := by decide +kernel
private theorem bound02 : Good 0 2 := by decide +kernel
private theorem bound03 : Good 0 3 := by decide +kernel
private theorem bound04 : Good 0 4 := by decide +kernel

private theorem chart0 (k : Fin 5) : Good 0 k := by
  fin_cases k
  · exact bound00
  · exact bound01
  · exact bound02
  · exact bound03
  · exact bound04

private theorem bound10 : Good 1 0 := by decide +kernel
private theorem bound11 : Good 1 1 := by decide +kernel
private theorem bound12 : Good 1 2 := by decide +kernel
private theorem bound13 : Good 1 3 := by decide +kernel
private theorem bound14 : Good 1 4 := by decide +kernel

private theorem chart1 (k : Fin 5) : Good 1 k := by
  fin_cases k
  · exact bound10
  · exact bound11
  · exact bound12
  · exact bound13
  · exact bound14

private theorem bound20 : Good 2 0 := by decide +kernel
private theorem bound21 : Good 2 1 := by decide +kernel
private theorem bound22 : Good 2 2 := by decide +kernel
private theorem bound23 : Good 2 3 := by decide +kernel
private theorem bound24 : Good 2 4 := by decide +kernel

private theorem chart2 (k : Fin 5) : Good 2 k := by
  fin_cases k
  · exact bound20
  · exact bound21
  · exact bound22
  · exact bound23
  · exact bound24

private theorem bound30 : Good 3 0 := by decide +kernel
private theorem bound31 : Good 3 1 := by decide +kernel
private theorem bound32 : Good 3 2 := by decide +kernel
private theorem bound33 : Good 3 3 := by decide +kernel
private theorem bound34 : Good 3 4 := by decide +kernel

private theorem chart3 (k : Fin 5) : Good 3 k := by
  fin_cases k
  · exact bound30
  · exact bound31
  · exact bound32
  · exact bound33
  · exact bound34

private theorem bound40 : Good 4 0 := by decide +kernel
private theorem bound41 : Good 4 1 := by decide +kernel
private theorem bound42 : Good 4 2 := by decide +kernel
private theorem bound43 : Good 4 3 := by decide +kernel
private theorem bound44 : Good 4 4 := by decide +kernel

private theorem chart4 (k : Fin 5) : Good 4 k := by
  fin_cases k
  · exact bound40
  · exact bound41
  · exact bound42
  · exact bound43
  · exact bound44

/-- Individual tests imply the metadata check without repeating polynomial reduction. -/
theorem checked (c : Fin 5) : checkedBounds c = true := by
  apply List.all_eq_true.mpr
  intro k _
  show Good c k
  fin_cases c
  · exact chart0 k
  · exact chart1 k
  · exact chart2 k
  · exact chart3 k
  · exact chart4 k

end OMA.MDO4.SixRow96Bounds
