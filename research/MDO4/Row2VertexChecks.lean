import MDO4.Row2Vertex

/-! Exact constant and vertex sign checks for the four small-principal charts. -/
namespace OMA.MDO4.Row2VertexChecks

open Row2Vertex (checked)

section

set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option Elab.async false

private theorem base0 : checked 0 false = true := by decide +kernel
private theorem base1 : checked 1 false = true := by decide +kernel
private theorem base2 : checked 2 false = true := by decide +kernel
private theorem base3 : checked 3 false = true := by decide +kernel
private theorem vertex0 : checked 0 true = true := by decide +kernel
private theorem vertex1 : checked 1 true = true := by decide +kernel
private theorem vertex2 : checked 2 true = true := by decide +kernel
private theorem vertex3 : checked 3 true = true := by decide +kernel

end

theorem all_checked (j : Fin 4) (b : Bool) : checked j b = true := by
  cases b
  · fin_cases j
    · exact base0
    · exact base1
    · exact base2
    · exact base3
  · fin_cases j
    · exact vertex0
    · exact vertex1
    · exact vertex2
    · exact vertex3

end OMA.MDO4.Row2VertexChecks
