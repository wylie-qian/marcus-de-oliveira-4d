import MDO4.TwoPrincipalTriangleDCFData

/-! Each reciprocal chart has three coefficients in the unbounded crossed coordinate. -/

namespace OMA.MDO4.TwoPrincipalTriangleDCFData

set_option maxRecDepth 120000
set_option maxHeartbeats 200000000
set_option Elab.async false

private theorem tested0 (i : Fin 3) : Tested 0 i := by fin_cases i <;> unfold Tested <;> decide +kernel
private theorem tested1 (i : Fin 3) : Tested 1 i := by fin_cases i <;> unfold Tested <;> decide +kernel
private theorem tested2 (i : Fin 3) : Tested 2 i := by fin_cases i <;> unfold Tested <;> decide +kernel
private theorem tested3 (i : Fin 3) : Tested 3 i := by fin_cases i <;> unfold Tested <;> decide +kernel
private theorem tested4 (i : Fin 3) : Tested 4 i := by fin_cases i <;> unfold Tested <;> decide +kernel
private theorem tested5 (i : Fin 3) : Tested 5 i := by fin_cases i <;> unfold Tested <;> decide +kernel

theorem tested (j : Fin 6) (i : Fin 3) : Tested j i := by
  fin_cases j
  · exact tested0 i
  · exact tested1 i
  · exact tested2 i
  · exact tested3 i
  · exact tested4 i
  · exact tested5 i

end OMA.MDO4.TwoPrincipalTriangleDCFData
