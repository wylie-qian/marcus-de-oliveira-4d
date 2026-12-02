import MDO4.SixPrincipalSingletonCcfProjected

/-! Kernel checks for one principal and high-product CCF chart. -/
namespace OMA.MDO4.SixPrincipalSingletonCcfHigh2

open SixPrincipalSingletonCcfProjected (metadata check nonneg)
open SixPrincipalSingletonCcfInterpolation (chartType)
open SixPrincipalSingletonCcfSlices (increment)

set_option Elab.async false
set_option maxRecDepth 96000
set_option maxHeartbeats 0

private theorem readyFalse : metadata 2 false false = true := by
  decide +kernel

private theorem checkedFalse0 : check 2 false false 0 = true := by
  decide +kernel

private theorem checkedFalse1 : check 2 false false 1 = true := by
  decide +kernel

private theorem checkedFalse2 : check 2 false false 2 = true := by
  decide +kernel

private theorem checkedFalse3 : check 2 false false 3 = true := by
  decide +kernel

private theorem checkedFalse4 : check 2 false false 4 = true := by
  decide +kernel

private theorem checkedFalse5 : check 2 false false 5 = true := by
  decide +kernel

private theorem checkedFalse (j : Fin 6) : check 2 false false j = true := by
  fin_cases j
  · exact checkedFalse0
  · exact checkedFalse1
  · exact checkedFalse2
  · exact checkedFalse3
  · exact checkedFalse4
  · exact checkedFalse5

private theorem readyTrue : metadata 2 false true = true := by
  decide +kernel

private theorem checkedTrue0 : check 2 false true 0 = true := by
  decide +kernel

private theorem checkedTrue1 : check 2 false true 1 = true := by
  decide +kernel

private theorem checkedTrue2 : check 2 false true 2 = true := by
  decide +kernel

private theorem checkedTrue3 : check 2 false true 3 = true := by
  decide +kernel

private theorem checkedTrue4 : check 2 false true 4 = true := by
  decide +kernel

private theorem checkedTrue5 : check 2 false true 5 = true := by
  decide +kernel

private theorem checkedTrue (j : Fin 6) : check 2 false true j = true := by
  fin_cases j
  · exact checkedTrue0
  · exact checkedTrue1
  · exact checkedTrue2
  · exact checkedTrue3
  · exact checkedTrue4
  · exact checkedTrue5

theorem nonneg_increment (k : Bool) (z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i) :
    0 ≤ (increment 2 (chartType false) k).value z := by
  cases k
  · exact nonneg 2 false false readyFalse checkedFalse z hz
  · exact nonneg 2 false true readyTrue checkedTrue z hz

end OMA.MDO4.SixPrincipalSingletonCcfHigh2
