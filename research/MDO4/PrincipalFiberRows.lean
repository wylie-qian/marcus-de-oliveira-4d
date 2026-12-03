import MDO4.PrincipalFiberSigns
import MDO4.SixSectionData

/-! Sections whose signs follow from the principal budget alone. -/
namespace OMA.MDO4.PrincipalFiberRows

open PrincipalFiberSigns (check two_pos three_pos twoBounds threeBounds)
open SectionFactorBudget (PositiveOnBudget)
open SixSectionData (axes terms)
open scoped Matrix

private def atEnd : Fin 3 ↪ Fin 6 := ⟨![5,1,2], by decide +kernel⟩
private def leadingThree : Fin 3 ↪ Fin 6 := ⟨Fin.castAdd 3, Fin.castAdd_injective 3 3⟩
private def leadingTwo : Fin 2 ↪ Fin 6 := ⟨Fin.castAdd 4, Fin.castAdd_injective 2 4⟩

set_option Elab.async false
set_option maxRecDepth 75000
set_option maxHeartbeats 350000000

private theorem checked0 (c : Fin 7) : check atEnd 24 (PrincipalCharts.three c) (threeBounds c) (terms 0) = true := by
  fin_cases c <;> decide +kernel

theorem row0_pos : PositiveOnBudget (axes 0) (terms 0) :=
  three_pos (axes 0) atEnd (by decide +kernel) 24 _ checked0

private theorem checked3 (c : Fin 7) : check leadingThree 24 (PrincipalCharts.three c) (threeBounds c) (terms 3) = true := by
  fin_cases c <;> decide +kernel

theorem row3_pos : PositiveOnBudget (axes 3) (terms 3) :=
  three_pos (axes 3) leadingThree (by decide +kernel) 24 _ checked3

private theorem checked7 (c : Fin 7) : check leadingThree 24 (PrincipalCharts.three c) (threeBounds c) (terms 7) = true := by
  fin_cases c <;> decide +kernel

theorem row7_pos : PositiveOnBudget (axes 7) (terms 7) :=
  three_pos (axes 7) leadingThree (by decide +kernel) 24 _ checked7

private theorem checked9 (c : Fin 7) : check leadingThree 24 (PrincipalCharts.three c) (threeBounds c) (terms 9) = true := by
  fin_cases c <;> decide +kernel

theorem row9_pos : PositiveOnBudget (axes 9) (terms 9) :=
  three_pos (axes 9) leadingThree (by decide +kernel) 24 _ checked9

private theorem checked40 (c : Fin 4) : check leadingTwo 16 (PrincipalCharts.two c) (twoBounds c) (terms 40) = true := by
  fin_cases c <;> decide +kernel

theorem row40_pos : PositiveOnBudget (axes 40) (terms 40) :=
  two_pos (axes 40) leadingTwo (by decide +kernel) 16 _ checked40

private theorem checked44 (c : Fin 4) : check leadingTwo 16 (PrincipalCharts.two c) (twoBounds c) (terms 44) = true := by
  fin_cases c <;> decide +kernel

theorem row44_pos : PositiveOnBudget (axes 44) (terms 44) :=
  two_pos (axes 44) leadingTwo (by decide +kernel) 16 _ checked44

end OMA.MDO4.PrincipalFiberRows
