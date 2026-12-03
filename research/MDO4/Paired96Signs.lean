import MDO4.Paired96Grouped
import MDO4.Paired96Comparison

/-! Four exact grouped coefficient tests and their consequence on real charts. -/
namespace OMA.MDO4.Paired96Signs

open Paired96ChartData (box bits chart clearing)
open Paired96Grouped (evaluate evaluate_eq)
open Paired96Polynomial (marginTerms)
open SectionExpression (checkBounds checkNonnegativeAtWith monotone_of_checkNonnegativeAtWith)

def check (c : Fin 4) : Bool := PackedSignCertificate.checkBox (box c) (bits c) (evaluate c)

set_option maxRecDepth 70000 in
set_option maxHeartbeats 210000000 in
private theorem signs0 : check 0 = true := by decide +kernel

set_option maxRecDepth 70000 in
set_option maxHeartbeats 210000000 in
private theorem signs1 : check 1 = true := by decide +kernel

set_option maxRecDepth 70000 in
set_option maxHeartbeats 210000000 in
private theorem signs2 : check 2 = true := by decide +kernel

set_option maxRecDepth 70000 in
set_option maxHeartbeats 210000000 in
private theorem signs3 : check 3 = true := by decide +kernel

theorem checks (c : Fin 4) : check c = true := by
  fin_cases c
  · exact signs0
  · exact signs1
  · exact signs2
  · exact signs3

theorem monotone (c : Fin 4) : Paired96Comparison.GaugeMonotone c := by
  intro x y hx hxy
  apply monotone_of_checkNonnegativeAtWith (box c) (bits c) _ (evaluate c) (evaluate_eq c) _ x y hx hxy
  have hb := Paired96Bounds.checkedBounds c
  simp only [checkBounds,Bool.and_eq_true] at hb
  simp only [checkNonnegativeAtWith,Bool.and_eq_true]
  exact ⟨hb.1,hb.2,checks c⟩

end OMA.MDO4.Paired96Signs
