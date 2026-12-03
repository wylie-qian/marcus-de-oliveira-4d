import MDO4.ThreeAxisPositivity
import MDO4.TripleSectionData
import MDO4.SectionBudget
import MDO4.SectionFactorBudget

/-! Only the three-axis sections used in these budgets. -/
namespace OMA.MDO4.PrincipalMiddleTripleSigns

open scoped BigOperators Matrix
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open SectionPolynomial (value)
open SectionFactorBudget (PositiveOnBudget)
open ThreeAxisPositivity (mixedAxes mixedPolynomial mixedPolynomial_pos)

private theorem powers_literal (a b c : ℕ) :
    let p : Fin 3 → ℕ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.elim0 : Fin 0 → ℕ)))
    p 0 = a ∧ p 1 = b ∧ p 2 = c := ⟨rfl,rfl,rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
private theorem value8 (u : Fin 3 → ℝ) :
    4 * value u (TripleSectionData.terms 8) = mixedPolynomial 5 (u 0) (u 1) (u 2) := by
  let x := u 0
  let y := u 1
  let z := u 2
  change 4 * value u (TripleSectionData.terms 8) = 4*(1+y)*(1+y+z)*(x*x*z-x*y*z+x*y+x*z+x+y+z+1)
  conv_lhs =>
    arg 2
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_three, powers_literal, x, y, z]
  ring

theorem row8_pos : PositiveOnBudget (TripleSectionData.axes 8) (TripleSectionData.terms 8) := by
  intro U x hx hc
  rw [Fin.sum_univ_three] at hc
  have h : x 0*ordinaryCost (weight U) (mixedAxes 5 0) +
      x 1*ordinaryCost (weight U) (mixedAxes 5 1) +
      x 2*ordinaryCost (weight U) (mixedAxes 5 2) < -expectation (weight U) exceptional := hc
  have hp := mixedPolynomial_pos U 5 (x 0) (x 1) (x 2) (hx 0) (hx 1) (hx 2) h
  rw [← value8] at hp
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  linarith only [hp]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
private theorem value13 (u : Fin 3 → ℝ) :
    4 * value u (TripleSectionData.terms 13) = mixedPolynomial 6 (u 0) (u 1) (u 2) := by
  let x := u 0
  let y := u 1
  let z := u 2
  change 4 * value u (TripleSectionData.terms 13) = 4*(1+y)*(1+z)*((x*x+x+1)*(y+z)+x+1-(2*x*x-x-1)*y*z)
  conv_lhs =>
    arg 2
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_three, powers_literal, x, y, z]
  ring

theorem row13_pos : PositiveOnBudget (TripleSectionData.axes 13) (TripleSectionData.terms 13) := by
  intro U x hx hc
  rw [Fin.sum_univ_three] at hc
  have h : x 0*ordinaryCost (weight U) (mixedAxes 6 0) +
      x 1*ordinaryCost (weight U) (mixedAxes 6 1) +
      x 2*ordinaryCost (weight U) (mixedAxes 6 2) < -expectation (weight U) exceptional := hc
  have hp := mixedPolynomial_pos U 6 (x 0) (x 1) (x 2) (hx 0) (hx 1) (hx 2) h
  rw [← value13] at hp
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  linarith only [hp]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
private theorem value15 (u : Fin 3 → ℝ) :
    4 * value u (TripleSectionData.terms 15) = mixedPolynomial 4 (u 0) (u 1) (u 2) := by
  let x := u 0
  let y := u 1
  let z := u 2
  change 4 * value u (TripleSectionData.terms 15) = 4*(1+x)*(1+y)*(x*y+x+y+z+1)*(x*y+x+y+z+1-x*y*z)
  conv_lhs =>
    arg 2
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_three, powers_literal, x, y, z]
  ring

theorem row15_pos : PositiveOnBudget (TripleSectionData.axes 15) (TripleSectionData.terms 15) := by
  intro U x hx hc
  rw [Fin.sum_univ_three] at hc
  have h : x 0*ordinaryCost (weight U) (mixedAxes 4 0) +
      x 1*ordinaryCost (weight U) (mixedAxes 4 1) +
      x 2*ordinaryCost (weight U) (mixedAxes 4 2) < -expectation (weight U) exceptional := hc
  have hp := mixedPolynomial_pos U 4 (x 0) (x 1) (x 2) (hx 0) (hx 1) (hx 2) h
  rw [← value15] at hp
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  linarith only [hp]

end OMA.MDO4.PrincipalMiddleTripleSigns
