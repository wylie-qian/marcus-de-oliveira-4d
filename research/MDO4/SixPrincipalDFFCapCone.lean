import MDO4.SixPrincipalDFFCapCosts

/-! Strict positivity from the anchored cone comparisons for section 4. -/
namespace OMA.MDO4.SixPrincipalDFFCapCone

open scoped Matrix
open SectionExpression (Expr)
open SectionPolynomial (Term value)
open LaurentSection (Represents scalarProduct)
open SixPrincipalDFFCapParameters (Costs pivotFirst enlarged)
open SixPrincipalDFFCapChart (chart clearing clearing_pos)
open SixPrincipalDFFCapData (quotient boundaryFour boundaryThree)
open SixPrincipalDFFCapCosts (four_anchor_pos three_anchor_pos costExpr cost_nonneg)
open FiveChamberCertificate (constant coordinate sub sub_value constant_value)
open FiveChamberCoordinates (power power_value)

def targetScale (small : Bool) : Fin 8 → ℕ := clearing (if small then 1 else 0) 7

private def fourScale (small : Bool) : Fin 8 → ℕ := clearing (if small then 2 else 0) 0

private def fourExpr (small : Bool) : Expr 6 :=
  LaurentSection.cleared (chart small true) (fourScale small) boundaryFour

private def anchor (small : Bool) : Expr 6 :=
  if small then LaurentSection.cleared (chart true false) (targetScale true) boundaryThree else fourExpr false

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem checked_bounds :
    (∀ small, quotient.all (fun t => decide (LaurentSection.termBound (chart small false) (targetScale small) t)) = true) ∧
    (∀ small, boundaryFour.all (fun t => decide (LaurentSection.termBound (chart small true) (fourScale small) t)) = true) ∧
    boundaryThree.all (fun t => decide (LaurentSection.termBound (chart true false) (targetScale true) t)) = true := by
  refine ⟨?_,?_,?_⟩
  · intro s; cases s <;> decide +kernel
  · intro s; cases s <;> decide +kernel
  · decide +kernel

private theorem four_pos (small : Bool) {x p z : Fin 6 → ℝ} (h : Costs x p)
    (hz : ∀ i, 0 ≤ z i) (hp : Represents (chart small true) p z) : 0 < (fourExpr small).value z := by
  have hb : ∀ t ∈ boundaryFour, LaurentSection.termBound (chart small true) (fourScale small) t := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using checked_bounds.2.1 small
  rw [fourExpr,LaurentSection.cleared_value _ _ _ _ _ hp hb]
  exact mul_pos (clearing_pos small true (if small then 2 else 0) 0 z hz) (four_anchor_pos h)

private theorem anchor_pos (small : Bool) {x p z : Fin 6 → ℝ} (h : Costs x p)
    (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, 0 ≤ z i)
    (hOrig : Represents (chart small false) (pivotFirst x) z)
    (hProj : Represents (chart small true) p z) : 0 < (anchor small).value z := by
  cases small
  · exact four_pos false h hz hProj
  · have hb : ∀ t ∈ boundaryThree, LaurentSection.termBound (chart true false) (targetScale true) t := by
      simpa only [List.all_eq_true,decide_eq_true_eq] using checked_bounds.2.2
    change 0 < (LaurentSection.cleared (chart true false) (targetScale true) boundaryThree).value z
    rw [LaurentSection.cleared_value _ _ _ _ _ hOrig hb]
    exact mul_pos (clearing_pos true false 1 7 z hz) (three_anchor_pos h hx)

private def entry (i : Fin 7) : Expr 6 := if h : i.val < 6 then coordinate ⟨i.val,h⟩ else constant 1

private def difference (small shifted : Bool) (i j : Fin 7) : Expr 6 :=
  let r := Expr.add (constant 1) (coordinate 0)
  if shifted && decide (i = 0) then
    if small then sub (coordinate 0) (.mul r (entry j)) else sub r (entry j)
  else sub (entry i) (entry j)

/-- The generators use projected costs, a four-axis anchor, or squares of differences. -/
inductive Generator
  | cost (i : Fin 13)
  | four
  | square (shifted : Bool) (i j : Fin 7)
  | mul (g h : Generator)

def expression (small : Bool) : Generator → Expr 6
  | .cost i => costExpr small i
  | .four => fourExpr small
  | .square shifted i j => power (difference small shifted i j) 2
  | .mul a b => .mul (expression small a) (expression small b)

private theorem generator_nonneg (small : Bool) {x p z : Fin 6 → ℝ} (h : Costs x p)
    (hz : ∀ i, 0 ≤ z i) (hp : Represents (chart small true) p z) (g : Generator) :
    0 ≤ (expression small g).value z := by
  induction g with
  | cost i => exact cost_nonneg small h hz hp i
  | four => exact (four_pos small h hz hp).le
  | square shifted i j =>
    rw [expression,power_value]
    exact sq_nonneg _
  | mul _ _ ha hb => exact mul_nonneg ha hb

structure Certificate (k : ℕ) where
  multiplier : ℕ
  anchorMultiplier : ℕ
  radix : ℕ
  generators : Fin k → Generator
  weights : List (Fin k × List ℕ)

variable {k : ℕ}

private def weighted (small : Bool) (c : Certificate k) : List (Fin k × List ℕ) → Expr 6
  | [] => constant 0
  | (i, ws) :: tail => .add (.mul (.table (ProjectiveSection.natTable c.radix ws))
      (expression small (c.generators i))) (weighted small c tail)

def residue (small : Bool) (c : Certificate k) : Expr 6 :=
  sub (.mul (constant c.multiplier) (LaurentSection.cleared (chart small false) (targetScale small) quotient))
    (.add (.mul (constant c.anchorMultiplier) (anchor small)) (weighted small c c.weights))

private theorem weighted_nonneg (small : Bool) (c : Certificate k) {x p z : Fin 6 → ℝ} (h : Costs x p)
    (hz : ∀ i, 0 ≤ z i) (hp : Represents (chart small true) p z) (l : List (Fin k × List ℕ)) :
    0 ≤ (weighted small c l).value z := by
  induction l with
  | nil => simp [weighted]
  | cons pair l ih =>
    obtain ⟨i,ws⟩ := pair
    exact add_nonneg (mul_nonneg (SectionPolynomial.value_nonneg z hz _
      (ProjectiveSection.natTable_nonneg c.radix ws)) (generator_nonneg small h hz hp (c.generators i))) ih

/-- The finite sign check implies the strict sign in the selected region. -/
theorem positive (small : Bool) (c : Certificate k) (box : Fin 6 → ℕ) (w : ℕ)
    (hm : 0 < c.multiplier) (ha : 0 < c.anchorMultiplier)
    (checked : SectionExpression.checkNonnegativeAt box w (residue small c) = true)
    (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : SixPrincipalDFFCapParameters.Budget U x) (hregion : if small then x 2 < 1 else 1 ≤ x 2) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (SixSectionData.terms 4)) := by
  obtain ⟨hu,h⟩ := SixPrincipalDFFCapParameters.projected_costs U x hx hc
  obtain ⟨z,hz,hOrig,hProj⟩ := SixPrincipalDFFCapChart.exists_chart small x hx hu hregion
  have hb : ∀ t ∈ quotient, LaurentSection.termBound (chart small false) (targetScale small) t := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using checked_bounds.1 small
  have he := LaurentSection.cleared_value _ _ _ _ _ hOrig hb
  have hs := SectionExpression.nonneg_of_checkNonnegativeAt _ _ _ checked z hz
  have hsC : 0 < scalarProduct (chart small false) z (targetScale small) :=
    clearing_pos small false (if small then 1 else 0) 7 z hz
  have hW := weighted_nonneg small c h hz hProj c.weights
  have hm' : 0 < (c.multiplier : ℝ) := by exact_mod_cast hm
  have ha' : 0 < (c.anchorMultiplier : ℝ) := by exact_mod_cast ha
  have hA := mul_pos ha' (anchor_pos small h hx hz hOrig hProj)
  simp only [residue,sub_value,Expr.value,constant_value,Int.cast_natCast,he] at hs
  have hpos : 0 < value (pivotFirst x) quotient := (mul_pos_iff_of_pos_left hsC).1
    ((mul_pos_iff_of_pos_left hm').1 (by linarith only [hs,hW,hA]))
  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial,SixPrincipalDFFCapCosts.quotient_value]
  exact mul_pos (by have := hx 5; positivity) hpos

end OMA.MDO4.SixPrincipalDFFCapCone
