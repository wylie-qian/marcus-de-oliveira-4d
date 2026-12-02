import MDO4.CompactChamberCertificate
import MDO4.FiveChamberOrder
import MDO4.SixSectionData

/-! Section 76 with factored weights, shared section tables and a computed remainder. -/

namespace OMA.MDO4.CompactChamber76

open scoped Matrix
open SectionExpression (Expr)
open SectionEmbedding (liftTable)
open FiveChamberCertificate (constant coordinate constant_value coordinate_value)
open FiveChamberGenerators (dcf dcf_nonneg lift_pos)
open SectionFactorBudget (PositiveOnBudget)
open SixSectionData (axes terms)

private def firstCost : Fin 3 ↪ Fin 6 := ⟨![0, 1, 3], by decide +kernel⟩
private def secondCost : Fin 3 ↪ Fin 6 := ⟨![0, 2, 4], by decide +kernel⟩
private def face : Fin 5 → Fin 6 := ![0, 1, 2, 3, 4]

private def generators : Fin 3 → Expr 6 :=
  ![dcf firstCost, dcf secondCost, .table (liftTable face (FiveSectionData.terms 43))]

local instance : Add (Expr 6) := ⟨Expr.add⟩
local instance : Mul (Expr 6) := ⟨Expr.mul⟩

@[simp] private theorem add_value {R : Type*} [CommRing R] (p q : Expr 6) (x : Fin 6 → R) :
    (p + q).value x = p.value x + q.value x := rfl

@[simp] private theorem mul_value {R : Type*} [CommRing R] (p q : Expr 6) (x : Fin 6 → R) :
    (p * q).value x = p.value x * q.value x := rfl

private def weights : Fin 3 → Expr 6 :=
  let a := coordinate 0
  let b := coordinate 1
  let c := coordinate 2
  let d := coordinate 3
  let e := coordinate 4
  let f := coordinate 5
  let one := constant 1
  let common := a * d * e * f * (one + f)
  ![common * b * (one + c + e), common * c * (one + b + d), (one + f) * (one + f)]

private def box : Fin 6 → ℕ := ![2, 3, 3, 2, 2, 2]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 95000000 in
set_option Elab.async false in
private theorem residual_check :
    SectionExpression.checkNonnegativeAt box 13
      (CompactChamberCertificate.remainder (.table (terms 76)) (constant 1) weights generators 0) = true := by
  decide +kernel

private theorem weights_nonneg (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (i : Fin 3) :
    0 ≤ (weights i).value x := by
  have ha := hx 0
  have hb := hx 1
  have hc := hx 2
  have hd := hx 3
  have he := hx 4
  have hf := hx 5
  fin_cases i <;> simp only [weights, Matrix.cons_val_zero', Matrix.cons_val_succ', add_value,
    mul_value, coordinate_value, constant_value, Int.cast_one] <;> positivity

private theorem face_weight_pos (x : Fin 6 → ℝ) (hf : 0 ≤ x 5) : 0 < (weights 2).value x := by
  have hw : weights 2 = (constant 1 + coordinate 5) * (constant 1 + coordinate 5) := rfl
  rw [hw]
  simp only [mul_value, add_value, constant_value, coordinate_value, Int.cast_one]
  positivity

/-- The row 76 certificate uses only one lower-dimensional sign. -/
theorem row76_pos_of_face
    (h : PositiveOnBudget (FiveSectionData.axes 43) (FiveSectionData.terms 43)) :
    PositiveOnBudget (axes 76) (terms 76) := by
  intro U x hx hc
  have hfirst : 0 ≤ (generators 0).value x :=
    dcf_nonneg U (axes 76) 0 firstCost (by decide +kernel) x hx hc
  have hsecond : 0 ≤ (generators 1).value x :=
    dcf_nonneg U (axes 76) 16 secondCost (by decide +kernel) x hx hc
  have hface : 0 < (generators 2).value x :=
    lift_pos U 0 (FiveSectionData.axes 43) (axes 76) face (by decide +kernel) (by decide +kernel) _ h x hx hc
  have hg (i : Fin 3) : 0 ≤ (generators i).value x := by
    fin_cases i
    · exact hfirst
    · exact hsecond
    · exact hface.le
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact CompactChamberCertificate.factor_pos box 13 (.table (terms 76)) (constant 1)
    weights generators 0 residual_check x hx (by simp) (weights_nonneg x hx) hg (by decide)
    (Or.inr ⟨2, face_weight_pos x (hx 5), hface⟩)

/-- The ordinary closed-orthant sign for row 76 with no copied factor or remainder. -/
theorem row76_pos : PositiveOnBudget (axes 76) (terms 76) :=
  row76_pos_of_face (FiveChamberOrder.evaluate_pos 43 (by decide +kernel))

end OMA.MDO4.CompactChamber76
