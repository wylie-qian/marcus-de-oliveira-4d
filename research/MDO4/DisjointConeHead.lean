import MDO4.DisjointProjection
import MDO4.CompactFiveReuse1

/-! The positive constant coefficient shared by both principal compressions. -/
namespace OMA.MDO4.DisjointConeHead

open SectionExpression (Expr)
open SectionPolynomial (Term value)

def head : List (Term 5) := (FiveSectionData.terms 43).map fun t =>
  ⟨t.coefficient,fun i => t.powers i + if i = 0 then 2 else 0⟩

set_option maxRecDepth 24000 in
private theorem checked : SectionExpression.check 5 (.table head)
    (.mul (FiveChamberCoordinates.power (FiveChamberCertificate.coordinate 0) 2) (.table (FiveSectionData.terms 43))) = true := by
  decide +kernel

theorem positive (U : SpectralOrbit.Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i) (ha : 0 < x 0)
    (h : DisjointProjection.Budget U x) : 0 < value x head := by
  have H := CompactFiveReuse1.row43_pos U x hx h
  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial] at H
  have he := SectionExpression.value_eq_of_check 5 _ _ checked x
  change 0 < (Expr.table head).value x
  rw [he]
  simp only [Expr.value,FiveChamberCoordinates.power_value,FiveChamberCertificate.coordinate_value]
  exact mul_pos (pow_pos ha _) H

end OMA.MDO4.DisjointConeHead
