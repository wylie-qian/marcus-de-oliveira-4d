import MDO4.SixChamberTriangleDomain
import MDO4.SixChamberMergedCosts
import MDO4.SixSectionData

/-! The genuine unitary budget implies all three base constraints. -/

namespace OMA.MDO4.SixChamberTriangleCosts

open Matrix
open SixChamberTriangleDomain
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open FiveChamberCertificate (constant_value coordinate_value sub_value)
open SectionExpression (Expr)
open scoped BigOperators

private abbrev axes : Fin 6 ↪ Fin 13 := SixSectionData.axes 63

private def chosen : Fin 4 ↪ Fin 6 := ⟨![0,1,2,4],by decide +kernel⟩

private theorem chart_axes :
    ∀ i, ContactOrbitData.axis 0 (SixChamberMergedCosts.labels i) = axes (chosen i) := by decide +kernel

theorem admissible_of_unitary (U : Unitary4) (x : Coordinates) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    Admissible (x 0) (x 1) (x 2) (x 4) := by
  have hj := SixChamberMergedCosts.merged_nonneg U axes 0 chosen chart_axes x hx hcost
  have h₁ := SixChamberMergedCosts.shifted_pos U false axes 0 chosen chart_axes x hx hcost
  have h₂ := SixChamberMergedCosts.shifted_pos U true axes 0 chosen chart_axes x hx hcost
  constructor
  · simp only [SixChamberMergedCosts.merged,Expr.value,sub_value,coordinate_value] at hj
    exact hj
  · simp only [SixChamberMergedCosts.shifted,Expr.value,sub_value,coordinate_value,constant_value,Int.cast_one,
      Bool.false_eq_true,if_false] at h₁
    change 0 < (1+x 1)*(1+(x 2+x 0))+x 4*(1-x 1*(x 2+x 0)) at h₁
    unfold shifted
    linarith only [h₁]
  · simp only [SixChamberMergedCosts.shifted,Expr.value,sub_value,coordinate_value,constant_value,Int.cast_one] at h₂
    change 0 < (1+x 2)*(1+(x 1+x 0))+x 4*(1-x 2*(x 1+x 0)) at h₂
    unfold shifted
    linarith only [h₂]

end OMA.MDO4.SixChamberTriangleCosts
