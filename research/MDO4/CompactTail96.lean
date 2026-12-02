import MDO4.CompactTail96Bounds
import MDO4.SixRow96Budget
import MDO4.SixRow96Signs

/-! The section 96 budget from the common chart envelopes and the checked signs. -/
namespace OMA.MDO4.CompactTail96

open SixRow96Signs (signs0 signs1 signs2 signs3 signs4)

set_option maxRecDepth 9000 in
private theorem charts_checked : SixRow96Scalar.ChartLower := by
  intro c k x z hz h
  fin_cases c
  · exact SixRow96Packed.lower_bound 0 k
      (SixRow96PackedReuse.checked 0 k (CompactTail96Bounds.checked 0) signs0) x z hz h
  · exact SixRow96Packed.lower_bound 1 k
      (SixRow96PackedReuse.checked 1 k (CompactTail96Bounds.checked 1) signs1) x z hz h
  · exact SixRow96Packed.lower_bound 2 k
      (SixRow96PackedReuse.checked 2 k (CompactTail96Bounds.checked 2) signs2) x z hz h
  · exact SixRow96Packed.lower_bound_of_sign 3 k x z
      (SixRow96PackedReuse.sliced_nonneg 3 k (CompactTail96Bounds.checked 3) signs3 z hz) h
  · exact SixRow96Packed.lower_bound_of_sign 4 k x z
      (SixRow96PackedReuse.sliced_nonneg 4 k (CompactTail96Bounds.checked 4) signs4 z hz) h

/-- The six-axis row 96 budget with one common envelope per chart. -/
theorem budgetOn : BudgetSymmetry.BudgetOn ({3,4,5,8,9,11} : Finset (Fin 13)) :=
  SixRow96Budget.budgetOn_of_checked charts_checked

end OMA.MDO4.CompactTail96
