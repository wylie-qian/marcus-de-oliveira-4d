import MDO4.FiveSubfaceFirst
import MDO4.FiveSubfaceSecond
import MDO4.FiveSubfaceThird
import MDO4.FiveSubfaceFourth

/-! Fourteen residual five-axis budgets with positive proper-face decompositions. -/
namespace OMA.MDO4.FiveSubfaceBudget

open SectionFactorBudget (PositiveOnBudget)

private def row : Fin 14 → Fin 73 := ![0, 1, 2, 4, 12, 23, 26, 30, 52, 59, 62, 67, 68, 70]

def cases : Finset (Fin 73) := Finset.univ.image row

theorem cases_card : cases.card = 14 := by decide +kernel

theorem evaluate_pos (j : Fin 73) (hj : j ∈ cases) :
    PositiveOnBudget (FiveSectionData.axes j) (FiveSectionData.terms j) := by
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
  fin_cases t
  · exact FiveSubfaceFirst.Row0.evaluate_pos
  · exact FiveSubfaceFirst.Row1.evaluate_pos
  · exact FiveSubfaceFirst.Row2.evaluate_pos
  · exact FiveSubfaceFirst.Row3.evaluate_pos
  · exact FiveSubfaceSecond.Row4.evaluate_pos
  · exact FiveSubfaceSecond.Row5.evaluate_pos
  · exact FiveSubfaceSecond.Row6.evaluate_pos
  · exact FiveSubfaceSecond.Row7.evaluate_pos
  · exact FiveSubfaceThird.Row8.evaluate_pos
  · exact FiveSubfaceThird.Row9.evaluate_pos
  · exact FiveSubfaceThird.Row10.evaluate_pos
  · exact FiveSubfaceThird.Row11.evaluate_pos
  · exact FiveSubfaceFourth.Row12.evaluate_pos
  · exact FiveSubfaceFourth.Row13.evaluate_pos

end OMA.MDO4.FiveSubfaceBudget
