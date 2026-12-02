import MDO4.SixFaceFirst
import MDO4.SixFaceSecond
import MDO4.SixFaceThird
import MDO4.SixFaceFourth
import MDO4.SixFaceFifth
import MDO4.SixFaceSixth

/-! The twenty-one positive six-axis factorizations supported on proper faces. -/
namespace OMA.MDO4.SixFaceBudget

open SectionFactorBudget (PositiveOnBudget)

private def row : Fin 21 → Fin 103 := ![3, 15, 27, 48, 56, 67, 90, 93, 99, 13, 20, 25, 47, 49, 51, 52, 66, 73, 74, 89, 92]

def cases : Finset (Fin 103) := Finset.univ.image row

theorem cases_card : cases.card = 21 := by decide +kernel

theorem evaluate_pos (j : Fin 103) (hj : j ∈ cases) :
    PositiveOnBudget (SixSectionData.axes j) (SixSectionData.terms j) := by
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
  fin_cases t
  · exact SixFaceFirst.Row0.evaluate_pos
  · exact SixFaceFirst.Row1.evaluate_pos
  · exact SixFaceFirst.Row2.evaluate_pos
  · exact SixFaceFirst.Row3.evaluate_pos
  · exact SixFaceSecond.Row4.evaluate_pos
  · exact SixFaceSecond.Row5.evaluate_pos
  · exact SixFaceSecond.Row6.evaluate_pos
  · exact SixFaceSecond.Row7.evaluate_pos
  · exact SixFaceThird.Row8.evaluate_pos
  · exact SixFaceThird.Row9.evaluate_pos
  · exact SixFaceThird.Row10.evaluate_pos
  · exact SixFaceThird.Row11.evaluate_pos
  · exact SixFaceFourth.Row12.evaluate_pos
  · exact SixFaceFourth.Row13.evaluate_pos
  · exact SixFaceFourth.Row14.evaluate_pos
  · exact SixFaceFourth.Row15.evaluate_pos
  · exact SixFaceFifth.Row16.evaluate_pos
  · exact SixFaceFifth.Row17.evaluate_pos
  · exact SixFaceFifth.Row18.evaluate_pos
  · exact SixFaceFifth.Row19.evaluate_pos
  · exact SixFaceSixth.Row20.evaluate_pos

end OMA.MDO4.SixFaceBudget
