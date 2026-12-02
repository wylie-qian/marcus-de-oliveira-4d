import MDO4.SharedSingletonMap19
import MDO4.SharedTailTables
import MDO4.LaurentHorner

/-! Eight exact signs of shared-singleton chart 19. -/
namespace OMA.MDO4.SharedSingletonSign19

open SharedSingletonMap19 (chart)
open SharedSingletonChart (checkSection powers)

set_option maxRecDepth 96000
set_option maxHeartbeats 0
set_option Elab.async false

private def clearing : Fin 8 → Fin 12 → ℕ := ![![0, 7, 6, 0, 0, 0, 0, 0, 3, 1, 1, 1], ![0, 8, 6, 0, 0, 0, 0, 0, 3, 2, 2, 2], ![0, 6, 5, 0, 0, 0, 0, 0, 3, 0, 0, 0], ![0, 7, 5, 0, 0, 0, 0, 0, 3, 1, 1, 1], ![0, 7, 5, 0, 0, 0, 0, 0, 3, 2, 2, 2], ![0, 6, 4, 0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 6, 4, 0, 0, 0, 0, 0, 2, 1, 1, 1], ![0, 6, 4, 0, 0, 0, 0, 0, 2, 2, 2, 2]]
private def box : Fin 8 → Fin 4 → ℕ := ![![18, 19, 19, 4], ![21, 23, 23, 5], ![14, 15, 15, 3], ![19, 19, 19, 4], ![21, 22, 22, 5], ![11, 12, 12, 2], ![15, 15, 15, 3], ![18, 18, 18, 4]]
private def width : Fin 8 → ℕ := ![61, 71, 47, 60, 69, 35, 47, 57]
private def q (k : Fin 8) := SharedTailTables.table .middle (powers k).1 (powers k).2
private def shape : Fin 8 → ℕ := ![13310854191082032252291848991940274203783045789047521769171717819492, 14845755540865413459058341850829232151290905167105883988995775902987639537174628132, 2460282920997514390679112132, 45753499925377175799954086999716420269831042255972, 13076917975355634620970678304626569804458579612565065308803639076, 534589333085336, 156350097365042824913236341348, 42973715750719002852899536891028426794788]
private def tree (k : Fin 8) := LaurentHorner.build chart (clearing k) (q k) (shape k)
private def test (k : Fin 8) := LaurentHorner.checkSign chart (clearing k) (q k) (tree k) (box k) (width k)

private theorem checked0 : test 0 = true := by
  simp only [test,LaurentHorner.checkSign,SectionExpression.checkNonnegativeAtWith,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem checked1 : test 1 = true := by
  simp only [test,LaurentHorner.checkSign,SectionExpression.checkNonnegativeAtWith,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem checked2 : test 2 = true := by
  simp only [test,LaurentHorner.checkSign,SectionExpression.checkNonnegativeAtWith,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem checked3 : test 3 = true := by
  simp only [test,LaurentHorner.checkSign,SectionExpression.checkNonnegativeAtWith,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem checked4 : test 4 = true := by
  simp only [test,LaurentHorner.checkSign,SectionExpression.checkNonnegativeAtWith,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem checked5 : test 5 = true := by
  simp only [test,LaurentHorner.checkSign,SectionExpression.checkNonnegativeAtWith,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem checked6 : test 6 = true := by
  simp only [test,LaurentHorner.checkSign,SectionExpression.checkNonnegativeAtWith,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem checked7 : test 7 = true := by
  simp only [test,LaurentHorner.checkSign,SectionExpression.checkNonnegativeAtWith,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem signs : SharedSingletonChart.Signs .bac .smallOne .middle := by
  intro x y z h hx k
  have ht : test k = true := by
    fin_cases k
    · exact checked0
    · exact checked1
    · exact checked2
    · exact checked3
    · exact checked4
    · exact checked5
    · exact checked6
    · exact checked7
  rw [← SharedTailTables.table_eq]
  exact LaurentHorner.nonneg chart (clearing k) (q k) (tree k) (box k) (width k) ht
    (SharedParameterSupport.joined_nonneg h) (SharedSingletonMap19.positive h) (SharedSingletonMap19.represents h hx)

end OMA.MDO4.SharedSingletonSign19
