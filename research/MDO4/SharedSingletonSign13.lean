import MDO4.SharedSingletonMap13
import MDO4.SharedTailTables
import MDO4.LaurentHorner

/-! Eight exact signs of shared-singleton chart 13. -/
namespace OMA.MDO4.SharedSingletonSign13

open SharedSingletonMap13 (chart)
open SharedSingletonChart (checkSection powers)

set_option maxRecDepth 96000
set_option maxHeartbeats 0
set_option Elab.async false

private def clearing : Fin 8 → Fin 13 → ℕ := ![![0, 7, 4, 0, 4, 0, 0, 0, 0, 3, 1, 1, 1], ![0, 8, 4, 0, 4, 0, 0, 0, 0, 3, 2, 2, 2], ![0, 6, 3, 0, 4, 0, 0, 0, 0, 3, 0, 0, 0], ![0, 7, 3, 0, 4, 0, 0, 0, 0, 3, 1, 1, 1], ![0, 7, 3, 0, 4, 0, 0, 0, 0, 3, 2, 2, 2], ![0, 6, 2, 0, 4, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 6, 2, 0, 4, 0, 0, 0, 0, 2, 1, 1, 1], ![0, 6, 2, 0, 4, 0, 0, 0, 0, 2, 2, 2, 2]]
private def box : Fin 8 → Fin 4 → ℕ := ![![14, 19, 19, 4], ![16, 23, 23, 5], ![12, 15, 15, 3], ![14, 19, 19, 4], ![15, 22, 22, 5], ![10, 12, 12, 2], ![11, 15, 15, 3], ![12, 18, 18, 4]]
private def width : Fin 8 → ℕ := ![85, 99, 68, 84, 96, 52, 67, 79]
private def q (k : Fin 8) := SharedTailTables.table .middle (powers k).1 (powers k).2
private def shape : Fin 8 → ℕ := ![13389838231511279441938040383432565333066206157955064454640139078756, 14514419679020211098060592482446794466786294847058743023198217643324498868909164324, 2448746290371382485869367704, 45650929038297415445404134578211702092407461193368, 13091100286655379540932778018197287534535626307018091783580185188, 534579434386196, 154943555672777844096430939236, 42590672870536516415208328644450509597124]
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

theorem signs : SharedSingletonChart.Signs .acb .smallTwo .middle := by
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
    (SharedParameterSupport.joined_nonneg h) (SharedSingletonMap13.positive h) (SharedSingletonMap13.represents h hx)

end OMA.MDO4.SharedSingletonSign13
