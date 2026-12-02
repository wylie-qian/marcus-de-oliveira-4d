import MDO4.SharedSingletonMap10
import MDO4.SharedTailTables
import MDO4.LaurentHorner

/-! Eight exact signs of shared-singleton chart 10. -/
namespace OMA.MDO4.SharedSingletonSign10

open SharedSingletonMap10 (chart)
open SharedSingletonChart (checkSection powers)

set_option maxRecDepth 96000
set_option maxHeartbeats 0
set_option Elab.async false

private def clearing : Fin 8 → Fin 11 → ℕ := ![![0, 7, 0, 4, 0, 0, 0, 0, 3, 1, 1], ![0, 8, 0, 4, 0, 0, 0, 0, 3, 2, 2], ![0, 6, 0, 4, 0, 0, 0, 0, 3, 0, 0], ![0, 7, 0, 4, 0, 0, 0, 0, 3, 1, 1], ![0, 7, 0, 4, 0, 0, 0, 0, 3, 2, 2], ![0, 6, 0, 4, 0, 0, 0, 0, 2, 0, 0], ![0, 6, 0, 4, 0, 0, 0, 0, 2, 1, 1], ![0, 6, 0, 4, 0, 0, 0, 0, 2, 2, 2]]
private def box : Fin 8 → Fin 4 → ℕ := ![![19, 14, 19, 4], ![23, 16, 23, 5], ![15, 12, 15, 3], ![19, 14, 19, 4], ![22, 15, 22, 5], ![12, 10, 12, 2], ![15, 11, 15, 3], ![18, 12, 18, 4]]
private def width : Fin 8 → ℕ := ![54, 63, 44, 54, 61, 34, 43, 51]
private def q (k : Fin 8) := SharedTailTables.table .middle (powers k).1 (powers k).2
private def shape : Fin 8 → ℕ := ![13384901717851575788138859136828220312837890063525627157651273648536, 14514419679020211119420464918062241016051106870634409955300534114586185710353674852, 2448746290371382460099545496, 45650929038297415446227365686585249429884527519384, 13091906894228400296124832215527407365497445047226127996980720228, 534579434386196, 154982241301491499774085864552, 42601306695136621042290974052499514141124]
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

theorem signs : SharedSingletonChart.Signs .acb .smallOne .middle := by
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
    (SharedParameterSupport.joined_nonneg h) (SharedSingletonMap10.positive h) (SharedSingletonMap10.represents h hx)

end OMA.MDO4.SharedSingletonSign10
