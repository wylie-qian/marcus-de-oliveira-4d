import MDO4.SharedSingletonMap25
import MDO4.SharedTailTables
import MDO4.LaurentHorner

/-! Eight exact signs of shared-singleton chart 25. -/
namespace OMA.MDO4.SharedSingletonSign25

open SharedSingletonMap25 (chart)
open SharedSingletonChart (checkSection powers)

set_option maxRecDepth 96000
set_option maxHeartbeats 0
set_option Elab.async false

private def clearing : Fin 8 → Fin 10 → ℕ := ![![0, 6, 6, 0, 0, 0, 0, 3, 1, 1], ![0, 6, 6, 0, 0, 0, 0, 3, 2, 2], ![0, 5, 5, 0, 0, 0, 0, 3, 0, 0], ![0, 5, 5, 0, 0, 0, 0, 3, 1, 1], ![0, 5, 5, 0, 0, 0, 0, 3, 2, 2], ![0, 4, 4, 0, 0, 0, 0, 2, 0, 0], ![0, 4, 4, 0, 0, 0, 0, 2, 1, 1], ![0, 4, 4, 0, 0, 0, 0, 2, 2, 2]]
private def box : Fin 8 → Fin 4 → ℕ := ![![18, 18, 18, 4], ![20, 21, 21, 5], ![14, 14, 14, 3], ![17, 17, 17, 4], ![19, 20, 20, 5], ![10, 10, 10, 2], ![13, 13, 13, 3], ![16, 16, 16, 4]]
private def width : Fin 8 → ℕ := ![55, 62, 43, 52, 59, 30, 40, 48]
private def q (k : Fin 8) := SharedTailTables.table .middle (powers k).1 (powers k).2
private def shape : Fin 8 → ℕ := ![13299624992377304089020382536172218541335668417549704868917794729060, 14514410376330731234608985312290031725381083745451892821145573985891479249956057540, 2444697340716613577873148356, 46200562964372122852906182271101769670584343562648, 13076899144073437565713716901622883610669295106606745897254728132, 537991403054872, 154463614113205121902420026520, 42391597029313864930109995065072458213828]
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

theorem signs : SharedSingletonChart.Signs .bac .large .middle := by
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
    (SharedParameterSupport.joined_nonneg h) (SharedSingletonMap25.positive h) (SharedSingletonMap25.represents h hx)

end OMA.MDO4.SharedSingletonSign25
