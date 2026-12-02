import MDO4.SharedSingletonMap26
import MDO4.SharedTailTables

/-! Eight exact signs of shared-singleton chart 26. -/
namespace OMA.MDO4.SharedSingletonSign26

open SharedSingletonMap26 (chart)
open SharedSingletonChart (checkSection powers)

set_option maxRecDepth 96000
set_option maxHeartbeats 0
set_option Elab.async false

private def clearing : Fin 8 → Fin 9 → ℕ := ![![0, 6, 6, 3, 0, 0, 0, 0, 1], ![0, 6, 6, 3, 0, 0, 0, 0, 2], ![0, 6, 6, 3, 0, 0, 1, 0, 0], ![0, 6, 6, 4, 0, 0, 1, 0, 1], ![0, 6, 6, 4, 0, 0, 1, 0, 2], ![0, 6, 6, 3, 0, 0, 2, 0, 0], ![0, 6, 6, 4, 0, 0, 2, 0, 1], ![0, 6, 6, 4, 0, 0, 2, 0, 2]]
private def box : Fin 8 → Fin 4 → ℕ := ![![12, 12, 12, 4], ![14, 15, 15, 5], ![10, 9, 9, 4], ![13, 12, 13, 5], ![15, 15, 16, 6], ![10, 9, 9, 5], ![13, 12, 13, 6], ![16, 15, 16, 7]]
private def width : Fin 8 → ℕ := ![40, 47, 34, 43, 50, 34, 43, 51]
private def q (k : Fin 8) := SharedTailTables.table .high (powers k).1 (powers k).2
private def test (k : Fin 8) := checkSection chart (clearing k) (q k) (box k) (width k)

private theorem checked0 : test 0 = true := by
  simp only [test,checkSection,SectionExpression.checkNonnegativeAtWith,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem checked1 : test 1 = true := by
  simp only [test,checkSection,SectionExpression.checkNonnegativeAtWith,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem checked2 : test 2 = true := by
  simp only [test,checkSection,SectionExpression.checkNonnegativeAtWith,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem checked3 : test 3 = true := by
  simp only [test,checkSection,SectionExpression.checkNonnegativeAtWith,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem checked4 : test 4 = true := by
  simp only [test,checkSection,SectionExpression.checkNonnegativeAtWith,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem checked5 : test 5 = true := by
  simp only [test,checkSection,SectionExpression.checkNonnegativeAtWith,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem checked6 : test 6 = true := by
  simp only [test,checkSection,SectionExpression.checkNonnegativeAtWith,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem checked7 : test 7 = true := by
  simp only [test,checkSection,SectionExpression.checkNonnegativeAtWith,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem signs : SharedSingletonChart.Signs .bac .large .high := by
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
  exact SharedSingletonChart.nonneg chart (clearing k) (q k) (box k) (width k) ht
    (SharedParameterSupport.joined_nonneg h) (SharedSingletonMap26.positive h) (SharedSingletonMap26.represents h hx)

end OMA.MDO4.SharedSingletonSign26
