import MDO4.SharedSingletonMap14
import MDO4.SharedTailTables

/-! Eight exact signs of shared-singleton chart 14. -/
namespace OMA.MDO4.SharedSingletonSign14

open SharedSingletonMap14 (chart)
open SharedSingletonChart (checkSection powers)

set_option maxRecDepth 96000
set_option maxHeartbeats 0
set_option Elab.async false

private def clearing : Fin 8 → Fin 11 → ℕ := ![![0, 7, 3, 0, 6, 3, 0, 0, 0, 0, 1], ![0, 8, 4, 0, 6, 3, 0, 0, 0, 0, 2], ![0, 7, 2, 0, 6, 3, 0, 0, 1, 0, 0], ![0, 8, 3, 0, 6, 4, 0, 0, 1, 0, 1], ![0, 8, 4, 0, 6, 4, 0, 0, 1, 0, 2], ![0, 8, 2, 0, 6, 3, 0, 0, 2, 0, 0], ![0, 8, 3, 0, 6, 4, 0, 0, 2, 0, 1], ![0, 8, 4, 0, 6, 4, 0, 0, 2, 0, 2]]
private def box : Fin 8 → Fin 4 → ℕ := ![![12, 13, 13, 4], ![15, 17, 17, 5], ![10, 10, 10, 4], ![14, 15, 15, 5], ![16, 18, 18, 6], ![11, 11, 11, 5], ![14, 15, 15, 6], ![16, 18, 18, 7]]
private def width : Fin 8 → ℕ := ![65, 79, 52, 72, 85, 54, 72, 85]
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

theorem signs : SharedSingletonChart.Signs .acb .smallTwo .high := by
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
    (SharedParameterSupport.joined_nonneg h) (SharedSingletonMap14.positive h) (SharedSingletonMap14.represents h hx)

end OMA.MDO4.SharedSingletonSign14
