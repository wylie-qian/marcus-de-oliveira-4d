import MDO4.SharedSingletonMap22
import MDO4.SharedTailTables
import MDO4.LaurentHorner

/-! Eight exact signs of shared-singleton chart 22. -/
namespace OMA.MDO4.SharedSingletonSign22

open SharedSingletonMap22 (chart)
open SharedSingletonChart (checkSection powers)

set_option maxRecDepth 96000
set_option maxHeartbeats 0
set_option Elab.async false

private def clearing : Fin 8 → Fin 13 → ℕ := ![![0, 7, 6, 0, 2, 0, 0, 0, 0, 3, 1, 1, 1], ![0, 8, 6, 0, 2, 0, 0, 0, 0, 3, 2, 2, 2], ![0, 6, 5, 0, 2, 0, 0, 0, 0, 3, 0, 0, 0], ![0, 7, 5, 0, 2, 0, 0, 0, 0, 3, 1, 1, 1], ![0, 7, 5, 0, 2, 0, 0, 0, 0, 3, 2, 2, 2], ![0, 6, 4, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 6, 4, 0, 2, 0, 0, 0, 0, 2, 1, 1, 1], ![0, 6, 4, 0, 2, 0, 0, 0, 0, 2, 2, 2, 2]]
private def box : Fin 8 → Fin 4 → ℕ := ![![19, 19, 19, 4], ![23, 23, 23, 5], ![15, 15, 15, 3], ![19, 19, 19, 4], ![22, 22, 22, 5], ![12, 12, 12, 2], ![15, 15, 15, 3], ![18, 18, 18, 4]]
private def width : Fin 8 → ℕ := ![93, 109, 72, 90, 105, 54, 71, 87]
private def q (k : Fin 8) := SharedTailTables.table .middle (powers k).1 (powers k).2
private def shape : Fin 8 → ℕ := ![13395394115651897508792339474026830966715107483168785526024799095908, 14845755830607626843673000211127718006007816792340234738539454855445156443967506212, 2460282920997513418043410884, 45753499910259234390736590115712736697094575302296, 13076917975355634620970681528243963380299954513796040624270635620, 537887868004120, 157396281617818825499218178660, 43264908623011825772858108881022984202020]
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

theorem signs : SharedSingletonChart.Signs .bac .smallTwo .middle := by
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
    (SharedParameterSupport.joined_nonneg h) (SharedSingletonMap22.positive h) (SharedSingletonMap22.represents h hx)

end OMA.MDO4.SharedSingletonSign22
