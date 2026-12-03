import MDO4.CompactFiveReuse0
import MDO4.PrincipalCrossedFaceProduct
import MDO4.RecursiveSectionProgram

/-! Positive lifted factors for the remaining four closed two-principal sections. -/
namespace OMA.MDO4.PrincipalCrossedDirectRest

open RecursiveSectionProgram (table Easy)
open SectionFactorBudget (PositiveOnBudget)
open SectionPolynomial (Term)
open SixSectionData (axes terms)

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private theorem row18 : PositiveOnBudget (axes 18) (terms 18) :=
  (Easy.principal 0 1 2).positive _ _ (by decide +kernel)

private def divisor23 : List (Term 5) := table [(1,0),(1,1),(1,4),(1,5),(2,16),(2,17),(1,20),(1,21),(1,32),(1,33),(1,64),(1,65),(1,68),(1,69),(2,80),(2,81),(1,84),(1,85),(1,96),(1,97),(1,129),(1,133),(1,145),(1,256),(1,257),(1,260),(1,261),(2,272),(2,273),(1,288),(1,289),(-1,292),(-1,293),(-1,325),(1,336),(1,337),(-1,341),(1,352),(1,353),(-1,384),(1,385),(-1,388),(-1,400),(1,401),(1,516),(1,517),(1,532),(1,533),(-1,576),(-1,577),(1,580),(-1,592),(-1,593),(1,596),(-1,640),(-1,656)]

private def residual23 : List (Term 6) := table [(1,16),(1,17),(1,20),(1,21),(2,80),(1,81),(2,84),(1,85),(1,144),(1,148),(1,272),(1,273),(1,276),(1,277),(2,336),(1,337),(2,340),(1,341),(1,400),(1,404),(1,1040),(1,1041),(1,1044),(1,1045),(1,1104),(1,1108),(1,1296),(1,1297),(1,1300),(1,1301),(1,1360),(1,1364)]

private def extra23 : List (List (Term 6)) := [table [(1,0),(1,1),(1,64)], table [(1,0),(1,4)], table [(1,0),(1,16)], table [(1,0),(1,16)]]

private theorem face23 : PositiveOnBudget (FiveSectionData.axes 20) divisor23 :=
  RecursiveFactorValue.positive_divisor _ 8 _ divisor23 CompactFiveReuse0.row20_pos
    (by decide +kernel) (by decide +kernel)

private theorem extra23_pos (p : List (Term 6)) (h : p ∈ extra23) :
    PositiveOnBudget (axes 23) p := by
  simp only [extra23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact (Easy.coefficients).positive _ _ (by decide +kernel)
  · exact (Easy.coefficients).positive _ _ (by decide +kernel)
  · exact (Easy.coefficients).positive _ _ (by decide +kernel)
  · exact (Easy.coefficients).positive _ _ (by decide +kernel)

private theorem row23 : PositiveOnBudget (axes 23) (terms 23) :=
  PrincipalCrossedFaceProduct.lifted_product 2 (FiveSectionData.axes 20) (axes 23)
    ![1,0,2,5,4] (by decide +kernel) (by decide +kernel) divisor23 residual23 (terms 23) extra23
    (by decide +kernel) face23 (by decide +kernel) extra23_pos

private def divisor25 : List (Term 5) := table [(1,0),(1,1),(1,4),(1,16),(1,20),(-1,21),(1,64),(1,65),(1,68),(1,80),(1,84),(1,256),(1,257),(1,260),(1,272),(1,276),(1,320),(1,321),(1,324),(1,336)]

private def residual25 : List (Term 6) := table []

private def extra25 : List (List (Term 6)) := [table [(1,0),(1,1)], table [(1,0),(1,1)], table [(1,0),(1,4),(1,16),(1,64),(1,80)], table [(1,0),(1,16),(1,64),(1,80),(-1,1280)]]

private theorem face25 : PositiveOnBudget (FiveSectionData.axes 10) divisor25 :=
  PrincipalCrossedFaceProduct.five10 divisor25 (by decide +kernel)

private theorem extra25_pos (p : List (Term 6)) (h : p ∈ extra25) :
    PositiveOnBudget (axes 25) p := by
  simp only [extra25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact (Easy.coefficients).positive _ _ (by decide +kernel)
  · exact (Easy.coefficients).positive _ _ (by decide +kernel)
  · exact (Easy.coefficients).positive _ _ (by decide +kernel)
  · exact (Easy.principal 0 1 1).positive _ _ (by decide +kernel)

private theorem row25 : PositiveOnBudget (axes 25) (terms 25) :=
  PrincipalCrossedFaceProduct.lifted_product 0 (FiveSectionData.axes 10) (axes 25)
    ![0,1,2,3,4] (by decide +kernel) (by decide +kernel) divisor25 residual25 (terms 25) extra25
    (by decide +kernel) face25 (by decide +kernel) extra25_pos

private def divisor31 : List (Term 5) := table [(1,0),(1,1),(1,4),(1,5),(2,16),(1,17),(1,20),(1,21),(1,32),(1,37),(1,64),(1,65),(1,68),(1,69),(2,80),(1,81),(1,84),(1,85),(1,96),(1,256),(1,257),(1,260),(1,261),(2,272),(1,276),(-1,277),(1,288),(-1,289),(1,336),(1,340),(-1,341),(1,352),(-1,384),(-1,385),(-1,388),(-1,389),(-1,400),(1,513),(1,517),(1,529),(-1,576),(1,577),(-1,580),(1,581),(-1,592),(1,593),(-1,640),(-1,644),(-1,656)]

private def residual31 : List (Term 6) := table []

private def extra31 : List (List (Term 6)) := [table [(1,0),(1,4)], table [(1,0),(1,4)], table [(1,0),(1,1),(1,16),(1,17),(1,64)]]

private theorem face31 : PositiveOnBudget (FiveSectionData.axes 14) divisor31 :=
  RecursiveFactorValue.positive_divisor _ 8 _ divisor31 CompactFiveReuse0.row14_pos
    (by decide +kernel) (by decide +kernel)

private theorem extra31_pos (p : List (Term 6)) (h : p ∈ extra31) :
    PositiveOnBudget (axes 31) p := by
  simp only [extra31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact (Easy.coefficients).positive _ _ (by decide +kernel)
  · exact (Easy.coefficients).positive _ _ (by decide +kernel)
  · exact (Easy.coefficients).positive _ _ (by decide +kernel)

private theorem row31 : PositiveOnBudget (axes 31) (terms 31) :=
  PrincipalCrossedFaceProduct.lifted_product 0 (FiveSectionData.axes 14) (axes 31)
    ![0,1,2,3,5] (by decide +kernel) (by decide +kernel) divisor31 residual31 (terms 31) extra31
    (by decide +kernel) face31 (by decide +kernel) extra31_pos

def indices0 : Fin 4 → Fin 103 := ![18,23,25,31]

theorem signs0 (i : Fin 4) : PositiveOnBudget (axes (indices0 i)) (terms (indices0 i)) := by
  fin_cases i
  · exact row18
  · exact row23
  · exact row25
  · exact row31

end OMA.MDO4.PrincipalCrossedDirectRest
