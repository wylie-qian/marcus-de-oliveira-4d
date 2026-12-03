import MDO4.CompactFiveReuse0
import MDO4.PrincipalCrossedFaceProduct
import MDO4.RecursiveSectionProgram

/-! Positive lifted factors for the dense sections with one five-axis divisor. -/
namespace OMA.MDO4.PrincipalCrossedDenseFace

open RecursiveSectionProgram (table Easy)
open SectionFactorBudget (PositiveOnBudget)
open SectionPolynomial (Term)
open SixSectionData (axes terms)

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def divisor39 : List (Term 5) := table [(1,0),(1,1),(1,4),(1,5),(2,16),(2,17),(1,20),(1,21),(1,32),(1,33),(1,64),(1,65),(1,68),(1,69),(2,80),(2,81),(1,84),(1,85),(1,96),(1,97),(1,129),(1,133),(1,145),(1,256),(1,257),(1,260),(1,261),(2,272),(2,273),(1,288),(1,289),(-1,292),(-1,293),(-1,325),(1,336),(1,337),(-1,341),(1,352),(1,353),(-1,384),(1,385),(-1,388),(-1,400),(1,401),(1,516),(1,517),(1,532),(1,533),(-1,576),(-1,577),(1,580),(-1,592),(-1,593),(1,596),(-1,640),(-1,656)]

private def residual39 : List (Term 6) := table []

private def extra39 : List (List (Term 6)) := [table [(1,0),(1,1)], table [(1,0),(1,4),(1,64)], table [(1,0),(1,16)], table [(1,0),(1,16)]]

private theorem face39 : PositiveOnBudget (FiveSectionData.axes 20) divisor39 :=
  RecursiveFactorValue.positive_divisor _ 8 _ divisor39 CompactFiveReuse0.row20_pos
    (by decide +kernel) (by decide +kernel)

private theorem extra39_pos (p : List (Term 6)) (h : p ∈ extra39) :
    PositiveOnBudget (axes 39) p := by
  simp only [extra39, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact (Easy.coefficients).positive _ _ (by decide +kernel)
  · exact (Easy.coefficients).positive _ _ (by decide +kernel)
  · exact (Easy.coefficients).positive _ _ (by decide +kernel)
  · exact (Easy.coefficients).positive _ _ (by decide +kernel)

private theorem row39 : PositiveOnBudget (axes 39) (terms 39) :=
  PrincipalCrossedFaceProduct.lifted_product 0 (FiveSectionData.axes 20) (axes 39)
    ![0,1,2,4,5] (by decide +kernel) (by decide +kernel) divisor39 residual39 (terms 39) extra39
    (by decide +kernel) face39 (by decide +kernel) extra39_pos

private def divisor40 : List (Term 5) := table [(1,0),(1,1),(1,4),(1,5),(1,16),(1,17),(1,20),(1,64),(1,65),(1,68),(1,69),(1,80),(1,81),(1,84),(1,129),(1,133),(1,145),(1,149),(1,256),(1,257),(1,260),(1,261),(1,272),(1,273),(1,276),(-1,325),(-2,341),(-1,384),(1,385),(-1,388),(-1,400),(1,401),(-1,404),(1,516),(1,517),(1,532),(1,533),(-1,576),(-1,577),(1,580),(-1,592),(-1,593),(1,596),(-1,640),(-1,656)]

private def residual40 : List (Term 6) := table [(1,64),(1,65),(1,68),(1,69),(1,80),(1,81),(1,84),(1,320),(1,321),(1,324),(1,325),(1,336),(1,337),(1,340),(1,1088),(1,1089),(1,1092),(1,1093),(1,1104),(1,1105),(1,1108),(1,1344),(1,1345),(1,1348),(1,1349),(1,1360),(1,1361),(1,1364)]

private def extra40 : List (List (Term 6)) := [table [(1,0),(1,64)], table [(1,0),(1,64)], table [(1,0),(1,1),(1,4),(1,5),(1,16),(1,17),(1,20)]]

private theorem face40 : PositiveOnBudget (FiveSectionData.axes 25) divisor40 :=
  RecursiveFactorValue.positive_divisor _ 8 _ divisor40 CompactFiveReuse0.row25_pos
    (by decide +kernel) (by decide +kernel)

private theorem extra40_pos (p : List (Term 6)) (h : p ∈ extra40) :
    PositiveOnBudget (axes 40) p := by
  simp only [extra40, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact (Easy.coefficients).positive _ _ (by decide +kernel)
  · exact (Easy.coefficients).positive _ _ (by decide +kernel)
  · exact (Easy.coefficients).positive _ _ (by decide +kernel)

private theorem row40 : PositiveOnBudget (axes 40) (terms 40) :=
  PrincipalCrossedFaceProduct.lifted_product 10 (FiveSectionData.axes 25) (axes 40)
    ![1,0,3,5,4] (by decide +kernel) (by decide +kernel) divisor40 residual40 (terms 40) extra40
    (by decide +kernel) face40 (by decide +kernel) extra40_pos

private def divisor44 : List (Term 5) := table [(1,0),(1,1),(1,4),(1,5),(1,16),(1,17),(1,20),(1,64),(1,65),(1,68),(1,69),(1,80),(1,81),(1,84),(1,129),(1,133),(1,145),(1,149),(1,256),(1,257),(1,260),(1,261),(1,272),(1,273),(1,276),(-1,325),(-2,341),(-1,384),(1,385),(-1,388),(-1,400),(1,401),(-1,404),(1,516),(1,517),(1,532),(1,533),(-1,576),(-1,577),(1,580),(-1,592),(-1,593),(1,596),(-1,640),(-1,656)]

private def residual44 : List (Term 6) := table []

private def extra44 : List (List (Term 6)) := [table [(1,0),(1,64)], table [(1,0),(1,64)], table [(1,0),(1,1),(1,4),(1,5),(1,16),(1,17),(1,20)]]

private theorem face44 : PositiveOnBudget (FiveSectionData.axes 25) divisor44 :=
  RecursiveFactorValue.positive_divisor _ 8 _ divisor44 CompactFiveReuse0.row25_pos
    (by decide +kernel) (by decide +kernel)

private theorem extra44_pos (p : List (Term 6)) (h : p ∈ extra44) :
    PositiveOnBudget (axes 44) p := by
  simp only [extra44, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact (Easy.coefficients).positive _ _ (by decide +kernel)
  · exact (Easy.coefficients).positive _ _ (by decide +kernel)
  · exact (Easy.coefficients).positive _ _ (by decide +kernel)

private theorem row44 : PositiveOnBudget (axes 44) (terms 44) :=
  PrincipalCrossedFaceProduct.lifted_product 7 (FiveSectionData.axes 25) (axes 44)
    ![0,1,3,4,5] (by decide +kernel) (by decide +kernel) divisor44 residual44 (terms 44) extra44
    (by decide +kernel) face44 (by decide +kernel) extra44_pos

def indices0 : Fin 3 → Fin 103 := ![39,40,44]

theorem signs0 (i : Fin 3) : PositiveOnBudget (axes (indices0 i)) (terms (indices0 i)) := by
  fin_cases i
  · exact row39
  · exact row40
  · exact row44

end OMA.MDO4.PrincipalCrossedDenseFace
