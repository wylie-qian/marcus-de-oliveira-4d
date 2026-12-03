import MDO4.RecursiveCatalogData
import MDO4.SixSectionData

/-! Original-coordinate sections using one common strict budget checker. -/

namespace OMA.MDO4.RecursiveCatalogData

open RecursiveSectionCatalog
open RecursiveSectionProgram (Prefix table repeated)
open SectionFactorBudget (PositiveOnBudget)

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0

open SixSectionData (axes terms)

def indices7 : Fin 5 → Fin 103 := ![81,82,84,86,94]

def rules7 : Fin 5 → Rule lib 6 := ![
  .elementary .coefficients,
  .elementary .coefficients,
  .direct ⟨![.face (m := 3) 0 ![0,1,3] 23,.face (m := 4) 0 ![0,1,3,4] 58,.face (m := 3) 0 ![0,3,4] 27,.face (m := 3) 0 ![0,3,4] 29,.basic (.dcf 0 ![0,1,3]),.basic (.dff 0 ![0,3,4]),.cff false 1 ![1,3,2],.cff false 0 ![1,3,5],.face (m := 3) 0 ![0,1,3] 22,.face (m := 4) 0 ![0,1,3,4] 57,.face (m := 5) 1 ![0,1,5,3,4] 41,.face (m := 4) 1 ![0,1,5,3] 51,.face (m := 3) 0 ![0,3,4] 26],⟨4,![(table [(2,69)]),(table [(4,64),(4,65)]),(table [(1,80)]),(table [(1,64),(2,320)]),(table [(2,85),(4,144),(4,336),(10,340),(6,344),(4,1113)]),(table [(12,341),(4,401),(2,596)]),(table [(4,1105),(4,1108),(4,1109)]),(table [(4,1105),(6,1108),(8,1109)]),(table [(2,80)]),(table [(4,65)]),(table [(4,0)]),(table [(2,84)]),(table [(4,85)])],0⟩,[],![2,3,2,2,2,2],14⟩,
  .direct ⟨![.face (m := 4) 0 ![0,1,2,3] 53,.face (m := 5) 0 ![0,1,2,3,5] 45,.face (m := 5) 0 ![0,1,2,3,5] 47,.face (m := 5) 0 ![0,1,2,3,5] 46,.face (m := 3) 0 ![0,1,3] 23,.face (m := 4) 0 ![0,1,3,4] 58,.face (m := 4) 1 ![0,1,5,3] 53,.basic (.dcf 0 ![0,1,3]),.face (m := 5) 0 ![0,1,2,3,4] 44,.face (m := 4) 0 ![0,1,3,4] 57,.face (m := 5) 1 ![0,1,5,3,4] 44],⟨30,![(table [(2,6),(4,65),(6,72)]),(table [(8,5),(20,65),(12,68)]),(table [(4,1)]),(table [(6,64)]),(table [(2,10),(25,133),(3,136)]),(table [(20,1),(6,2),(30,64),(60,65),(9,128)]),(table [(4,9),(6,65),(30,69),(3,132)]),(table [(8,1045),(8,1046),(8,1049),(6,1050),(12,1108),(40,1109),(20,1110),(12,1112),(60,1113),(12,1172),(20,1173),(9,1176)]),(table [(12,0)]),(table [(2,2),(10,65),(20,66),(3,128),(20,129)]),(table [(18,0)])],0⟩,[table [(1,0),(1,256)]],![2,3,2,2,2,2],18⟩,
  .direct ⟨![.face (m := 5) 0 ![0,1,3,4,5] 58],⟨1,![(table [(1,0)])],0⟩,[table [(1,0),(1,64)],table [(1,0),(1,64)],table [(1,0),(1,1),(1,4),(1,5),(1,16),(1,17),(1,20),(1,256),(1,272),(1,1024),(1,1025),(1,1280)]],![3,3,3,2,2,2],13⟩]

private abbrev test7 (i : Fin 5) : Prop :=
  (rules7 i).check (axes (indices7 i)) (terms (indices7 i)) = true

private theorem verify7_0 : test7 0 := by decide +kernel

private theorem verify7_1 : test7 1 := by decide +kernel

private theorem verify7_2 : test7 2 := by decide +kernel

private theorem verify7_3 : test7 3 := by decide +kernel

private theorem verify7_4 : test7 4 := by decide +kernel

private theorem verify7 (i : Fin 5) : test7 i := by
  fin_cases i
  · exact verify7_0
  · exact verify7_1
  · exact verify7_2
  · exact verify7_3
  · exact verify7_4

theorem signs7 (i : Fin 5) : PositiveOnBudget (axes (indices7 i)) (terms (indices7 i)) :=
  (rules7 i).positive _ _ (verify7 i)

end OMA.MDO4.RecursiveCatalogData
