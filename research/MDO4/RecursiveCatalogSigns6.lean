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

def indices6 : Fin 6 → Fin 103 := ![73,76,77,78,79,80]

def rules6 : Fin 6 → Rule lib 6 := ![
  .direct ⟨![.face (m := 4) 16 ![0,2,1,4] 39],⟨1,![(table [(1,0)])],0⟩,[table [(1,0),(1,1)],table [(1,0),(1,1)],table [(1,0),(1,4),(1,64)],table [(1,0),(1,16),(1,256)],table [(1,0),(1,16),(1,256)],table [(1,0),(1,64)]],![2,3,3,2,2,2],13⟩,
  .direct ⟨![.basic (.dcf 0 ![0,1,3]),.basic (.dcf 16 ![0,2,4]),.face (m := 5) 0 ![0,1,2,3,4] 36],⟨1,![(table [(1,1301),(1,1302),(1,1305),(1,1306),(1,1365),(1,1366)]),(table [(1,1109),(1,1110),(1,1125),(1,1126),(1,1365),(1,1366)]),(table [(1,0),(2,1),(1,2)])],0⟩,[],![2,3,3,2,2,2],13⟩,
  .direct ⟨![.face (m := 5) 0 ![0,1,2,3,4] 37],⟨1,![(table [(1,0)])],0⟩,[table [(1,0),(1,1)],table [(1,0),(1,1)],table [(1,0),(1,4),(1,16),(1,20),(1,64),(1,80),(1,256),(1,320)]],![2,3,3,2,2,2],13⟩,
  .direct ⟨![.face (m := 5) 0 ![0,1,2,3,4] 39,.face (m := 5) 0 ![0,1,2,3,4] 40,.face (m := 4) 0 ![0,1,3,4] 53,.face (m := 3) 0 ![0,1,4] 24,.face (m := 3) 0 ![0,1,4] 25,.face (m := 4) 0 ![0,1,4,5] 59,.face (m := 4) 0 ![0,1,4,5] 58,.face (m := 4) 0 ![0,1,4,5] 60,.face (m := 3) 0 ![0,4,5] 28,.face (m := 3) 0 ![0,4,5] 27,.basic (.dcf 0 ![0,1,4]),.basic (.dff 0 ![0,4,5]),.cff false 1 ![1,4,2],.face (m := 4) 0 ![0,1,2,4] 51,.face (m := 5) 0 ![0,1,2,4,5] 41,.face (m := 4) 0 ![0,1,4,5] 57],⟨12,![(table [(6,80),(4,81),(6,84),(8,273)]),(table [(6,16)]),(table [(3,16),(6,80),(2,274)]),(table [(11,97)]),(table [(1,34)]),(table [(3,17),(3,33)]),(table [(12,80),(3,272),(3,288)]),(table [(15,16),(3,32)]),(table [(6,81),(3,337)]),(table [(6,84),(3,340)]),(table [(3,84),(6,148),(8,277),(9,293),(9,340),(48,341),(16,342),(1,1045),(6,1301),(10,1302),(6,1317),(9,1318)]),(table [(7,609)]),(table [(3,1108),(12,1109),(8,1302),(5,1314),(12,1317)]),(table [(3,80),(3,84),(1,289)]),(table [(12,0)]),(table [(1,273)])],0⟩,[],![2,3,2,2,2,2],16⟩,
  .direct ⟨![.face (m := 4) 0 ![0,1,3,4] 52,.face (m := 4) 0 ![0,1,3,4] 54,.face (m := 4) 0 ![0,1,3,4] 53,.face (m := 4) 0 ![0,1,3,4] 55,.face (m := 5) 1 ![0,1,5,4,3] 43,.cff false 0 ![1,4,5],.face (m := 5) 1 ![0,1,5,4,3] 42],⟨2,![(table [(1,69),(2,133)]),(table [(2,128),(2,132)]),(table [(1,65)]),(table [(2,64)]),(table [(2,0)]),(table [(2,325),(1,337),(2,340),(2,341),(2,353),(2,356)]),(table [(2,64),(1,65),(2,68),(2,69),(2,80),(2,81),(2,84)])],0⟩,[],![2,3,2,2,2,2],13⟩,
  .direct ⟨![.face (m := 5) 0 ![0,1,2,4,5] 42],⟨1,![(table [(1,0)])],0⟩,[table [(1,0),(1,16)],table [(1,0),(1,16)],table [(1,0),(1,1),(1,4),(1,5),(1,64),(1,65),(1,68),(1,256),(1,257)]],![2,3,2,2,2,2],12⟩]

private abbrev test6 (i : Fin 6) : Prop :=
  (rules6 i).check (axes (indices6 i)) (terms (indices6 i)) = true

private theorem verify6_0 : test6 0 := by decide +kernel

private theorem verify6_1 : test6 1 := by decide +kernel

private theorem verify6_2 : test6 2 := by decide +kernel

private theorem verify6_3 : test6 3 := by decide +kernel

private theorem verify6_4 : test6 4 := by decide +kernel

private theorem verify6_5 : test6 5 := by decide +kernel

private theorem verify6 (i : Fin 6) : test6 i := by
  fin_cases i
  · exact verify6_0
  · exact verify6_1
  · exact verify6_2
  · exact verify6_3
  · exact verify6_4
  · exact verify6_5

theorem signs6 (i : Fin 6) : PositiveOnBudget (axes (indices6 i)) (terms (indices6 i)) :=
  (rules6 i).positive _ _ (verify6 i)

end OMA.MDO4.RecursiveCatalogData
