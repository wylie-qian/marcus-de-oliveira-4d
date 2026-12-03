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

def indices5 : Fin 6 → Fin 103 := ![64,65,66,69,70,71]

def rules5 : Fin 6 → Rule lib 6 := ![
  .elementary .coefficients,
  .elementary .coefficients,
  .direct ⟨![.face (m := 5) 0 ![0,1,2,3,5] 30],⟨1,![(table [(1,0)])],0⟩,[table [(1,0),(1,4),(1,64)],table [(1,0),(1,4),(1,64)],table [(1,0),(1,1),(1,16),(1,17),(1,256)]],![2,3,3,2,2,2],12⟩,
  .direct ⟨![.face (m := 5) 0 ![0,1,2,3,5] 32,.face (m := 5) 0 ![0,1,2,3,5] 34,.face (m := 5) 0 ![0,1,2,3,5] 33,.face (m := 5) 0 ![0,1,2,3,5] 35,.face (m := 4) 0 ![0,1,2,4] 41,.face (m := 4) 0 ![0,1,2,4] 43,.face (m := 4) 16 ![0,2,1,5] 45,.face (m := 4) 16 ![0,2,1,5] 40,.face (m := 3) 0 ![0,1,4] 24,.face (m := 3) 0 ![0,1,4] 23,.face (m := 4) 0 ![0,1,4,5] 58,.face (m := 4) 16 ![0,2,3,5] 52,.face (m := 4) 16 ![0,2,3,5] 53,.face (m := 4) 16 ![0,2,3,5] 56,.face (m := 4) 16 ![0,2,5,4] 59,.face (m := 4) 16 ![0,2,5,4] 58,.face (m := 4) 16 ![0,2,5,4] 60,.face (m := 3) 16 ![0,2,5] 23,.basic (.dcf 0 ![0,1,4]),.basic (.dcf 16 ![0,2,5]),.cff false 1 ![1,4,3],.face (m := 5) 0 ![0,1,2,3,4] 30,.face (m := 5) 0 ![0,1,2,4,5] 36,.face (m := 4) 16 ![0,2,1,5] 39,.face (m := 4) 0 ![0,1,3,4] 51,.face (m := 3) 0 ![0,1,4] 22,.face (m := 4) 0 ![0,1,4,5] 57,.face (m := 4) 16 ![0,2,5,4] 57,.face (m := 3) 16 ![0,2,5] 22,.face (m := 3) 0 ![0,4,5] 26],⟨216,![(table [(44,17)]),(table [(42,80)]),(table [(64,16),(54,84)]),(table [(12,16)]),(table [(54,20),(54,340)]),(table [(162,272)]),(table [(40,80),(36,84)]),(table [(108,336)]),(table [(54,148)]),(table [(4,17)]),(table [(82,16)]),(table [(44,80)]),(table [(72,88)]),(table [(76,20)]),(table [(10,16),(22,32),(67,272)]),(table [(112,80),(108,96)]),(table [(216,16),(32,32)]),(table [(4,104),(108,340)]),(table [(32,20),(184,36),(216,276),(616,277),(432,278),(162,340),(648,341),(108,404),(82,1046)]),(table [(4,17),(82,81),(36,85),(42,97),(40,1045),(122,1109),(144,1113),(162,1125),(140,1129),(270,1365)]),(table [(32,1044),(184,1045)]),(table [(108,84)]),(table [(216,0)]),(table [(42,337)]),(table [(32,21),(108,84)]),(table [(32,273)]),(table [(48,16)]),(table [(32,84),(203,336)]),(table [(4,80)]),(table [(26,21),(108,404)])],0⟩,[],![2,3,3,2,2,2],20⟩,
  .direct ⟨![.face (m := 5) 0 ![0,1,2,3,4] 31,.face (m := 4) 0 ![0,1,2,4] 41,.face (m := 5) 0 ![0,1,2,4,5] 38,.face (m := 4) 0 ![0,1,2,5] 50,.face (m := 3) 2 ![1,2,5] 30,.face (m := 3) 2 ![1,2,5] 32,.basic (.ccf 2 ![5,1,2]),.cff false 1 ![1,4,3],.cff false 0 ![1,4,5],.face (m := 5) 0 ![0,1,2,4,5] 37,.face (m := 4) 0 ![0,1,2,5] 48,.face (m := 3) 0 ![0,1,4] 22,.face (m := 4) 2 ![1,2,3,5] 79],⟨1,![(table [(1,16)]),(table [(1,20),(1,36)]),(table [(1,0)]),(table [(1,84)]),(table [(1,33),(1,96),(1,100),(1,104)]),(table [(1,37)]),(table [(1,89),(1,105),(1,152)]),(table [(1,1045)]),(table [(1,277),(1,341)]),(table [(1,16),(1,17),(1,20),(1,21),(2,80),(1,84)]),(table [(1,81),(1,164)]),(table [(1,21)]),(table [(1,85)])],0⟩,[],![2,3,3,2,2,2],12⟩,
  .direct ⟨![.face (m := 5) 0 ![0,1,3,4,5] 42],⟨1,![(table [(1,0)])],0⟩,[table [(1,0),(1,64)],table [(1,0),(1,64)],table [(1,0),(1,1),(1,4),(1,5),(1,16),(1,17),(1,20),(1,256),(1,257)]],![2,3,3,2,2,2],13⟩]

private abbrev test5 (i : Fin 6) : Prop :=
  (rules5 i).check (axes (indices5 i)) (terms (indices5 i)) = true

private theorem verify5_0 : test5 0 := by decide +kernel

private theorem verify5_1 : test5 1 := by decide +kernel

private theorem verify5_2 : test5 2 := by decide +kernel

private theorem verify5_3 : test5 3 := by decide +kernel

private theorem verify5_4 : test5 4 := by decide +kernel

private theorem verify5_5 : test5 5 := by decide +kernel

private theorem verify5 (i : Fin 6) : test5 i := by
  fin_cases i
  · exact verify5_0
  · exact verify5_1
  · exact verify5_2
  · exact verify5_3
  · exact verify5_4
  · exact verify5_5

theorem signs5 (i : Fin 6) : PositiveOnBudget (axes (indices5 i)) (terms (indices5 i)) :=
  (rules5 i).positive _ _ (verify5 i)

end OMA.MDO4.RecursiveCatalogData
