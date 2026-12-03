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

def indices0 : Fin 6 → Fin 103 := ![3,11,12,13,14,15]

def rules0 : Fin 6 → Rule lib 6 := ![
  .direct ⟨![.basic (.slack 1 0),.basic (.slack 2 0),.basic (.star 0 1 2),.basic (.slack 2 1),.basic (.star 1 0 2),.basic (.star 2 0 1),.face (m := 5) 0 ![0,1,2,3,4] 0,.product (.basic (.star 0 1 2)) (.face (m := 4) 3 ![1,2,3,4] 6),.product (.basic (.star 1 0 2)) (.face (m := 4) 3 ![1,2,3,4] 6),.product (.basic (.star 2 0 1)) (.face (m := 4) 3 ![1,2,3,4] 6),.product (.face (m := 4) 3 ![1,2,3,4] 6) (.face (m := 4) 3 ![1,2,3,4] 6)],⟨8,![(table [(4,1409)]),(table [(4,1601)]),(table [(2,329),(2,345),(2,353),(2,357),(4,1665)]),(table [(4,1),(4,321),(5,2373),(5,2385)]),(table [(4,641),(4,645),(4,657),(8,897),(1,1413),(1,1425)]),(table [(1,321),(1,341),(3,641),(4,645),(4,657),(8,705),(2,1605),(2,1617)]),(table [(8,0)]),(table [(1,325),(1,337)]),(table [(8,257),(8,261),(8,273),(8,277),(4,321),(5,325),(5,337),(8,577)]),(table [(8,65),(8,69),(8,81),(8,85),(3,321),(3,325),(3,337),(8,385)]),(table [(4,1),(1,1093),(1,1105),(4,2113),(4,2305)])],0⟩,[table [(1,0),(1,1)]],![2,4,4,3,3,2],15⟩,
  .elementary (.principal 1 5 2),
  .elementary (.principal 0 1 2),
  .direct ⟨![.face (m := 5) 7 ![0,1,3,4,5] 4],⟨1,![(table [(1,0)])],0⟩,[table [(1,0),(1,64)],table [(1,0),(1,64)],table [(1,0),(1,1),(1,4),(1,16),(1,20)]],![2,2,3,3,3,2],13⟩,
  .direct ⟨![.face (m := 3) 0 ![0,1,2] 6,.face (m := 4) 0 ![0,1,2,3] 1,.face (m := 4) 0 ![0,1,2,3] 2,.face (m := 4) 0 ![0,1,2,3] 4,.face (m := 4) 0 ![0,1,2,3] 3,.face (m := 4) 0 ![0,1,2,3] 5,.face (m := 4) 2 ![1,0,2,4] 0,.face (m := 4) 0 ![0,1,2,5] 14,.face (m := 3) 7 ![0,1,3] 1,.face (m := 3) 7 ![0,1,3] 4,.face (m := 3) 7 ![0,1,3] 9,.face (m := 4) 7 ![0,1,3,5] 14,.face (m := 3) 13 ![1,0,4] 3,.face (m := 3) 0 ![0,1,5] 19,.face (m := 4) 0 ![0,2,3,5] 37,.face (m := 4) 0 ![0,2,3,5] 38,.face (m := 4) 0 ![0,2,4,5] 40,.face (m := 4) 2 ![1,2,3,5] 49,.face (m := 4) 12 ![4,2,3,5] 72,.face (m := 4) 12 ![4,2,3,5] 71,.face (m := 3) 0 ![2,3,5] 33,.face (m := 3) 0 ![2,3,5] 30,.face (m := 3) 0 ![2,3,5] 32,.face (m := 3) 0 ![2,3,5] 35,.basic (.dcf 0 ![0,2,5]),.basic (.dcf 6 ![0,3,5]),.face (m := 5) 0 ![0,1,2,3,5] 1,.face (m := 5) 2 ![1,0,2,4,5] 2,.face (m := 3) 7 ![0,1,3] 0,.face (m := 4) 7 ![0,1,3,5] 13,.face (m := 3) 0 ![0,1,5] 18,.face (m := 4) 0 ![0,2,3,5] 35,.face (m := 4) 2 ![1,2,3,5] 48],⟨283,![(table [(158,277)]),(table [(255,261)]),(table [(78,5)]),(table [(14,20)]),(table [(6,68)]),(table [(249,4)]),(table [(4,21)]),(table [(14,4),(10,20)]),(table [(7,325)]),(table [(3,5)]),(table [(2,132)]),(table [(8,4),(10,68)]),(table [(20,37)]),(table [(2,260),(76,324)]),(table [(4,20)]),(table [(249,4)]),(table [(26,260)]),(table [(10,1044)]),(table [(4,1028)]),(table [(30,1028)]),(table [(28,1092)]),(table [(2,1092)]),(table [(12,5),(239,1029)]),(table [(20,4)]),(table [(6,69),(163,100),(14,101),(4,132),(4,1029),(24,1380)]),(table [(10,21),(10,36),(4,85),(12,149),(30,1285),(46,1364)]),(table [(283,0),(12,4)]),(table [(8,20),(2,68)]),(table [(89,262)]),(table [(4,132)]),(table [(158,261)]),(table [(2,68),(50,260)]),(table [(2,1108)])],0⟩,[table [(1,0),(1,4)]],![2,2,3,3,3,2],21⟩,
  .direct ⟨![.face (m := 5) 16 ![0,1,4,3,5] 5],⟨1,![(table [(1,0)])],0⟩,[table [(1,0),(1,1),(1,4)],table [(1,0),(1,16)],table [(1,0),(1,64)],table [(1,0),(1,64)]],![2,2,3,3,3,2],13⟩]

private abbrev test0 (i : Fin 6) : Prop :=
  (rules0 i).check (axes (indices0 i)) (terms (indices0 i)) = true

private theorem verify0_0 : test0 0 := by decide +kernel

private theorem verify0_1 : test0 1 := by decide +kernel

private theorem verify0_2 : test0 2 := by decide +kernel

private theorem verify0_3 : test0 3 := by decide +kernel

private theorem verify0_4 : test0 4 := by decide +kernel

private theorem verify0_5 : test0 5 := by decide +kernel

private theorem verify0 (i : Fin 6) : test0 i := by
  fin_cases i
  · exact verify0_0
  · exact verify0_1
  · exact verify0_2
  · exact verify0_3
  · exact verify0_4
  · exact verify0_5

theorem signs0 (i : Fin 6) : PositiveOnBudget (axes (indices0 i)) (terms (indices0 i)) :=
  (rules0 i).positive _ _ (verify0 i)

end OMA.MDO4.RecursiveCatalogData
