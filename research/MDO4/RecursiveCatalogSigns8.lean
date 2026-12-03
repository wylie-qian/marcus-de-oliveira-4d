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

def indices8 : Fin 4 → Fin 103 := ![95,98,99,100]

def rules8 : Fin 4 → Rule lib 6 := ![
  .elementary .coefficients,
  .direct ⟨![.face (m := 4) 7 ![1,0,3,4] 81,.face (m := 5) 1 ![0,1,5,4,3] 59,.face (m := 3) 0 ![0,1,4] 34,.face (m := 3) 0 ![0,1,4] 32,.basic (.ccf 0 ![4,0,1]),.cff false 1 ![0,4,2],.cff false 0 ![0,4,5],.cff false 6 ![1,4,3],.face (m := 5) 0 ![0,1,2,3,4] 53,.face (m := 4) 0 ![0,1,2,4] 79,.face (m := 4) 7 ![1,0,3,4] 79,.face (m := 5) 1 ![0,1,5,4,3] 58,.face (m := 4) 1 ![0,1,5,4] 79],⟨2,![(table [(2,64)]),(table [(2,0)]),(table [(2,65)]),(table [(2,70)]),(table [(2,338),(2,341),(2,389),(2,390),(2,641)]),(table [(2,597),(2,1349)]),(table [(2,1121)]),(table [(4,1094),(4,1109),(2,2117)]),(table [(2,68),(1,80),(2,84),(2,321)]),(table [(2,325),(2,337)]),(table [(2,69),(1,144),(2,321),(4,322),(2,384),(2,386)]),(table [(1,80),(2,81),(2,320)]),(table [(2,325)])],0⟩,[],![3,3,2,2,2,2],13⟩,
  .direct ⟨![.face (m := 5) 0 ![0,1,2,3,4] 55,.face (m := 5) 0 ![0,1,2,3,4] 57,.face (m := 5) 0 ![0,1,2,3,4] 56,.face (m := 3) 0 ![0,1,3] 30,.face (m := 4) 0 ![0,1,3,4] 82,.face (m := 4) 0 ![0,1,3,4] 85,.face (m := 4) 0 ![0,1,3,4] 84,.face (m := 4) 0 ![0,1,3,4] 83,.face (m := 5) 1 ![0,1,5,3,4] 54,.face (m := 5) 1 ![0,1,5,3,4] 55,.basic (.ccf 0 ![3,0,1])],⟨1,![(table [(1,17)]),(table [(1,0)]),(table [(2,1)]),(table [(1,130)]),(table [(2,82),(1,145),(1,322),(2,385)]),(table [(1,65)]),(table [(1,81),(1,145)]),(table [(1,81),(1,258)]),(table [(1,321)]),(table [(1,17)]),(table [(1,146)])],0⟩,[table [(1,0),(1,256)]],![3,3,2,2,2,2],13⟩,
  .direct ⟨![.face (m := 5) 0 ![0,1,2,3,5] 58],⟨1,![(table [(1,0)])],0⟩,[table [(1,0),(1,4)],table [(1,0),(1,4)],table [(1,0),(1,1),(1,16),(1,17),(1,64),(1,65),(1,80),(1,256),(1,320),(1,1024),(1,1025),(1,1280)]],![3,3,2,2,2,2],13⟩]

private abbrev test8 (i : Fin 4) : Prop :=
  (rules8 i).check (axes (indices8 i)) (terms (indices8 i)) = true

private theorem verify8_0 : test8 0 := by decide +kernel

private theorem verify8_1 : test8 1 := by decide +kernel

private theorem verify8_2 : test8 2 := by decide +kernel

private theorem verify8_3 : test8 3 := by decide +kernel

private theorem verify8 (i : Fin 4) : test8 i := by
  fin_cases i
  · exact verify8_0
  · exact verify8_1
  · exact verify8_2
  · exact verify8_3

theorem signs8 (i : Fin 4) : PositiveOnBudget (axes (indices8 i)) (terms (indices8 i)) :=
  (rules8 i).positive _ _ (verify8 i)

end OMA.MDO4.RecursiveCatalogData
