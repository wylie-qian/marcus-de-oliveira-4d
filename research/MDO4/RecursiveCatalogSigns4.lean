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

def indices4 : Fin 5 → Fin 103 := ![44,50,51,55,59]

def rules4 : Fin 5 → Rule lib 6 := ![
  .direct ⟨![.face (m := 5) 7 ![0,1,3,4,5] 19],⟨1,![(table [(1,0)])],0⟩,[table [(1,0),(1,64)],table [(1,0),(1,64)],table [(1,0),(1,1),(1,4),(1,5),(1,16),(1,17),(1,20)]],![2,2,2,2,2,2],12⟩,
  .direct ⟨![.face (m := 5) 0 ![0,1,2,4,5] 29,.face (m := 4) 12 ![3,1,2,5] 71,.face (m := 3) 0 ![1,2,5] 30,.face (m := 3) 0 ![1,2,5] 32,.basic (.dcf 6 ![0,2,5])],⟨2,![(table [(2,0),(2,16)]),(table [(1,1040)]),(table [(1,1297)]),(table [(1,1041),(2,1045)]),(table [(2,341),(2,345),(2,596)])],0⟩,[table [(1,0),(1,16)]],![2,3,3,3,2,2],14⟩,
  .direct ⟨![.face (m := 5) 0 ![0,1,2,3,5] 22],⟨1,![(table [(1,0)])],0⟩,[table [(1,0),(1,1),(1,16)],table [(1,0),(1,4),(1,256)],table [(1,0),(1,4),(1,256)],table [(1,0),(1,16)],table [(1,0),(1,64)],table [(1,0),(1,64)]],![2,3,3,3,2,2],14⟩,
  .direct ⟨![.face (m := 5) 17 ![0,3,2,5,4] 37],⟨1,![(table [(1,0)])],0⟩,[table [(1,0),(1,256)],table [(1,0),(1,256)],table [(1,0),(1,1),(1,4),(1,5),(1,16),(1,64),(1,65),(1,80)]],![2,3,3,3,2,2],13⟩,
  .elementary .coefficients]

private abbrev test4 (i : Fin 5) : Prop :=
  (rules4 i).check (axes (indices4 i)) (terms (indices4 i)) = true

private theorem verify4_0 : test4 0 := by decide +kernel

private theorem verify4_1 : test4 1 := by decide +kernel

private theorem verify4_2 : test4 2 := by decide +kernel

private theorem verify4_3 : test4 3 := by decide +kernel

private theorem verify4_4 : test4 4 := by decide +kernel

private theorem verify4 (i : Fin 5) : test4 i := by
  fin_cases i
  · exact verify4_0
  · exact verify4_1
  · exact verify4_2
  · exact verify4_3
  · exact verify4_4

theorem signs4 (i : Fin 5) : PositiveOnBudget (axes (indices4 i)) (terms (indices4 i)) :=
  (rules4 i).positive _ _ (verify4 i)

end OMA.MDO4.RecursiveCatalogData
