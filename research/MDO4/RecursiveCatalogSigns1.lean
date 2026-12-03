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

def indices1 : Fin 6 → Fin 103 := ![16,18,19,20,23,25]

def rules1 : Fin 6 → Rule lib 6 := ![
  .elementary (.principal 0 1 2),
  .elementary (.principal 0 1 2),
  .direct ⟨![.face (m := 5) 2 ![1,0,2,4,5] 6],⟨1,![(table [(1,0)])],0⟩,[table [(1,0),(1,16)],table [(1,0),(1,16)],table [(1,0),(1,1),(1,4),(1,5),(1,64)]],![2,2,3,3,2,2],12⟩,
  .direct ⟨![.face (m := 5) 7 ![0,1,3,2,5] 2],⟨1,![(table [(1,0)])],0⟩,[table [(1,0),(1,1),(1,16)],table [(1,0),(1,4),(1,64)],table [(1,0),(1,4),(1,64)]],![2,2,3,3,2,2],12⟩,
  .direct ⟨![.face (m := 5) 2 ![1,0,2,5,4] 11],⟨1,![(table [(1,0)])],0⟩,[table [(1,0),(1,1),(1,64)],table [(1,0),(1,4)],table [(1,0),(1,16)],table [(1,0),(1,16)]],![2,2,3,3,2,2],12⟩,
  .factored (repeated 2 (table [(1,0),(1,1)]) ++ repeated 1 (table [(1,0),(1,4),(1,16),(1,64),(1,80)]) ++ repeated 1 (table [(1,0),(1,16),(1,64),(1,80),(-1,1280)]) (.principal 0 1 1)) ⟨![.face (m := 5) 0 ![0,1,2,3,4] 3],⟨1,![(table [(1,0)])],0⟩,[],(fun _ => 0),0⟩]

private abbrev test1 (i : Fin 6) : Prop :=
  (rules1 i).check (axes (indices1 i)) (terms (indices1 i)) = true

private theorem verify1_0 : test1 0 := by decide +kernel

private theorem verify1_1 : test1 1 := by decide +kernel

private theorem verify1_2 : test1 2 := by decide +kernel

private theorem verify1_3 : test1 3 := by decide +kernel

private theorem verify1_4 : test1 4 := by decide +kernel

private theorem verify1_5 : test1 5 := by decide +kernel

private theorem verify1 (i : Fin 6) : test1 i := by
  fin_cases i
  · exact verify1_0
  · exact verify1_1
  · exact verify1_2
  · exact verify1_3
  · exact verify1_4
  · exact verify1_5

theorem signs1 (i : Fin 6) : PositiveOnBudget (axes (indices1 i)) (terms (indices1 i)) :=
  (rules1 i).positive _ _ (verify1 i)

end OMA.MDO4.RecursiveCatalogData
