import MDO4.PrincipalCrossedCatalog2Data
import MDO4.SixSectionData

/-! Original-coordinate sections using one common strict budget checker. -/

namespace OMA.MDO4.PrincipalCrossedCatalog2

open RecursiveSectionCatalog
open RecursiveSectionProgram (Prefix table repeated)
open SectionFactorBudget (PositiveOnBudget)

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0

open SixSectionData (axes terms)

def indices0 : Fin 5 → Fin 103 := ![14,18,23,25,31]

def rules0 : Fin 5 → Rule lib 6 := ![
  .direct ⟨![.face (m := 3) 0 ![0,1,2] 4,.face (m := 4) 0 ![0,1,2,3] 1,.face (m := 4) 0 ![0,1,2,3] 2,.face (m := 4) 0 ![0,1,2,3] 4,.face (m := 4) 0 ![0,1,2,3] 3,.face (m := 4) 0 ![0,1,2,3] 5,.face (m := 4) 2 ![1,0,2,4] 0,.face (m := 4) 0 ![0,1,2,5] 7,.face (m := 3) 7 ![0,1,3] 1,.face (m := 3) 7 ![0,1,3] 3,.face (m := 3) 7 ![0,1,3] 5,.face (m := 4) 7 ![0,1,3,5] 7,.face (m := 3) 13 ![1,0,4] 2,.face (m := 3) 0 ![0,1,5] 7,.face (m := 4) 0 ![0,2,3,5] 9,.face (m := 4) 0 ![0,2,3,5] 10,.face (m := 4) 0 ![0,2,4,5] 11,.face (m := 4) 2 ![1,2,3,5] 13,.face (m := 4) 12 ![4,2,3,5] 15,.face (m := 4) 12 ![4,2,3,5] 14,.face (m := 3) 0 ![2,3,5] 10,.face (m := 3) 0 ![2,3,5] 8,.face (m := 3) 0 ![2,3,5] 9,.face (m := 3) 0 ![2,3,5] 11,.basic (.dcf 0 ![0,2,5]),.basic (.dcf 6 ![0,3,5]),.face (m := 5) 0 ![0,1,2,3,5] 0,.face (m := 5) 2 ![1,0,2,4,5] 1,.face (m := 3) 7 ![0,1,3] 0,.face (m := 4) 7 ![0,1,3,5] 6,.face (m := 3) 0 ![0,1,5] 6,.face (m := 4) 0 ![0,2,3,5] 8,.face (m := 4) 2 ![1,2,3,5] 12],⟨283,![(table [(158,277)]),(table [(255,261)]),(table [(78,5)]),(table [(14,20)]),(table [(6,68)]),(table [(249,4)]),(table [(4,21)]),(table [(14,4),(10,20)]),(table [(7,325)]),(table [(3,5)]),(table [(2,132)]),(table [(8,4),(10,68)]),(table [(20,37)]),(table [(2,260),(76,324)]),(table [(4,20)]),(table [(249,4)]),(table [(26,260)]),(table [(10,1044)]),(table [(4,1028)]),(table [(30,1028)]),(table [(28,1092)]),(table [(2,1092)]),(table [(12,5),(239,1029)]),(table [(20,4)]),(table [(6,69),(163,100),(14,101),(4,132),(4,1029),(24,1380)]),(table [(10,21),(10,36),(4,85),(12,149),(30,1285),(46,1364)]),(table [(283,0),(12,4)]),(table [(8,20),(2,68)]),(table [(89,262)]),(table [(4,132)]),(table [(158,261)]),(table [(2,68),(50,260)]),(table [(2,1108)])],0⟩,[table [(1,0),(1,4)]],![2,2,3,3,3,2],21⟩,
  .elementary (.principal 0 1 2),
  .direct ⟨![.face (m := 5) 2 ![1,0,2,5,4] 4],⟨1,![(table [(1,0)])],0⟩,[table [(1,0),(1,1),(1,64)],table [(1,0),(1,4)],table [(1,0),(1,16)],table [(1,0),(1,16)]],![2,2,3,3,2,2],12⟩,
  .factored (repeated 2 (table [(1,0),(1,1)]) ++ repeated 1 (table [(1,0),(1,4),(1,16),(1,64),(1,80)]) ++ repeated 1 (table [(1,0),(1,16),(1,64),(1,80),(-1,1280)]) (.principal 0 1 1)) ⟨![.face (m := 5) 0 ![0,1,2,3,4] 2],⟨1,![(table [(1,0)])],0⟩,[],(fun _ => 0),0⟩,
  .direct ⟨![.face (m := 5) 0 ![0,1,2,3,5] 3],⟨1,![(table [(1,0)])],0⟩,[table [(1,0),(1,4)],table [(1,0),(1,4)],table [(1,0),(1,1),(1,16),(1,17),(1,64)]],![2,2,3,2,2,2],11⟩]

private abbrev test0 (i : Fin 5) : Prop :=
  (rules0 i).check (axes (indices0 i)) (terms (indices0 i)) = true

private theorem verify0_0 : test0 0 := by decide +kernel

private theorem verify0_1 : test0 1 := by decide +kernel

private theorem verify0_2 : test0 2 := by decide +kernel

private theorem verify0_3 : test0 3 := by decide +kernel

private theorem verify0_4 : test0 4 := by decide +kernel

private theorem verify0 (i : Fin 5) : test0 i := by
  fin_cases i
  · exact verify0_0
  · exact verify0_1
  · exact verify0_2
  · exact verify0_3
  · exact verify0_4

theorem signs0 (i : Fin 5) : PositiveOnBudget (axes (indices0 i)) (terms (indices0 i)) :=
  (rules0 i).positive _ _ (verify0 i)

end OMA.MDO4.PrincipalCrossedCatalog2
