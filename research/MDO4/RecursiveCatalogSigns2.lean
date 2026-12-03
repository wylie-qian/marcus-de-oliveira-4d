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

def indices2 : Fin 6 → Fin 103 := ![27,29,30,31,32,33]

def rules2 : Fin 6 → Rule lib 6 := ![
  .direct ⟨![.face (m := 5) 0 ![0,1,2,3,5] 5],⟨1,![(table [(1,0)])],0⟩,[table [(1,0),(1,1),(1,64)],table [(1,0),(1,4)],table [(1,0),(1,4)],table [(1,0),(1,16)]],![2,2,3,3,2,2],13⟩,
  .direct ⟨![.face (m := 3) 0 ![0,1,2] 8,.face (m := 3) 0 ![0,1,2] 2,.basic (.dcf 0 ![0,2,4]),.basic (.dcf 2 ![1,2,5]),.face (m := 5) 0 ![0,1,2,4,5] 10,.face (m := 3) 21 ![1,0,3] 0],⟨2,![(table [(2,21)]),(table [(1,273),(1,1044)]),(table [(1,144),(2,1300)]),(table [(1,144),(2,1297),(1,1360)]),(table [(2,0),(2,16)]),(table [(1,1172)])],0⟩,[table [(1,0),(1,16)]],![2,2,3,3,2,2],13⟩,
  .direct ⟨![.face (m := 3) 0 ![0,1,2] 1,.basic (.dcf 0 ![0,2,4]),.basic (.dcf 20 ![1,3,5]),.basic (.slack 0 1),.face (m := 4) 0 ![0,1,2,4] 13,.face (m := 4) 20 ![1,3,2,5] 39],⟨1,![(table [(1,1025)]),(table [(1,65),(1,257)]),(table [(1,16),(1,20),(1,1028)]),(table [(1,5),(1,1108)]),(table [(1,0),(1,16)]),(table [(1,80)])],0⟩,[table [(1,0),(1,1),(1,16)],table [(1,0),(1,4),(1,64)]],![2,2,3,3,2,2],12⟩,
  .direct ⟨![.face (m := 5) 0 ![0,1,2,3,5] 6],⟨1,![(table [(1,0)])],0⟩,[table [(1,0),(1,4)],table [(1,0),(1,4)],table [(1,0),(1,1),(1,16),(1,17),(1,64)]],![2,2,3,2,2,2],11⟩,
  .elementary (.principal 0 1 2),
  .direct ⟨![.face (m := 3) 0 ![0,1,2] 5,.face (m := 3) 0 ![0,1,2] 7,.face (m := 3) 0 ![0,1,2] 6,.face (m := 3) 0 ![0,1,2] 4,.face (m := 3) 0 ![0,1,2] 2,.face (m := 4) 0 ![0,1,2,3] 7,.face (m := 4) 0 ![0,1,2,3] 9,.face (m := 4) 0 ![0,1,2,3] 8,.face (m := 4) 0 ![0,1,2,3] 10,.face (m := 5) 0 ![0,1,2,3,5] 7,.face (m := 5) 0 ![0,1,2,3,5] 8,.face (m := 5) 0 ![0,1,2,4,5] 9,.face (m := 4) 0 ![0,1,2,5] 16,.face (m := 3) 0 ![0,1,3] 14,.face (m := 3) 0 ![0,1,3] 12,.face (m := 3) 0 ![0,1,3] 16,.face (m := 3) 0 ![0,1,3] 10,.face (m := 3) 0 ![0,1,3] 13,.face (m := 3) 0 ![0,1,3] 17,.face (m := 4) 0 ![0,1,3,4] 21,.face (m := 4) 0 ![0,1,3,4] 22,.face (m := 4) 23 ![0,1,3,5] 21,.face (m := 4) 23 ![0,1,3,5] 22,.face (m := 4) 23 ![0,1,3,5] 24,.face (m := 3) 0 ![0,1,4] 20,.face (m := 4) 0 ![0,1,4,5] 29,.face (m := 4) 0 ![0,1,4,5] 27,.face (m := 4) 0 ![0,1,4,5] 31,.face (m := 4) 0 ![0,1,4,5] 26,.face (m := 4) 0 ![0,1,4,5] 30,.face (m := 4) 0 ![0,1,4,5] 32,.face (m := 3) 16 ![0,1,5] 19,.face (m := 3) 16 ![0,1,5] 21,.face (m := 3) 0 ![0,4,5] 27,.basic (.dcf 0 ![0,2,4]),.basic (.dff 0 ![0,4,5]),.cff false 1 ![2,4,3],.basic (.slack 0 1),.face (m := 3) 0 ![0,1,2] 0,.face (m := 5) 0 ![0,1,2,3,4] 6,.face (m := 4) 0 ![0,1,2,4] 13,.face (m := 4) 0 ![0,1,2,5] 15,.face (m := 4) 0 ![0,1,4,5] 25,.face (m := 3) 0 ![0,2,4] 22,.face (m := 4) 0 ![0,2,4,5] 57],⟨59820,![(table [(2815,276)]),(table [(9544,20)]),(table [(603,276),(7292,277)]),(table [(2835,18)]),(table [(8146,20)]),(table [(1065,273),(1335,274)]),(table [(6532,276),(37223,277),(16268,278)]),(table [(11740,17),(8635,18),(17942,20)]),(table [(12805,22)]),(table [(5563,16),(1011,276)]),(table [(17942,16)]),(table [(59820,0)]),(table [(2583,16)]),(table [(6315,340)]),(table [(15321,1110)]),(table [(505,25)]),(table [(41878,280)]),(table [(59820,88),(46537,89)]),(table [(615,20),(46032,25),(23928,26)]),(table [(9056,277)]),(table [(270,273)]),(table [(11964,281)]),(table [(4836,276)]),(table [(28884,20)]),(table [(2835,38)]),(table [(11154,16),(46,81)]),(table [(11470,273),(2713,289)]),(table [(438,33)]),(table [(8146,272),(5563,288),(8416,336)]),(table [(9457,16),(5252,32),(35932,80)]),(table [(59820,16),(17942,32)]),(table [(20418,340)]),(table [(2835,20),(44499,80),(24941,84)]),(table [(12627,336)]),(table [(59820,20),(47015,21),(28757,36),(19782,37),(13715,81),(59820,84),(166177,85),(119640,86),(12805,1046)]),(table [(33732,144),(26088,1044),(34210,1045)]),(table [(17942,1044),(22534,1045)]),(table [(14602,281)]),(table [(13283,89),(17942,280)]),(table [(13121,16),(10016,17),(13283,21)]),(table [(2835,17)]),(table [(2145,276)]),(table [(12458,277)]),(table [(13121,36),(4221,37),(46699,80)]),(table [(12805,17)])],0⟩,[],![2,2,3,2,2,2],27⟩]

private abbrev test2 (i : Fin 6) : Prop :=
  (rules2 i).check (axes (indices2 i)) (terms (indices2 i)) = true

private theorem verify2_0 : test2 0 := by decide +kernel

private theorem verify2_1 : test2 1 := by decide +kernel

private theorem verify2_2 : test2 2 := by decide +kernel

private theorem verify2_3 : test2 3 := by decide +kernel

private theorem verify2_4 : test2 4 := by decide +kernel

private theorem verify2_5 : test2 5 := by decide +kernel

private theorem verify2 (i : Fin 6) : test2 i := by
  fin_cases i
  · exact verify2_0
  · exact verify2_1
  · exact verify2_2
  · exact verify2_3
  · exact verify2_4
  · exact verify2_5

theorem signs2 (i : Fin 6) : PositiveOnBudget (axes (indices2 i)) (terms (indices2 i)) :=
  (rules2 i).positive _ _ (verify2 i)

end OMA.MDO4.RecursiveCatalogData
