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

def indices3 : Fin 6 → Fin 103 := ![34,36,37,39,40,43]

def rules3 : Fin 6 → Rule lib 6 := ![
  .direct ⟨![.face (m := 3) 0 ![0,1,2] 1,.face (m := 3) 0 ![0,1,2] 6,.face (m := 4) 0 ![0,1,2,3] 9,.face (m := 4) 0 ![0,1,2,3] 8,.face (m := 3) 0 ![0,1,3] 14,.face (m := 3) 0 ![0,1,3] 12,.face (m := 3) 0 ![0,1,3] 16,.face (m := 3) 0 ![0,1,3] 10,.face (m := 3) 0 ![0,1,3] 15,.face (m := 3) 0 ![0,1,3] 13,.face (m := 4) 0 ![0,1,3,4] 21,.face (m := 4) 0 ![0,1,3,4] 22,.face (m := 4) 0 ![0,1,3,4] 24,.face (m := 4) 2 ![1,0,3,5] 21,.face (m := 4) 2 ![1,0,3,5] 22,.face (m := 4) 2 ![1,0,3,5] 24,.face (m := 3) 0 ![0,1,4] 19,.face (m := 3) 0 ![0,1,4] 21,.face (m := 4) 0 ![0,1,4,5] 34,.face (m := 3) 2 ![1,0,5] 19,.face (m := 3) 2 ![1,0,5] 21,.basic (.dcf 0 ![0,2,4]),.basic (.dcf 2 ![1,2,5]),.cff false 1 ![2,4,3],.cff false 3 ![2,5,3],.cff false 0 ![2,4,5],.face (m := 5) 0 ![0,1,2,3,4] 6,.face (m := 5) 2 ![1,0,2,3,5] 6,.face (m := 4) 0 ![0,1,2,4] 13,.face (m := 5) 0 ![0,1,2,4,5] 10,.face (m := 4) 2 ![1,0,2,5] 13,.face (m := 3) 0 ![0,1,4] 18,.face (m := 4) 0 ![0,1,4,5] 33,.face (m := 3) 2 ![1,0,5] 18],⟨28,![(table [(1,81)]),(table [(4,17)]),(table [(4,17)]),(table [(8,20),(1,1041)]),(table [(13,340)]),(table [(9,1105)]),(table [(18,81),(15,84)]),(table [(6,26),(6,280),(1,281),(6,1042),(1,1046)]),(table [(28,82),(1,276)]),(table [(28,88)]),(table [(4,17),(11,276)]),(table [(6,17),(11,18)]),(table [(16,17)]),(table [(11,1041)]),(table [(6,20),(11,24)]),(table [(16,20)]),(table [(2,17),(11,18)]),(table [(11,17)]),(table [(6,16)]),(table [(2,20),(11,24)]),(table [(11,20)]),(table [(28,20),(21,21),(17,36),(12,37),(5,80),(28,84)]),(table [(28,17),(21,21),(17,33),(12,37),(5,80),(28,81)]),(table [(11,1044),(2,1045)]),(table [(11,273),(2,277)]),(table [(35,273),(28,277),(14,289),(35,1044),(28,1045),(14,1060)]),(table [(14,16)]),(table [(14,16)]),(table [(9,16)]),(table [(28,0)]),(table [(9,16)]),(table [(3,17),(11,276)]),(table [(4,16),(20,80)]),(table [(7,20),(11,1041)])],0⟩,[],![2,2,3,2,2,2],16⟩,
  .elementary (.principal 0 1 2),
  .direct ⟨![.face (m := 4) 0 ![0,1,2,3] 11,.face (m := 4) 0 ![0,1,2,3] 12,.face (m := 5) 0 ![0,1,2,4,5] 9,.face (m := 3) 7 ![0,1,3] 10,.face (m := 3) 7 ![0,1,3] 13,.basic (.dcf 0 ![0,2,4])],⟨1,![(table [(1,1302)]),(table [(1,1045)]),(table [(1,0),(2,16),(1,32)]),(table [(1,1306)]),(table [(1,1049)]),(table [(1,1109),(1,1110),(1,1125),(1,1126)])],0⟩,[],![2,2,3,2,2,2],12⟩,
  .direct ⟨![.face (m := 5) 0 ![0,1,2,4,5] 11],⟨1,![(table [(1,0)])],0⟩,[table [(1,0),(1,1)],table [(1,0),(1,4),(1,64)],table [(1,0),(1,16)],table [(1,0),(1,16)]],![2,2,3,2,2,2],12⟩,
  .direct ⟨![.face (m := 5) 10 ![1,0,3,5,4] 19],⟨1,![(table [(1,0)])],0⟩,[table [(1,0),(1,64)],table [(1,0),(1,64)],table [(1,0),(1,1),(1,4),(1,5),(1,16),(1,17),(1,20)]],![2,2,3,2,2,2],12⟩,
  .direct ⟨![.face (m := 3) 0 ![0,1,2] 14,.face (m := 3) 0 ![0,1,2] 15,.face (m := 4) 0 ![0,1,2,3] 18,.face (m := 4) 0 ![0,1,2,3] 20,.face (m := 4) 0 ![0,1,2,3] 17,.face (m := 4) 0 ![0,1,2,3] 19,.face (m := 5) 0 ![0,1,2,3,4] 12,.face (m := 5) 0 ![0,1,2,3,4] 16,.face (m := 5) 0 ![0,1,2,3,4] 14,.face (m := 5) 0 ![0,1,2,3,4] 13,.face (m := 5) 0 ![0,1,2,3,4] 17,.face (m := 5) 0 ![0,1,2,3,4] 15,.face (m := 5) 16 ![0,1,3,2,5] 12,.face (m := 5) 16 ![0,1,3,2,5] 16,.face (m := 5) 16 ![0,1,3,2,5] 14,.face (m := 5) 16 ![0,1,3,2,5] 13,.face (m := 5) 16 ![0,1,3,2,5] 17,.face (m := 5) 16 ![0,1,3,2,5] 15,.face (m := 4) 0 ![0,1,2,4] 21,.face (m := 4) 0 ![0,1,2,4] 22,.face (m := 4) 0 ![0,1,2,4] 23,.face (m := 4) 23 ![0,1,2,5] 21,.face (m := 4) 23 ![0,1,2,5] 22,.face (m := 4) 23 ![0,1,2,5] 23,.face (m := 3) 7 ![0,1,3] 15,.face (m := 3) 7 ![0,1,3] 11,.face (m := 4) 7 ![0,1,3,4] 22,.face (m := 4) 16 ![0,1,3,5] 21,.face (m := 4) 16 ![0,1,3,5] 22,.face (m := 3) 0 ![0,1,4] 19,.face (m := 4) 0 ![0,1,4,5] 27,.face (m := 4) 0 ![0,1,4,5] 26,.face (m := 4) 0 ![0,1,4,5] 28,.face (m := 3) 16 ![0,1,5] 19,.face (m := 5) 0 ![0,1,2,4,5] 18,.face (m := 5) 7 ![0,1,3,4,5] 18,.face (m := 3) 0 ![0,1,4] 18,.face (m := 4) 0 ![0,1,4,5] 25,.face (m := 3) 16 ![0,1,5] 18],⟨528,![(table [(169,102),(179,105),(174,150),(6,153)]),(table [(132,74),(216,86)]),(table [(180,22),(150,25),(132,70),(330,73)]),(table [(198,21)]),(table [(264,69)]),(table [(66,69)]),(table [(29,21),(283,84)]),(table [(3,17),(44,20)]),(table [(66,65),(132,68)]),(table [(3,17)]),(table [(3,16)]),(table [(66,64)]),(table [(100,21),(88,24),(132,69),(69,81),(91,84)]),(table [(132,68)]),(table [(236,20)]),(table [(181,80)]),(table [(132,64)]),(table [(146,16)]),(table [(216,82)]),(table [(81,80),(300,81)]),(table [(3,16)]),(table [(4,88)]),(table [(8,84)]),(table [(2,16)]),(table [(132,26),(48,89)]),(table [(528,1098)]),(table [(60,80),(60,81)]),(table [(44,88)]),(table [(30,80),(72,84)]),(table [(3,34)]),(table [(6,17),(66,65),(289,96),(66,129),(66,144)]),(table [(16,20),(12,36),(178,144)]),(table [(374,16),(115,32),(330,64),(1056,80),(66,128)]),(table [(2,40)]),(table [(264,0)]),(table [(264,0)]),(table [(3,98),(166,101),(174,149)]),(table [(349,97),(174,148)]),(table [(183,101),(2,152)])],0⟩,[table [(1,0),(1,256)]],![2,2,2,2,2,2],21⟩]

private abbrev test3 (i : Fin 6) : Prop :=
  (rules3 i).check (axes (indices3 i)) (terms (indices3 i)) = true

private theorem verify3_0 : test3 0 := by decide +kernel

private theorem verify3_1 : test3 1 := by decide +kernel

private theorem verify3_2 : test3 2 := by decide +kernel

private theorem verify3_3 : test3 3 := by decide +kernel

private theorem verify3_4 : test3 4 := by decide +kernel

private theorem verify3_5 : test3 5 := by decide +kernel

private theorem verify3 (i : Fin 6) : test3 i := by
  fin_cases i
  · exact verify3_0
  · exact verify3_1
  · exact verify3_2
  · exact verify3_3
  · exact verify3_4
  · exact verify3_5

theorem signs3 (i : Fin 6) : PositiveOnBudget (axes (indices3 i)) (terms (indices3 i)) :=
  (rules3 i).positive _ _ (verify3 i)

end OMA.MDO4.RecursiveCatalogData
