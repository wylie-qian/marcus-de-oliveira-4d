import MDO4.PrincipalCrossedCatalogCone
import MDO4.SixSectionData

/-! Nonnegative cost cones for the sparse catalog, with no proper-face assumptions. -/
namespace OMA.MDO4.SparseCatalogCosts

open RecursiveSectionCatalog (Library Rule empty)
open RecursiveSectionProgram (table)
open SectionFactorBudget (PositiveOnBudget)
open SixSectionData (axes terms)

private def lib : Library := empty

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
theorem row12 : PositiveOnBudget (axes 12) (terms 12) :=
  RecursiveSectionProgram.Easy.positive _ _ (.principal 0 1 2) (by decide +kernel)

private def rule13 : Rule lib 6 :=
  .direct ⟨![.basic (.slack 0 1),.basic (.ccf 8 ![5,3,4]),.product (.basic (.slack 0 1)) (.basic (.ccf 8 ![5,3,4]))],⟨1,![(table [(1,277),(1,1045),(1,1301)]),(table [(1,4),(1,16),(1,20)]),(table [(1,0),(1,256),(1,1024),(1,1280)])],0⟩,[table [(1,0),(1,64)],table [(1,0),(1,64)],table [(1,0),(1,1),(1,4),(1,16),(1,20)]],![2,2,3,3,3,2],12⟩

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem check13 : rule13.check (axes 13) (terms 13) = true := by
  decide +kernel

theorem row13 : PositiveOnBudget (axes 13) (terms 13) :=
  PrincipalCrossedCatalogCone.positive _ _ rule13 check13 (by decide +kernel)

private def rule15 : Rule lib 6 :=
  .direct ⟨![.basic (.slack 0 1),.basic (.dcf 16 ![0,4,5])],⟨1,![(table [(1,0),(1,256),(1,257),(1,260),(1,272),(1,273),(1,276),(1,1024),(1,1028),(1,1040),(1,1044),(1,1280),(1,1284),(1,1296)]),(table [(1,4),(1,20)])],0⟩,[table [(1,0),(1,1),(1,4)],table [(1,0),(1,16)],table [(1,0),(1,64)],table [(1,0),(1,64)]],![2,2,3,3,3,2],13⟩

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem check15 : rule15.check (axes 15) (terms 15) = true := by
  decide +kernel

theorem row15 : PositiveOnBudget (axes 15) (terms 15) :=
  PrincipalCrossedCatalogCone.positive _ _ rule15 check15 (by decide +kernel)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
theorem row16 : PositiveOnBudget (axes 16) (terms 16) :=
  RecursiveSectionProgram.Easy.positive _ _ (.principal 0 1 2) (by decide +kernel)

private def rule19 : Rule lib 6 :=
  .direct ⟨![.basic (.slack 0 1),.basic (.dcf 2 ![1,2,5])],⟨1,![(table [(1,0),(1,4),(1,69),(1,256),(1,260),(1,320),(1,1024),(1,1025),(1,1028),(1,1029),(1,1088),(1,1280),(1,1284),(1,1344)]),(table [(1,4),(1,64)])],0⟩,[table [(1,0),(1,16)],table [(1,0),(1,16)],table [(1,0),(1,1),(1,4),(1,5),(1,64)]],![2,2,3,3,2,2],12⟩

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem check19 : rule19.check (axes 19) (terms 19) = true := by
  decide +kernel

theorem row19 : PositiveOnBudget (axes 19) (terms 19) :=
  PrincipalCrossedCatalogCone.positive _ _ rule19 check19 (by decide +kernel)

private def rule20 : Rule lib 6 :=
  .direct ⟨![.basic (.slack 0 1),.basic (.dcf 10 ![1,3,5])],⟨1,![(table [(1,0),(1,256),(1,272),(1,1024),(1,1025),(1,1040),(1,1280),(1,1296)]),(table [(1,16)])],0⟩,[table [(1,0),(1,1),(1,16)],table [(1,0),(1,4),(1,64)],table [(1,0),(1,4),(1,64)]],![2,2,3,3,2,2],11⟩

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem check20 : rule20.check (axes 20) (terms 20) = true := by
  decide +kernel

theorem row20 : PositiveOnBudget (axes 20) (terms 20) :=
  PrincipalCrossedCatalogCone.positive _ _ rule20 check20 (by decide +kernel)

private def rule27 : Rule lib 6 :=
  .direct ⟨![.basic (.slack 0 1),.basic (.dcf 0 ![0,2,5])],⟨1,![(table [(1,0),(1,256),(1,257),(1,272),(1,273),(1,320),(1,336),(1,1024),(1,1040),(1,1088),(1,1104),(1,1280),(1,1296),(1,1344)]),(table [(1,64),(1,80)])],0⟩,[table [(1,0),(1,1),(1,64)],table [(1,0),(1,4)],table [(1,0),(1,4)],table [(1,0),(1,16)]],![2,2,3,3,2,2],12⟩

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem check27 : rule27.check (axes 27) (terms 27) = true := by
  decide +kernel

theorem row27 : PositiveOnBudget (axes 27) (terms 27) :=
  PrincipalCrossedCatalogCone.positive _ _ rule27 check27 (by decide +kernel)

private def rule29 : Rule lib 6 :=
  .direct ⟨![.basic (.slack 0 1),.basic (.dcf 0 ![0,2,4]),.basic (.dcf 2 ![1,2,5]),.product (.basic (.slack 0 1)) (.basic (.slack 0 1)),.product (.basic (.slack 0 1)) (.basic (.dcf 0 ![0,2,4])),.product (.basic (.dcf 0 ![0,2,4])) (.basic (.dcf 0 ![0,2,4])),.product (.basic (.dcf 0 ![0,2,4])) (.basic (.dcf 2 ![1,2,5])),.product (.basic (.slack 0 1)) (.product (.basic (.dcf 0 ![0,2,4])) (.basic (.dcf 2 ![1,2,5])))],⟨2,![(table [(2,0),(2,1),(4,5),(2,6),(2,9),(2,197),(2,256),(4,260),(2,261),(2,264),(2,265),(2,272),(4,276),(2,277),(2,280),(2,281),(4,320),(4,324),(4,336),(4,340),(2,384),(2,400),(2,1024),(4,1025),(2,1026),(2,1029),(2,1030),(2,1040),(4,1041),(2,1042),(2,1045),(2,1046),(4,1088),(4,1089),(4,1104),(4,1105),(2,1152),(2,1168),(2,1280),(2,1281),(2,1284),(2,1285),(2,1296),(2,1297),(2,1300),(2,1301),(4,1344),(2,1345),(2,1348),(2,1360),(2,1408)]),(table [(2,5),(2,68),(2,84),(2,85),(2,144),(2,1297),(2,1349)]),(table [(1,1),(2,5),(1,64),(2,65),(2,81),(2,85),(2,144),(1,321),(2,1300),(2,2057)]),(table [(1,138)]),(table [(2,0)]),(table [(1,514)]),(table [(2,64)]),(table [(2,5)])],0⟩,[table [(1,0),(1,16)]],![2,2,3,3,2,2],12⟩

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem check29 : rule29.check (axes 29) (terms 29) = true := by
  decide +kernel

theorem row29 : PositiveOnBudget (axes 29) (terms 29) :=
  PrincipalCrossedCatalogCone.positive _ _ rule29 check29 (by decide +kernel)

private def rule30 : Rule lib 6 :=
  .direct ⟨![.basic (.slack 0 1),.basic (.dcf 0 ![0,2,4]),.basic (.dcf 20 ![1,3,5])],⟨1,![(table [(1,0),(1,5),(1,256),(1,260),(1,272),(1,276),(1,320),(1,336),(1,1024),(1,1025),(1,1040),(1,1088),(1,1089),(1,1104),(1,1280),(1,1296),(1,1344)]),(table [(1,64),(1,65),(1,80),(1,257)]),(table [(1,16),(1,20),(1,80),(1,1028)])],0⟩,[table [(1,0),(1,1),(1,16)],table [(1,0),(1,4),(1,64)]],![2,2,3,3,2,2],11⟩

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem check30 : rule30.check (axes 30) (terms 30) = true := by
  decide +kernel

theorem row30 : PositiveOnBudget (axes 30) (terms 30) :=
  PrincipalCrossedCatalogCone.positive _ _ rule30 check30 (by decide +kernel)

end OMA.MDO4.SparseCatalogCosts
