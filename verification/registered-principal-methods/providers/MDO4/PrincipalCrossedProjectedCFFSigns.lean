import MDO4.PrincipalCrossedProjectedCone
import MDO4.SixSectionData

/-! Positive dense sections from finite true-cost cones. -/
namespace OMA.MDO4.PrincipalCrossedProjectedCFF

open CompactChamberTable (Certificate constTable)
open PrincipalCrossedProjectedCone (Guard check positive directCheck positive_direct)
open SectionFactorBudget (PositiveOnBudget)
open SixSectionData (axes terms)

set_option Elab.async false
set_option maxRecDepth 180000
set_option maxHeartbeats 240000000

private def denominatorTable : List (SectionPolynomial.Term 6) :=
  [⟨1, ![0,0,0,0,0,0]⟩, ⟨1, ![1,1,0,0,0,0]⟩]

private def atom33_4153 : Guard (axes 33) 1 :=
  Guard.dcf 0 ⟨![0,2,4], (by decide +kernel)⟩ (by decide +kernel) (by decide +kernel)

private def atom33_8346 : Guard (axes 33) 1 :=
  Guard.dff false 0 ⟨![0,4,5], (by decide +kernel)⟩ (by decide +kernel) (by decide +kernel)

private def atom33_17273 : Guard (axes 33) 1 :=
  Guard.cff false 1 ⟨![2,4,3], (by decide +kernel)⟩ (by decide +kernel) (by decide +kernel)

private def atom33_108346 : Guard (axes 33) 1 :=
  Guard.dff true 0 ⟨![0,4,5], (by decide +kernel)⟩ (by decide +kernel) (by decide +kernel)

private def atom33_117273 : Guard (axes 33) 1 :=
  Guard.cff true 1 ⟨![2,4,3], (by decide +kernel)⟩ (by decide +kernel) (by decide +kernel)

private def guards33 : Fin 13 → Guard (axes 33) 1 :=
  ![(atom33_4153),(atom33_8346),(atom33_108346),(atom33_17273),(atom33_117273),((atom33_4153).mul atom33_8346),((atom33_4153).mul atom33_108346),((atom33_4153).mul atom33_17273),((atom33_8346).mul atom33_108346),((atom33_8346).mul atom33_17273),((atom33_8346).mul atom33_117273),((atom33_108346).mul atom33_17273),((atom33_17273).mul atom33_17273)]

private def certificate33 : Certificate 6 13 :=
  ⟨(terms 33), constTable 240, ![(ProjectiveSection.natTable 16 [1006706688,4027650304,4026532352,8054112768,4028629504,4028698625,4027650305,4028698881,4529918225,10570764561,2518749457,4026605841,11072963089,17617125905,8055161361,5033234961,6544232977,1007747090,7048597522,504434962,9061863698,7549813026,4799398178,2619412770,2516656418,14596178466,20905460258,4028629538,9563083298,3255898658,4028698659,10068496675,9395306803,1343291699,11408507443,5369758259,4697690675,2685473331,4026597700,4026532420]),(ProjectiveSection.natTable 16 [4027650304,4027650560,2014380048,1510015505,3021013521,1007751697,2014380065,1007747361,5771428386,2014380578,1007747378,4027646003,671154739,4027646020]),(ProjectiveSection.natTable 16 [1007685632,1006702592,2014384128,1007747088,1007747344,2769359120,4026605840,1007681553,1006698513,1007751185,1511063825,6794842385,9060815121,6040911905,369164577,1209073953,202445089,1510023457,9059696674,10067378210,9059762210,2014380066,1007685666,503382306,1007747362,13589614882,15100612898,4027646002,335610162,3021013298,3020948018,16106127411,20133707827,16106192947,8054177843,4027584563,7047479603,1006698803,10066399539,6040916275,2014384691,10066329668,12080644164,10066395204,4027646020,2014318660,4027580740,2013335876,2013266005,2014314581,2013331541]),(ProjectiveSection.natTable 16 [3019968513,4027650049,8053133330,8556449827,1007751203,2013335604,671093044]),(ProjectiveSection.natTable 16 [251658258,2267021330,2248146979,606076963,3019898932,671158324,2013265989]),(ProjectiveSection.natTable 16 [4026532096,4027580672,4026536192,9563013393,2014314769]),(ProjectiveSection.natTable 16 [1509949712,3020947728,7046431009,2014314785,2013266226]),(ProjectiveSection.natTable 16 [5033165073,6544163089,9563013410,3255828770,4697620787,2685403443]),(ProjectiveSection.natTable 16 [1006632976]),(ProjectiveSection.natTable 16 [4027580673]),(ProjectiveSection.natTable 16 [1275068450,1342177331]),(ProjectiveSection.natTable 16 [4026531840,4027580416,17112760337,17113808913,2516582673,4530897169,3826254113,23152558114,22146973730,2516582690,5034213666,12079595571,8054112307,2014314803,2013265988]),(ProjectiveSection.natTable 16 [4026531858,2516582435,1342177332])], (List.replicate 1 denominatorTable),
    0, ![10,9,3,2,2,2], 24⟩

private theorem checked33 : check 0 9 guards33 certificate33 = true := by
  decide +kernel

private theorem row33 : PositiveOnBudget (axes 33) (terms 33) :=
  positive 0 (by decide) (by decide +kernel) (by decide +kernel)
    9 guards33 certificate33 checked33

private def atom34_31 : Guard (axes 34) 3 :=
  Guard.slack 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def atom34_4153 : Guard (axes 34) 3 :=
  Guard.dcf 0 ⟨![0,2,4], (by decide +kernel)⟩ (by decide +kernel) (by decide +kernel)

private def atom34_4411 : Guard (axes 34) 3 :=
  Guard.dcf 2 ⟨![1,2,5], (by decide +kernel)⟩ (by decide +kernel) (by decide +kernel)

private def guards34 : Fin 9 → Guard (axes 34) 3 :=
  ![(atom34_31),(atom34_4153),(atom34_4411),((atom34_31).mul atom34_31),((atom34_31).mul atom34_4153),((atom34_31).mul atom34_4411),((atom34_4153).mul atom34_4153),((atom34_4153).mul atom34_4411),(((atom34_31).mul atom34_4153).mul atom34_4411)]

private def certificate34 : Certificate 6 9 :=
  ⟨(terms 34), constTable 2, ![(ProjectiveSection.natTable 16 [33554432,34603008,68222976,35717120,34734080,67112960,68161536,67178496,135335936,69275648,68292608,33562624,34611200,33628160,68231168,35725312,34742272,35790848,35655936,33689856,35660032,33693952,34669312,33554448,67174416,34668560,33685520,34734096,67112976,134287376,68227088,67244048,68292624,33562640,67182608,34676752,33693712,34742288,67109136,67174672,67113232,67178768,33554960,33554433,68157441,35651585,34668545,35717121,67112961,135270401,69210113,68227073,69275649,33562625,68165633,35659777,34676737,35725313,67109121,68157697,67113217,68161793,33554945,33554449,34603025,33619985,34668561,67112977,68161553,67178513,68227089,33562641,34611217,33628177,34676753,67109137,34603281,33620241,67113233,34607377,33624337,33554961]),(ProjectiveSection.natTable 16 [34668544,33624064,68227072,33628160,34676736,33620224,33558784,33624320,35721248,34668817]),(ProjectiveSection.natTable 16 [17825792,34668544,34607104,68227072,34611200,34676736,16777472,34603264,33558784,34607360,17826064,34734082,34738178]),(ProjectiveSection.natTable 16 [19005952]),(ProjectiveSection.natTable 16 [33554432,35721216]),(ProjectiveSection.natTable 16 [34738176]),(ProjectiveSection.natTable 16 [18874400]),(ProjectiveSection.natTable 16 [33554688]),(ProjectiveSection.natTable 16 [34668544])], [],
    0, ![2,2,3,2,2,2], 12⟩

private theorem checked34 : directCheck guards34 certificate34 = true := by
  decide +kernel

private theorem row34 : PositiveOnBudget (axes 34) (terms 34) :=
  positive_direct guards34 certificate34 checked34

def indices0 : Fin 2 → Fin 103 := ![33,34]

theorem signs0 (i : Fin 2) : PositiveOnBudget (axes (indices0 i)) (terms (indices0 i)) := by
  fin_cases i
  · exact row33
  · exact row34

end OMA.MDO4.PrincipalCrossedProjectedCFF
