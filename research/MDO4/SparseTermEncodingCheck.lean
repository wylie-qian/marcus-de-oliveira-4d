import MDO4.SparseTermEncoding
import MDO4.SixChamberFaces
import MDO4.SharedTailTables
import MDO4.SixTwoSingletonData

/-! End-to-end kernel comparisons for sparse terms and their finite generator indices. -/
namespace OMA.MDO4.SparseTermEncodingCheck

open SparseTermEncoding (decode same eq_of_same)

private def dictionary : Array (ℤ × ℤ) := #[(1, 1), (1, 2), (1, -1), (1, -2), (1, 3), (1, 4), (2, -1), (2, 1), (1, 6), (2, 2), (2, 3), (6, 1), (1, 8), (2, -2), (3, 1), (3, 3), (1, 9), (1, 11), (1, 12), (2, 6), (3, 2), (4, 9), (6, -1), (9, 1), (0, 1), (1, 10), (2, 4), (2, 9), (3, -1), (5, -1), (5, 3), (7, 3), (8, -1), (18, -1), (144, 15982), (144, 1029692), (288, 15982), (1440, 12670), (-3018, 79561), (-2591, 229578), (-2409, 93604), (-2158, 105254), (-1867, 171226), (-1762, 334334), (-1730, 275562), (-1439, 237316), (-1298, 52627), (-436, 171226), (-284, 220786), (1, 16), (1, 270442), (1, 457650), (2, 12), (3, 4), (4, -1), (4, 3), (5, 1), (8, 1), (8, 2), (9, -1), (10, 1), (11, 2), (12, 1), (15, 1), (24, 54075), (24, 266575), (24, 581986), (48, 68581), (48, 183037), (48, 435755), (96, 78725), (96, 514846), (120, 36997), (144, 3312), (144, 12670), (144, 25131), (144, 86980), (144, 246636), (144, 358790), (144, 406545), (144, 823768), (144, 830673), (144, 836438), (144, 945129), (144, 1042073), (144, 1134946), (144, 2361365), (168, 74310), (240, 167167), (264, 54075), (288, 3312), (288, 12670), (288, 105980), (288, 106230), (288, 445113), (288, 666318), (288, 836438), (288, 2246909), (368, 229578), (432, 12670), (432, 86980), (432, 160439), (432, 1135677), (576, 93604), (864, 277211), (864, 705812), (864, 4088370), (865, 3312), (1008, 479297), (1152, 183607), (1584, 12670), (1992, 606755)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem face : decode dictionary ![3, 4, 4, 3, 3] 227 0x2070e0702022680000727803e020000020909020201020205011a06000d01013d000200070707020314010009034b8000003c0b06011e14800537020302568009020f06040502051b0303000401011110020336518007031a030a000103041103011b000000111900191504080404080a02070309020006040d08060a040a08130451861739011f00051f00010b141e05130815338004121536801b81350a010a0c3408101b800531120412101b80050c0504080f0e1407010a051301040680010c080005040004800501000118 = SixChamberFaces.divisor179 :=
  eq_of_same _ _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem tail : decode dictionary ![3, 3, 3, 4, 1, 3] 137 0x402003a098113812040800b0207200c831f800d021d0002000003071d168200002581023b228402210b81172084000900380200060a0404188006821606822106030302031c07010100010b09853f09850e070104000504000118 = SharedTailTables.table .middle 0 2 :=
  eq_of_same _ _ (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem generator_weights : SparseTermEncoding.tagged (decode dictionary ![3,3,3,3,2,24] 69 0x4c49645a6940594148422e6b6254332f66322a2361566a2422295b656c2d4b4f252c2360522b63686e274a6d25284743534644514e5d4d582422555c305e26575f506f6745) = (SixTwoSingletonData.certificate 5).weighted := by
  rw [← SparseTermEncoding.tagged_attach ((SixTwoSingletonData.certificate 5).weighted)]
  exact congrArg SparseTermEncoding.tagged (eq_of_same _ _ (by decide +kernel))

end OMA.MDO4.SparseTermEncodingCheck
