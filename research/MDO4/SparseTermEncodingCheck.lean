import MDO4.SparseTermEncoding
import MDO4.SixChamberFaces
import MDO4.SharedTailTables

/-! Decode a five-axis divisor and a shared-singleton tail coefficient in the kernel. -/
namespace OMA.MDO4.SparseTermEncodingCheck

open SparseTermEncoding (decode same eq_of_same)

private def dictionary : Array (ℤ × ℤ) := #[(1, 1), (1, 2), (1, -1), (1, -2), (1, 3), (1, 4), (2, -1), (2, 1), (1, 6), (2, 2), (2, 3), (6, 1), (1, 8), (2, -2), (3, 1), (3, 3), (1, 9), (1, 11), (1, 12), (2, 6), (3, 2), (4, 9), (6, -1), (9, 1), (0, 1), (1, 10), (2, 4), (2, 9), (3, -1), (5, -1), (5, 3), (7, 3), (8, -1), (18, -1), (1, 16), (2, 12), (3, 4), (4, -1), (4, 3), (5, 1), (8, 1), (8, 2), (9, -1), (10, 1), (11, 2), (12, 1), (15, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem face : decode dictionary ![3, 4, 4, 3, 3] 227 0x2070e0702022680000727802d020000020909020201020205011a06000d01012c000200070707020314010009034b8000002b0b06011e14800526020302568009020f06040502051b0303000401011110020325518007031a030a000103041103011b000000111900191504080404080a02070309020006040d08060a040a08130451861728011f00051f00010b141e05130815338004121536801b81240a010a0c2308101b800522120412101b80050c0504080f0e1407010a051301040680010c080005040004800501000118 = SixChamberFaces.divisor179 :=
  eq_of_same _ _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem tail : decode dictionary ![3, 3, 3, 4, 1, 3] 137 0x4020029098113812040800b0207200c831f800d021d0002000003071d168200002581022a228402210b81172084000900270200060a0404188006821606822106030302031c07010100010b09852e09850e070104000504000118 = SharedTailTables.table .middle 0 2 :=
  eq_of_same _ _ (by decide +kernel)

end OMA.MDO4.SparseTermEncodingCheck
