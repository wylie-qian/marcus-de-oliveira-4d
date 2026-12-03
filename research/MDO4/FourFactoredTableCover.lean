import MDO4.FourFactoredTable
import MDO4.PrincipalSectionPositivity
import MDO4.SectionSupportTable
import MDO4.SectionTree

/-! Exact four-axis tables from fourteen known factors and the remaining coefficient subtrees. -/
namespace OMA.MDO4.FourCoefficientData

open SectionTree (Level)

private def l1 : Level := ⟨8, #[
  0x2080a04040a08020204020000020402020a0e06040e10060612120602060602, 0x40400000002000004060002080600000303000307050005090500030503, 0x400050002000300040400000202000004080400060c060000000300000505, 0xa1e1e0a040c0c040e2a2a0e1030301012363612000002020002030500030300,
  0x40000040a0000080e0002100e000414100000000600000c1200061812, 0x2060400040c080008100800080800000a140a000e1c0e0010201000122412, 0xc487236061e2a121e728a360c2a30122a8a963630969c36000c180c00000200, 0x20c060006080200080c0400000012000024360012483600000606000c1e12]⟩

private def l2 : Level := ⟨7, #[
  0x488891e402801e38685003058900245090a203860a101810208101, 0x30d170064c800014a05003088c005cc170054b150a502800a4c985, 0x1a8508d0004f810280f023e78e820470e02000060c006cc890014280, 0xab159328ad51326a5493003d40f1e9d30e209520d1e8d18f1c8910e,
  0x5580e001578d00000150000b1600000050000a1300157130059696, 0x3c80500417940050a000051714004d913000000f000080e000188f, 0x1ee898174e5b8272e1b1c26dda826ed9a1c6ad199c006c28000c0a00, 0x7b1003cd95006e03000fdf0500f992f46f5ea344f1e2242edda1]⟩

private def l3 : Level := ⟨7, #[
  0x204000020386000030600142000010181001020000101820000081, 0x4c911004078e002c70e001000e000070e003460b00105090000489, 0x488d10e002d08b1c80f891278f093a70d893464c092e58a810250a01, 0xc989100c178e0045711003968e1cb160e56a938e52a138e009928b,
  0xfdf2800f5e2734edd9a32e9d1930e5c9870dda816ed9a146ad1994, 0x2029]⟩

private def l4 : Level := ⟨6, #[
  0x103ce00b34c00334c00b2890032890081c6005101003081, 0x6da0196180006180005550004d3017595000513000491, 0x9a59158e28510207df01e75d00075d01775d00071c01771c, 0xa689dd]⟩

def levels : Array Level := #[l1,l2,l3,l4]

def roots4 : Fin 40 → ℕ := ![0, 0, 1, 2, 3, 4, 0, 5, 6, 7, 0, 8, 9, 10, 0, 11, 12, 0, 0, 13, 14, 0, 15, 16, 14, 0, 17, 18, 0, 19, 20, 0, 21, 22, 23, 24, 0, 0, 0, 25]

end OMA.MDO4.FourCoefficientData

namespace OMA.MDO4.FourFactoredTableCover
open FourFactoredTable (factorFor sectionRadix equal_of_check)
open FourFactorTables (factorIndex)
open SectionSupportTable (positiveCoefficients)

def terms (j : Fin 40) := match factorFor j with
  | some t => GaleFastSectionDecode.fromRadix 4 (sectionRadix t)
  | none => SectionTree.terms 4 FourCoefficientData.levels (FourCoefficientData.roots4 j)

set_option maxRecDepth 64000
set_option maxHeartbeats 32000000

/-- The mixed representation agrees with all forty original ordered tables. -/
theorem all_rows (j : Fin 40) : terms j = FourSectionData.terms j := by
  fin_cases j <;> apply equal_of_check <;> decide +kernel

/-- Every four-axis case has the principal estimate, a known factor, or a positive coefficient table. -/
theorem cases_cover : ∀ j : Fin 40,
    j ∈ PrincipalSectionPositivity.principalCases ∨ (∃ t, factorIndex t = j) ∨
      positiveCoefficients (terms j) = true := by decide +kernel

end OMA.MDO4.FourFactoredTableCover
