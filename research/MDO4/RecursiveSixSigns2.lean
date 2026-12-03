import MDO4.RecursiveSectionLower
import MDO4.SixSectionData

/-! Six-axis signs with computed factors and sparse nonnegative remainders. -/

namespace OMA.MDO4.RecursiveSixSigns

open RecursiveSectionProgram
open SectionPolynomial (Term)
open SectionFactorBudget (PositiveOnBudget)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0

private def prefix6_99 : Prefix 6 :=
  repeated 1 (table [(1,0),(1,256)])

private def tail6_99 : Tail 6 :=
  .cone ![.lift 0 ![0,1,2,3,4] ⟨(FiveSectionData.axes 69),donor5_69_66⟩,.lift 0 ![0,1,2,3,4] ⟨(FiveSectionData.axes 69),donor5_69_82⟩,.lift 0 ![0,1,2,3,4] ⟨(FiveSectionData.axes 69),donor5_69_70⟩,.lift 0 ![0,1,3] ⟨(TripleSectionData.axes 15),donor3_15_65⟩,.lift 0 ![0,1,3,4] ⟨(FourSectionData.axes 38),donor4_38_257⟩,.lift 0 ![0,1,3,4] ⟨(FourSectionData.axes 38),donor4_38_321⟩,.lift 0 ![0,1,3,4] ⟨(FourSectionData.axes 38),donor4_38_273⟩,.lift 0 ![0,1,3,4] ⟨(FourSectionData.axes 38),donor4_38_258⟩,.lift 1 ![0,1,5,3,4] ⟨(FiveSectionData.axes 69),donor5_69_65⟩,.lift 1 ![0,1,5,3,4] ⟨(FiveSectionData.axes 69),donor5_69_66⟩,.ccf 0 ![3,0,1]]
    ⟨1,![(weightProduct prefix6_99 (table [(1,17)])),(weightProduct prefix6_99 (table [(1,0)])),(weightProduct prefix6_99 (table [(2,1)])),(weightProduct prefix6_99 (table [(1,130)])),(weightProduct prefix6_99 (table [(2,82),(1,145),(1,322),(2,385)])),(weightProduct prefix6_99 (table [(1,65)])),(weightProduct prefix6_99 (table [(1,81),(1,145)])),(weightProduct prefix6_99 (table [(1,81),(1,258)])),(weightProduct prefix6_99 (table [(1,321)])),(weightProduct prefix6_99 (table [(1,17)])),(weightProduct prefix6_99 (table [(1,146)]))],0⟩

theorem row6_99_pos : PositiveOnBudget (SixSectionData.axes 99) (SixSectionData.terms 99) :=
  Tail.positive (SixSectionData.axes 99) (SixSectionData.terms 99) tail6_99 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor5_69_66_pos
    · exact donor5_69_82_pos
    · exact donor5_69_70_pos
    · exact donor3_15_65_pos
    · exact donor4_38_257_pos
    · exact donor4_38_321_pos
    · exact donor4_38_273_pos
    · exact donor4_38_258_pos
    · exact donor5_69_65_pos
    · exact donor5_69_66_pos
    · trivial)

end OMA.MDO4.RecursiveSixSigns
