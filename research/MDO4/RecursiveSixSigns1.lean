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

private def prefix6_30 : Prefix 6 :=
  repeated 1 (table [(1,0),(1,1),(1,16)]) ++
  repeated 1 (table [(1,0),(1,4),(1,64)])

private def tail6_30 : Tail 6 :=
  .cone ![.lift 0 ![0,1,2] ⟨(TripleSectionData.axes 1),donor3_1_65⟩,.dcf 0 ![0,2,4],.dcf 20 ![1,3,5],.slack 0 1,.lift 0 ![0,1,2,4] ⟨(FourSectionData.axes 6),donor4_6_4⟩,.lift 20 ![1,3,2,5] ⟨(FourSectionData.axes 17),donor4_17_64⟩]
    ⟨1,![(weightProduct prefix6_30 (table [(1,1025)])),(weightProduct prefix6_30 (table [(1,65),(1,257)])),(weightProduct prefix6_30 (table [(1,16),(1,20),(1,1028)])),(weightProduct prefix6_30 (table [(1,5),(1,1108)])),(weightProduct prefix6_30 (table [(1,0),(1,16)])),(weightProduct prefix6_30 (table [(1,80)]))],0⟩

theorem row6_30_pos : PositiveOnBudget (SixSectionData.axes 30) (SixSectionData.terms 30) :=
  Tail.positive (SixSectionData.axes 30) (SixSectionData.terms 30) tail6_30 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor3_1_65_pos
    · trivial
    · trivial
    · trivial
    · exact donor4_6_4_pos
    · exact donor4_17_64_pos)

private def prefix6_31 : Prefix 6 :=
  repeated 2 (table [(1,0),(1,4)]) ++
  repeated 1 (table [(1,0),(1,1),(1,16),(1,17),(1,64)])

private def tail6_31 : Tail 6 :=
  .cone ![.lift 0 ![0,1,2,3,5] ⟨(FiveSectionData.axes 14),donor5_14_4⟩]
    ⟨1,![(weightProduct prefix6_31 (table [(1,0)]))],0⟩

theorem row6_31_pos : PositiveOnBudget (SixSectionData.axes 31) (SixSectionData.terms 31) :=
  Tail.positive (SixSectionData.axes 31) (SixSectionData.terms 31) tail6_31 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor5_14_4_pos)

private def prefix6_39 : Prefix 6 :=
  repeated 1 (table [(1,0),(1,1)]) ++
  repeated 1 (table [(1,0),(1,4),(1,64)]) ++
  repeated 2 (table [(1,0),(1,16)])

private def tail6_39 : Tail 6 :=
  .cone ![.lift 0 ![0,1,2,4,5] ⟨(FiveSectionData.axes 20),donor5_20_16⟩]
    ⟨1,![(weightProduct prefix6_39 (table [(1,0)]))],0⟩

theorem row6_39_pos : PositiveOnBudget (SixSectionData.axes 39) (SixSectionData.terms 39) :=
  Tail.positive (SixSectionData.axes 39) (SixSectionData.terms 39) tail6_39 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor5_20_16_pos)

private def prefix6_51 : Prefix 6 :=
  repeated 1 (table [(1,0),(1,1),(1,16)]) ++
  repeated 2 (table [(1,0),(1,4),(1,256)]) ++
  repeated 1 (table [(1,0),(1,16)]) ++
  repeated 2 (table [(1,0),(1,64)])

private def tail6_51 : Tail 6 :=
  .cone ![.lift 0 ![0,1,2,3,5] ⟨(FiveSectionData.axes 31),donor5_31_256⟩]
    ⟨1,![(weightProduct prefix6_51 (table [(1,0)]))],0⟩

theorem row6_51_pos : PositiveOnBudget (SixSectionData.axes 51) (SixSectionData.terms 51) :=
  Tail.positive (SixSectionData.axes 51) (SixSectionData.terms 51) tail6_51 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor5_31_256_pos)

private def prefix6_66 : Prefix 6 :=
  repeated 2 (table [(1,0),(1,4),(1,64)]) ++
  repeated 1 (table [(1,0),(1,1),(1,16),(1,17),(1,256)])

private def tail6_66 : Tail 6 :=
  .cone ![.lift 0 ![0,1,2,3,5] ⟨(FiveSectionData.axes 39),donor5_39_16⟩]
    ⟨1,![(weightProduct prefix6_66 (table [(1,0)]))],0⟩

theorem row6_66_pos : PositiveOnBudget (SixSectionData.axes 66) (SixSectionData.terms 66) :=
  Tail.positive (SixSectionData.axes 66) (SixSectionData.terms 66) tail6_66 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor5_39_16_pos)

private def prefix6_73 : Prefix 6 :=
  repeated 2 (table [(1,0),(1,1)]) ++
  repeated 1 (table [(1,0),(1,4),(1,64)]) ++
  repeated 2 (table [(1,0),(1,16),(1,256)]) ++
  repeated 1 (table [(1,0),(1,64)])

private def tail6_73 : Tail 6 :=
  .cone ![.lift 16 ![0,2,1,4] ⟨(FourSectionData.axes 17),donor4_17_64⟩]
    ⟨1,![(weightProduct prefix6_73 (table [(1,0)]))],0⟩

theorem row6_73_pos : PositiveOnBudget (SixSectionData.axes 73) (SixSectionData.terms 73) :=
  Tail.positive (SixSectionData.axes 73) (SixSectionData.terms 73) tail6_73 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor4_17_64_pos)

end OMA.MDO4.RecursiveSixSigns
