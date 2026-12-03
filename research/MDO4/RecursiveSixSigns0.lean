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

private def prefix6_13 : Prefix 6 :=
  repeated 2 (table [(1,0),(1,64)]) ++
  repeated 1 (table [(1,0),(1,1),(1,4),(1,16),(1,20)])

private def tail6_13 : Tail 6 :=
  .cone ![.lift 7 ![0,1,3,4,5] ⟨(FiveSectionData.axes 10),donor5_10_20⟩]
    ⟨1,![(weightProduct prefix6_13 (table [(1,0)]))],0⟩

theorem row6_13_pos : PositiveOnBudget (SixSectionData.axes 13) (SixSectionData.terms 13) :=
  Tail.positive (SixSectionData.axes 13) (SixSectionData.terms 13) tail6_13 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor5_10_20_pos)

private def prefix6_15 : Prefix 6 :=
  repeated 1 (table [(1,0),(1,1),(1,4)]) ++
  repeated 1 (table [(1,0),(1,16)]) ++
  repeated 2 (table [(1,0),(1,64)])

private def tail6_15 : Tail 6 :=
  .cone ![.lift 16 ![0,1,4,3,5] ⟨(FiveSectionData.axes 12),donor5_12_16⟩]
    ⟨1,![(weightProduct prefix6_15 (table [(1,0)]))],0⟩

theorem row6_15_pos : PositiveOnBudget (SixSectionData.axes 15) (SixSectionData.terms 15) :=
  Tail.positive (SixSectionData.axes 15) (SixSectionData.terms 15) tail6_15 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor5_12_16_pos)

private def prefix6_19 : Prefix 6 :=
  repeated 2 (table [(1,0),(1,16)]) ++
  repeated 1 (table [(1,0),(1,1),(1,4),(1,5),(1,64)])

private def tail6_19 : Tail 6 :=
  .cone ![.lift 2 ![1,0,2,4,5] ⟨(FiveSectionData.axes 14),donor5_14_4⟩]
    ⟨1,![(weightProduct prefix6_19 (table [(1,0)]))],0⟩

theorem row6_19_pos : PositiveOnBudget (SixSectionData.axes 19) (SixSectionData.terms 19) :=
  Tail.positive (SixSectionData.axes 19) (SixSectionData.terms 19) tail6_19 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor5_14_4_pos)

private def prefix6_20 : Prefix 6 :=
  repeated 1 (table [(1,0),(1,1),(1,16)]) ++
  repeated 2 (table [(1,0),(1,4),(1,64)])

private def tail6_20 : Tail 6 :=
  .cone ![.lift 7 ![0,1,3,2,5] ⟨(FiveSectionData.axes 9),donor5_9_16⟩]
    ⟨1,![(weightProduct prefix6_20 (table [(1,0)]))],0⟩

theorem row6_20_pos : PositiveOnBudget (SixSectionData.axes 20) (SixSectionData.terms 20) :=
  Tail.positive (SixSectionData.axes 20) (SixSectionData.terms 20) tail6_20 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor5_9_16_pos)

private def prefix6_23 : Prefix 6 :=
  repeated 1 (table [(1,0),(1,1),(1,64)]) ++
  repeated 1 (table [(1,0),(1,4)]) ++
  repeated 2 (table [(1,0),(1,16)])

private def tail6_23 : Tail 6 :=
  .cone ![.lift 2 ![1,0,2,5,4] ⟨(FiveSectionData.axes 20),donor5_20_16⟩]
    ⟨1,![(weightProduct prefix6_23 (table [(1,0)]))],0⟩

theorem row6_23_pos : PositiveOnBudget (SixSectionData.axes 23) (SixSectionData.terms 23) :=
  Tail.positive (SixSectionData.axes 23) (SixSectionData.terms 23) tail6_23 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor5_20_16_pos)

private def prefix6_25 : Prefix 6 :=
  repeated 2 (table [(1,0),(1,1)]) ++
  repeated 1 (table [(1,0),(1,4),(1,16),(1,64),(1,80)]) ++
  repeated 1 (table [(1,0),(1,16),(1,64),(1,80),(-1,1280)]) (.principal 0 1 1)

private def tail6_25 : Tail 6 :=
  .cone ![.lift 0 ![0,1,2,3,4] ⟨(FiveSectionData.axes 10),donor5_10_16⟩]
    ⟨1,![(table [(1,0)])],0⟩

theorem row6_25_pos : PositiveOnBudget (SixSectionData.axes 25) (SixSectionData.terms 25) :=
  positive (SixSectionData.axes 25) (SixSectionData.terms 25) prefix6_25 tail6_25 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor5_10_16_pos)

private def prefix6_27 : Prefix 6 :=
  repeated 1 (table [(1,0),(1,1),(1,64)]) ++
  repeated 2 (table [(1,0),(1,4)]) ++
  repeated 1 (table [(1,0),(1,16)])

private def tail6_27 : Tail 6 :=
  .cone ![.lift 0 ![0,1,2,3,5] ⟨(FiveSectionData.axes 12),donor5_12_16⟩]
    ⟨1,![(weightProduct prefix6_27 (table [(1,0)]))],0⟩

theorem row6_27_pos : PositiveOnBudget (SixSectionData.axes 27) (SixSectionData.terms 27) :=
  Tail.positive (SixSectionData.axes 27) (SixSectionData.terms 27) tail6_27 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor5_12_16_pos)

end OMA.MDO4.RecursiveSixSigns
