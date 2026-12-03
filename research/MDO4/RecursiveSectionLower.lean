import MDO4.RecursiveSectionProgram
import MDO4.TripleSectionData
import MDO4.FourSectionData
import MDO4.FiveSectionData

/-! Seed-free proper-face signs from the finite recursive sign book. -/

namespace OMA.MDO4.RecursiveSixSigns

open RecursiveSectionProgram
open SectionPolynomial (Term)
open SectionFactorBudget (PositiveOnBudget)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0

private def prefix3_1 : Prefix 3 :=
  repeated 2 (table [(1,0),(1,1)]) ++
  repeated 1 (table [(1,0),(1,4)]) ++
  repeated 1 (table [(1,0),(1,16)])

private def tail3_1 : Tail 3 := .simple (.principal 0 1 1)

theorem row3_1_pos : PositiveOnBudget (TripleSectionData.axes 1) (TripleSectionData.terms 1) :=
  positive (TripleSectionData.axes 1) (TripleSectionData.terms 1) prefix3_1 tail3_1 (by decide +kernel) trivial

def donor3_1_64 : List (Term 3) := donor (TripleSectionData.terms 1) prefix3_1 [4]
theorem donor3_1_64_pos : PositiveOnBudget (TripleSectionData.axes 1) donor3_1_64 :=
  donor_pos (TripleSectionData.axes 1) (TripleSectionData.terms 1) prefix3_1 [4] row3_1_pos (by decide +kernel) (by decide +kernel)

def donor3_1_65 : List (Term 3) := donor (TripleSectionData.terms 1) prefix3_1 [0,4]
theorem donor3_1_65_pos : PositiveOnBudget (TripleSectionData.axes 1) donor3_1_65 :=
  donor_pos (TripleSectionData.axes 1) (TripleSectionData.terms 1) prefix3_1 [0,4] row3_1_pos (by decide +kernel) (by decide +kernel)

def donor3_1_69 : List (Term 3) := donor (TripleSectionData.terms 1) prefix3_1 [0,2,4]
theorem donor3_1_69_pos : PositiveOnBudget (TripleSectionData.axes 1) donor3_1_69 :=
  donor_pos (TripleSectionData.axes 1) (TripleSectionData.terms 1) prefix3_1 [0,2,4] row3_1_pos (by decide +kernel) (by decide +kernel)

def donor3_1_80 : List (Term 3) := donor (TripleSectionData.terms 1) prefix3_1 [3,4]
theorem donor3_1_80_pos : PositiveOnBudget (TripleSectionData.axes 1) donor3_1_80 :=
  donor_pos (TripleSectionData.axes 1) (TripleSectionData.terms 1) prefix3_1 [3,4] row3_1_pos (by decide +kernel) (by decide +kernel)

private def prefix3_2 : Prefix 3 :=
  repeated 2 (table [(1,0),(1,1)]) ++
  repeated 1 (table [(1,0),(1,4)]) ++
  repeated 1 (table [(1,0),(1,16)])

private def tail3_2 : Tail 3 := .simple (.principal 0 1 1)

theorem row3_2_pos : PositiveOnBudget (TripleSectionData.axes 2) (TripleSectionData.terms 2) :=
  positive (TripleSectionData.axes 2) (TripleSectionData.terms 2) prefix3_2 tail3_2 (by decide +kernel) trivial

def donor3_2_68 : List (Term 3) := donor (TripleSectionData.terms 2) prefix3_2 [2,4]
theorem donor3_2_68_pos : PositiveOnBudget (TripleSectionData.axes 2) donor3_2_68 :=
  donor_pos (TripleSectionData.axes 2) (TripleSectionData.terms 2) prefix3_2 [2,4] row3_2_pos (by decide +kernel) (by decide +kernel)

def donor3_2_84 : List (Term 3) := donor (TripleSectionData.terms 2) prefix3_2 [2,3,4]
theorem donor3_2_84_pos : PositiveOnBudget (TripleSectionData.axes 2) donor3_2_84 :=
  donor_pos (TripleSectionData.axes 2) (TripleSectionData.terms 2) prefix3_2 [2,3,4] row3_2_pos (by decide +kernel) (by decide +kernel)

private def prefix3_3 : Prefix 3 :=
  repeated 1 (table [(1,0),(1,1)]) ++
  repeated 1 (table [(1,0),(1,4)])

private def tail3_3 : Tail 3 := .simple (.principal 0 1 1)

theorem row3_3_pos : PositiveOnBudget (TripleSectionData.axes 3) (TripleSectionData.terms 3) :=
  positive (TripleSectionData.axes 3) (TripleSectionData.terms 3) prefix3_3 tail3_3 (by decide +kernel) trivial

def donor3_3_16 : List (Term 3) := donor (TripleSectionData.terms 3) prefix3_3 [2]
theorem donor3_3_16_pos : PositiveOnBudget (TripleSectionData.axes 3) donor3_3_16 :=
  donor_pos (TripleSectionData.axes 3) (TripleSectionData.terms 3) prefix3_3 [2] row3_3_pos (by decide +kernel) (by decide +kernel)

def donor3_3_20 : List (Term 3) := donor (TripleSectionData.terms 3) prefix3_3 [1,2]
theorem donor3_3_20_pos : PositiveOnBudget (TripleSectionData.axes 3) donor3_3_20 :=
  donor_pos (TripleSectionData.axes 3) (TripleSectionData.terms 3) prefix3_3 [1,2] row3_3_pos (by decide +kernel) (by decide +kernel)

private def prefix3_8 : Prefix 3 :=
  repeated 1 (table [(1,0),(1,1),(1,4)]) ++
  repeated 1 (table [(1,0),(1,4)])

private def tail3_8 : Tail 3 :=
  .cone ![.dcf 0 ![0,1,2]]
    ⟨1,![(weightProduct prefix3_8 (table [(1,0)]))],1⟩

theorem row3_8_pos : PositiveOnBudget (TripleSectionData.axes 8) (TripleSectionData.terms 8) :=
  Tail.positive (TripleSectionData.axes 8) (TripleSectionData.terms 8) tail3_8 (by decide +kernel) (by
    intro i
    fin_cases i
    · trivial)

def donor3_8_16 : List (Term 3) := donor (TripleSectionData.terms 8) prefix3_8 [2]
theorem donor3_8_16_pos : PositiveOnBudget (TripleSectionData.axes 8) donor3_8_16 :=
  donor_pos (TripleSectionData.axes 8) (TripleSectionData.terms 8) prefix3_8 [2] row3_8_pos (by decide +kernel) (by decide +kernel)

private def prefix3_15 : Prefix 3 :=
  repeated 1 (table [(1,0),(1,4)]) ++
  repeated 1 (table [(1,0),(1,16)]) ++
  repeated 1 (table [(1,0),(1,1),(1,4),(1,16),(1,20)])

private def tail3_15 : Tail 3 :=
  .cone ![.ccf 0 ![2,0,1]]
    ⟨1,![(weightProduct prefix3_15 (table [(1,0)]))],0⟩

theorem row3_15_pos : PositiveOnBudget (TripleSectionData.axes 15) (TripleSectionData.terms 15) :=
  Tail.positive (TripleSectionData.axes 15) (TripleSectionData.terms 15) tail3_15 (by decide +kernel) (by
    intro i
    fin_cases i
    · trivial)

def donor3_15_65 : List (Term 3) := donor (TripleSectionData.terms 15) prefix3_15 [0,3]
theorem donor3_15_65_pos : PositiveOnBudget (TripleSectionData.axes 15) donor3_15_65 :=
  donor_pos (TripleSectionData.axes 15) (TripleSectionData.terms 15) prefix3_15 [0,3] row3_15_pos (by decide +kernel) (by decide +kernel)

def donor3_15_68 : List (Term 3) := donor (TripleSectionData.terms 15) prefix3_15 [1,3]
theorem donor3_15_68_pos : PositiveOnBudget (TripleSectionData.axes 15) donor3_15_68 :=
  donor_pos (TripleSectionData.axes 15) (TripleSectionData.terms 15) prefix3_15 [1,3] row3_15_pos (by decide +kernel) (by decide +kernel)

private def prefix4_6 : Prefix 4 :=
  repeated 1 (table [(1,0),(1,1),(1,4)])

private def tail4_6 : Tail 4 :=
  .cone ![.lift 0 ![0,1,2] ⟨(TripleSectionData.axes 1),donor3_1_80⟩,.lift 0 ![0,1,3] ⟨(TripleSectionData.axes 3),donor3_3_20⟩,.dcf 0 ![0,2,3],.slack 0 1]
    ⟨1,![(weightProduct prefix4_6 (table [(1,20)])),(weightProduct prefix4_6 (table [(1,0)])),(weightProduct prefix4_6 (table [(1,4)])),(weightProduct prefix4_6 (table [(1,68)]))],0⟩

theorem row4_6_pos : PositiveOnBudget (FourSectionData.axes 6) (FourSectionData.terms 6) :=
  Tail.positive (FourSectionData.axes 6) (FourSectionData.terms 6) tail4_6 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor3_1_80_pos
    · exact donor3_3_20_pos
    · trivial
    · trivial)

def donor4_6_4 : List (Term 4) := donor (FourSectionData.terms 6) prefix4_6 [1]
theorem donor4_6_4_pos : PositiveOnBudget (FourSectionData.axes 6) donor4_6_4 :=
  donor_pos (FourSectionData.axes 6) (FourSectionData.terms 6) prefix4_6 [1] row4_6_pos (by decide +kernel) (by decide +kernel)

private def prefix4_17 : Prefix 4 :=
  repeated 1 (table [(1,0),(1,1),(1,16)]) ++
  repeated 2 (table [(1,0),(1,4)]) ++
  repeated 1 (table [(1,0),(1,16)])

private def tail4_17 : Tail 4 :=
  .cone ![.dcf 0 ![0,1,3]]
    ⟨1,![(weightProduct prefix4_17 (table [(1,0)]))],1⟩

theorem row4_17_pos : PositiveOnBudget (FourSectionData.axes 17) (FourSectionData.terms 17) :=
  Tail.positive (FourSectionData.axes 17) (FourSectionData.terms 17) tail4_17 (by decide +kernel) (by
    intro i
    fin_cases i
    · trivial)

def donor4_17_64 : List (Term 4) := donor (FourSectionData.terms 17) prefix4_17 [4]
theorem donor4_17_64_pos : PositiveOnBudget (FourSectionData.axes 17) donor4_17_64 :=
  donor_pos (FourSectionData.axes 17) (FourSectionData.terms 17) prefix4_17 [4] row4_17_pos (by decide +kernel) (by decide +kernel)

private def prefix4_21 : Prefix 4 :=
  repeated 1 (table [(1,0),(1,1),(1,4),(1,5),(1,16)])

private def tail4_21 : Tail 4 :=
  .cone ![.dcf 0 ![0,1,3]]
    ⟨1,![(weightProduct prefix4_21 (table [(1,4),(1,16)]))],1⟩

theorem row4_21_pos : PositiveOnBudget (FourSectionData.axes 21) (FourSectionData.terms 21) :=
  Tail.positive (FourSectionData.axes 21) (FourSectionData.terms 21) tail4_21 (by decide +kernel) (by
    intro i
    fin_cases i
    · trivial)

def donor4_21_4 : List (Term 4) := donor (FourSectionData.terms 21) prefix4_21 [1]
theorem donor4_21_4_pos : PositiveOnBudget (FourSectionData.axes 21) donor4_21_4 :=
  donor_pos (FourSectionData.axes 21) (FourSectionData.terms 21) prefix4_21 [1] row4_21_pos (by decide +kernel) (by decide +kernel)

private def prefix4_37 : Prefix 4 :=
  repeated 1 (table [(1,0),(1,16)]) ++
  repeated 1 (table [(1,0),(1,1),(1,4),(1,5),(1,16),(1,20),(1,64),(1,80)])

private def tail4_37 : Tail 4 :=
  .cone ![.lift 0 ![0,1,3] ⟨(TripleSectionData.axes 15),donor3_15_68⟩,.ccf 0 ![3,0,1]]
    ⟨1,![(weightProduct prefix4_37 (table [(1,0)])),(weightProduct prefix4_37 (table [(1,4)]))],0⟩

theorem row4_37_pos : PositiveOnBudget (FourSectionData.axes 37) (FourSectionData.terms 37) :=
  Tail.positive (FourSectionData.axes 37) (FourSectionData.terms 37) tail4_37 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor3_15_68_pos
    · trivial)

def donor4_37_16 : List (Term 4) := donor (FourSectionData.terms 37) prefix4_37 [2]
theorem donor4_37_16_pos : PositiveOnBudget (FourSectionData.axes 37) donor4_37_16 :=
  donor_pos (FourSectionData.axes 37) (FourSectionData.terms 37) prefix4_37 [2] row4_37_pos (by decide +kernel) (by decide +kernel)

private def prefix4_38 : Prefix 4 :=
  repeated 2 (table [(1,0),(1,1)]) ++
  repeated 1 (table [(1,0),(1,16)]) ++
  repeated 1 (table [(1,0),(1,64)]) ++
  repeated 1 (table [(1,0),(1,4),(1,16),(1,64),(1,80)])

private def tail4_38 : Tail 4 :=
  .cone ![.ccf 0 ![2,0,1]]
    ⟨1,![(weightProduct prefix4_38 (table [(1,0)]))],0⟩

theorem row4_38_pos : PositiveOnBudget (FourSectionData.axes 38) (FourSectionData.terms 38) :=
  Tail.positive (FourSectionData.axes 38) (FourSectionData.terms 38) tail4_38 (by decide +kernel) (by
    intro i
    fin_cases i
    · trivial)

def donor4_38_257 : List (Term 4) := donor (FourSectionData.terms 38) prefix4_38 [0,5]
theorem donor4_38_257_pos : PositiveOnBudget (FourSectionData.axes 38) donor4_38_257 :=
  donor_pos (FourSectionData.axes 38) (FourSectionData.terms 38) prefix4_38 [0,5] row4_38_pos (by decide +kernel) (by decide +kernel)

def donor4_38_258 : List (Term 4) := donor (FourSectionData.terms 38) prefix4_38 [0,1,5]
theorem donor4_38_258_pos : PositiveOnBudget (FourSectionData.axes 38) donor4_38_258 :=
  donor_pos (FourSectionData.axes 38) (FourSectionData.terms 38) prefix4_38 [0,1,5] row4_38_pos (by decide +kernel) (by decide +kernel)

def donor4_38_273 : List (Term 4) := donor (FourSectionData.terms 38) prefix4_38 [0,3,5]
theorem donor4_38_273_pos : PositiveOnBudget (FourSectionData.axes 38) donor4_38_273 :=
  donor_pos (FourSectionData.axes 38) (FourSectionData.terms 38) prefix4_38 [0,3,5] row4_38_pos (by decide +kernel) (by decide +kernel)

def donor4_38_321 : List (Term 4) := donor (FourSectionData.terms 38) prefix4_38 [0,4,5]
theorem donor4_38_321_pos : PositiveOnBudget (FourSectionData.axes 38) donor4_38_321 :=
  donor_pos (FourSectionData.axes 38) (FourSectionData.terms 38) prefix4_38 [0,4,5] row4_38_pos (by decide +kernel) (by decide +kernel)

private def prefix5_9 : Prefix 5 :=
  repeated 1 (table [(1,0),(1,1),(1,16)]) ++
  repeated 2 (table [(1,0),(1,4)])

private def tail5_9 : Tail 5 :=
  .cone ![.lift 2 ![1,0,2,4] ⟨(FourSectionData.axes 6),donor4_6_4⟩]
    ⟨1,![(weightProduct prefix5_9 (table [(1,0)]))],0⟩

theorem row5_9_pos : PositiveOnBudget (FiveSectionData.axes 9) (FiveSectionData.terms 9) :=
  Tail.positive (FiveSectionData.axes 9) (FiveSectionData.terms 9) tail5_9 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor4_6_4_pos)

def donor5_9_16 : List (Term 5) := donor (FiveSectionData.terms 9) prefix5_9 [3]
theorem donor5_9_16_pos : PositiveOnBudget (FiveSectionData.axes 9) donor5_9_16 :=
  donor_pos (FiveSectionData.axes 9) (FiveSectionData.terms 9) prefix5_9 [3] row5_9_pos (by decide +kernel) (by decide +kernel)

private def prefix5_10 : Prefix 5 :=
  repeated 1 (table [(1,0),(1,1),(1,4),(1,16),(1,20)]) ++
  repeated 1 (table [(1,0),(1,4),(1,16),(1,20),(-1,320)]) (.principal 0 1 1)

private def tail5_10 : Tail 5 :=
  .cone ![.ccf 4 ![4,2,3]]
    ⟨1,![(table [(1,0)])],0⟩

theorem row5_10_pos : PositiveOnBudget (FiveSectionData.axes 10) (FiveSectionData.terms 10) :=
  positive (FiveSectionData.axes 10) (FiveSectionData.terms 10) prefix5_10 tail5_10 (by decide +kernel) (by
    intro i
    fin_cases i
    · trivial)

def donor5_10_16 : List (Term 5) := donor (FiveSectionData.terms 10) prefix5_10 [2]
theorem donor5_10_16_pos : PositiveOnBudget (FiveSectionData.axes 10) donor5_10_16 :=
  donor_pos (FiveSectionData.axes 10) (FiveSectionData.terms 10) prefix5_10 [2] row5_10_pos (by decide +kernel) (by decide +kernel)

def donor5_10_20 : List (Term 5) := donor (FiveSectionData.terms 10) prefix5_10 [1,2]
theorem donor5_10_20_pos : PositiveOnBudget (FiveSectionData.axes 10) donor5_10_20 :=
  donor_pos (FiveSectionData.axes 10) (FiveSectionData.terms 10) prefix5_10 [1,2] row5_10_pos (by decide +kernel) (by decide +kernel)

private def prefix5_12 : Prefix 5 :=
  repeated 1 (table [(1,0),(1,1),(1,16)]) ++
  repeated 1 (table [(1,0),(1,4)])

private def tail5_12 : Tail 5 :=
  .cone ![.lift 0 ![0,1,2,4] ⟨(FourSectionData.axes 6),donor4_6_4⟩,.lift 21 ![1,0,3] ⟨(TripleSectionData.axes 1),donor3_1_64⟩]
    ⟨1,![(weightProduct prefix5_12 (table [(1,0),(1,4)])),(weightProduct prefix5_12 (table [(1,277)]))],0⟩

theorem row5_12_pos : PositiveOnBudget (FiveSectionData.axes 12) (FiveSectionData.terms 12) :=
  Tail.positive (FiveSectionData.axes 12) (FiveSectionData.terms 12) tail5_12 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor4_6_4_pos
    · exact donor3_1_64_pos)

def donor5_12_16 : List (Term 5) := donor (FiveSectionData.terms 12) prefix5_12 [2]
theorem donor5_12_16_pos : PositiveOnBudget (FiveSectionData.axes 12) donor5_12_16 :=
  donor_pos (FiveSectionData.axes 12) (FiveSectionData.terms 12) prefix5_12 [2] row5_12_pos (by decide +kernel) (by decide +kernel)

private def prefix5_14 : Prefix 5 :=
  repeated 1 (table [(1,0),(1,1),(1,4),(1,5),(1,16)])

private def tail5_14 : Tail 5 :=
  .cone ![.lift 0 ![0,1,3] ⟨(TripleSectionData.axes 2),donor3_2_68⟩,.lift 0 ![0,1,3] ⟨(TripleSectionData.axes 2),donor3_2_84⟩,.dcf 0 ![0,2,4],.slack 0 1,.lift 0 ![0,1,2,4] ⟨(FourSectionData.axes 6),donor4_6_4⟩]
    ⟨1,![(weightProduct prefix5_14 (table [(1,21)])),(weightProduct prefix5_14 (table [(1,4)])),(weightProduct prefix5_14 (table [(1,4)])),(weightProduct prefix5_14 (table [(1,69)])),(weightProduct prefix5_14 (table [(1,0)]))],0⟩

theorem row5_14_pos : PositiveOnBudget (FiveSectionData.axes 14) (FiveSectionData.terms 14) :=
  Tail.positive (FiveSectionData.axes 14) (FiveSectionData.terms 14) tail5_14 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor3_2_68_pos
    · exact donor3_2_84_pos
    · trivial
    · trivial
    · exact donor4_6_4_pos)

def donor5_14_4 : List (Term 5) := donor (FiveSectionData.terms 14) prefix5_14 [1]
theorem donor5_14_4_pos : PositiveOnBudget (FiveSectionData.axes 14) donor5_14_4 :=
  donor_pos (FiveSectionData.axes 14) (FiveSectionData.terms 14) prefix5_14 [1] row5_14_pos (by decide +kernel) (by decide +kernel)

private def prefix5_20 : Prefix 5 :=
  repeated 1 (table [(1,0),(1,1)]) ++
  repeated 1 (table [(1,0),(1,4),(1,16)])

private def tail5_20 : Tail 5 :=
  .cone ![.lift 0 ![0,1,2] ⟨(TripleSectionData.axes 1),donor3_1_69⟩,.dcf 0 ![0,2,3],.slack 0 1,.lift 0 ![0,1,2,3] ⟨(FourSectionData.axes 6),donor4_6_4⟩,.lift 0 ![0,1,3] ⟨(TripleSectionData.axes 3),donor3_3_16⟩]
    ⟨2,![(weightProduct prefix5_20 (table [(1,257)])),(weightProduct prefix5_20 (table [(2,17),(2,65)])),(weightProduct prefix5_20 (table [(1,5),(1,273)])),(weightProduct prefix5_20 (table [(2,0)])),(weightProduct prefix5_20 (table [(1,1)]))],0⟩

theorem row5_20_pos : PositiveOnBudget (FiveSectionData.axes 20) (FiveSectionData.terms 20) :=
  Tail.positive (FiveSectionData.axes 20) (FiveSectionData.terms 20) tail5_20 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor3_1_69_pos
    · trivial
    · trivial
    · exact donor4_6_4_pos
    · exact donor3_3_16_pos)

def donor5_20_16 : List (Term 5) := donor (FiveSectionData.terms 20) prefix5_20 [2]
theorem donor5_20_16_pos : PositiveOnBudget (FiveSectionData.axes 20) donor5_20_16 :=
  donor_pos (FiveSectionData.axes 20) (FiveSectionData.terms 20) prefix5_20 [2] row5_20_pos (by decide +kernel) (by decide +kernel)

private def prefix5_31 : Prefix 5 :=
  repeated 1 (table [(1,0),(1,1),(1,4)]) ++
  repeated 1 (table [(1,0),(1,4)]) ++
  repeated 2 (table [(1,0),(1,16)]) ++
  repeated 2 (table [(1,0),(1,64)])

private def tail5_31 : Tail 5 :=
  .cone ![.lift 16 ![0,3,4] ⟨(TripleSectionData.axes 8),donor3_8_16⟩]
    ⟨1,![(weightProduct prefix5_31 (table [(1,0)]))],0⟩

theorem row5_31_pos : PositiveOnBudget (FiveSectionData.axes 31) (FiveSectionData.terms 31) :=
  Tail.positive (FiveSectionData.axes 31) (FiveSectionData.terms 31) tail5_31 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor3_8_16_pos)

def donor5_31_256 : List (Term 5) := donor (FiveSectionData.terms 31) prefix5_31 [6]
theorem donor5_31_256_pos : PositiveOnBudget (FiveSectionData.axes 31) donor5_31_256 :=
  donor_pos (FiveSectionData.axes 31) (FiveSectionData.terms 31) prefix5_31 [6] row5_31_pos (by decide +kernel) (by decide +kernel)

private def prefix5_39 : Prefix 5 :=
  repeated 2 (table [(1,0),(1,16)]) ++
  repeated 1 (table [(1,0),(1,1),(1,4),(1,5),(1,64)])

private def tail5_39 : Tail 5 :=
  .cone ![.lift 0 ![0,1,3,4] ⟨(FourSectionData.axes 21),donor4_21_4⟩]
    ⟨1,![(weightProduct prefix5_39 (table [(1,0)]))],0⟩

theorem row5_39_pos : PositiveOnBudget (FiveSectionData.axes 39) (FiveSectionData.terms 39) :=
  Tail.positive (FiveSectionData.axes 39) (FiveSectionData.terms 39) tail5_39 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor4_21_4_pos)

def donor5_39_16 : List (Term 5) := donor (FiveSectionData.terms 39) prefix5_39 [3]
theorem donor5_39_16_pos : PositiveOnBudget (FiveSectionData.axes 39) donor5_39_16 :=
  donor_pos (FiveSectionData.axes 39) (FiveSectionData.terms 39) prefix5_39 [3] row5_39_pos (by decide +kernel) (by decide +kernel)

private def prefix5_69 : Prefix 5 :=
  repeated 2 (table [(1,0),(1,1)]) ++
  repeated 1 (table [(1,0),(1,64)]) ++
  repeated 1 (table [(1,0),(1,4),(1,16),(1,20),(1,64),(1,80),(1,256),(1,320)])

private def tail5_69 : Tail 5 :=
  .cone ![.lift 0 ![0,1,2,3] ⟨(FourSectionData.axes 37),donor4_37_16⟩]
    ⟨1,![(weightProduct prefix5_69 (table [(1,0)]))],0⟩

theorem row5_69_pos : PositiveOnBudget (FiveSectionData.axes 69) (FiveSectionData.terms 69) :=
  Tail.positive (FiveSectionData.axes 69) (FiveSectionData.terms 69) tail5_69 (by decide +kernel) (by
    intro i
    fin_cases i
    · exact donor4_37_16_pos)

def donor5_69_65 : List (Term 5) := donor (FiveSectionData.terms 69) prefix5_69 [0,4]
theorem donor5_69_65_pos : PositiveOnBudget (FiveSectionData.axes 69) donor5_69_65 :=
  donor_pos (FiveSectionData.axes 69) (FiveSectionData.terms 69) prefix5_69 [0,4] row5_69_pos (by decide +kernel) (by decide +kernel)

def donor5_69_66 : List (Term 5) := donor (FiveSectionData.terms 69) prefix5_69 [0,1,4]
theorem donor5_69_66_pos : PositiveOnBudget (FiveSectionData.axes 69) donor5_69_66 :=
  donor_pos (FiveSectionData.axes 69) (FiveSectionData.terms 69) prefix5_69 [0,1,4] row5_69_pos (by decide +kernel) (by decide +kernel)

def donor5_69_70 : List (Term 5) := donor (FiveSectionData.terms 69) prefix5_69 [0,1,2,4]
theorem donor5_69_70_pos : PositiveOnBudget (FiveSectionData.axes 69) donor5_69_70 :=
  donor_pos (FiveSectionData.axes 69) (FiveSectionData.terms 69) prefix5_69 [0,1,2,4] row5_69_pos (by decide +kernel) (by decide +kernel)

def donor5_69_82 : List (Term 5) := donor (FiveSectionData.terms 69) prefix5_69 [0,1,3,4]
theorem donor5_69_82_pos : PositiveOnBudget (FiveSectionData.axes 69) donor5_69_82 :=
  donor_pos (FiveSectionData.axes 69) (FiveSectionData.terms 69) prefix5_69 [0,1,3,4] row5_69_pos (by decide +kernel) (by decide +kernel)

end OMA.MDO4.RecursiveSixSigns
