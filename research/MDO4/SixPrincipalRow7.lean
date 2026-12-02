import MDO4.SixPrincipal7Part0
import MDO4.SixPrincipal7Part1
import MDO4.SixPrincipal7Part2
import MDO4.SixPrincipal7Part3
import MDO4.SixPrincipal7Part4
import MDO4.SixPrincipal7Part5
import MDO4.SixPrincipal7Part6
import MDO4.SixSectionData
import MDO4.SectionCombination

/-! Apply the principal charts to the original six-axis unitary budget. -/

namespace OMA.MDO4.SixPrincipalRow7

open SectionPolynomial (Term value)
open SixSectionData (axes terms)

set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

private def placement : Fin 3 ↪ Fin 6 := ⟨![0, 1, 2], by decide +kernel⟩
private def low : Fin 27 → List (Term 3) := ![SixPrincipal7Part0.p0, SixPrincipal7Part0.p1, SixPrincipal7Part0.p2, SixPrincipal7Part0.p3, SixPrincipal7Part1.p4, SixPrincipal7Part1.p5, SixPrincipal7Part1.p6, SixPrincipal7Part1.p7, SixPrincipal7Part2.p8, SixPrincipal7Part2.p9, SixPrincipal7Part2.p10, SixPrincipal7Part2.p11, SixPrincipal7Part3.p12, SixPrincipal7Part3.p13, SixPrincipal7Part3.p14, SixPrincipal7Part3.p15, SixPrincipal7Part4.p16, SixPrincipal7Part4.p17, SixPrincipal7Part4.p18, SixPrincipal7Part4.p19, SixPrincipal7Part5.p20, SixPrincipal7Part5.p21, SixPrincipal7Part5.p22, SixPrincipal7Part5.p23, SixPrincipal7Part6.p24, SixPrincipal7Part6.p25, SixPrincipal7Part6.p26]
private def high (i : Fin 27) := SectionEmbedding.liftTable placement (low i)
private def rest : List (Term 6) := ProjectiveSection.natTable 4 [4288, 9408, 6336, 8640, 17856, 10688, 4800, 9920, 6848, 4304, 9424, 6352, 8656, 17872, 10704,
      4816, 9936, 6864, 4292, 9412, 6340, 8644, 17860, 10692, 4804, 9924, 6852, 4308, 9428, 6356,
      8660, 17876, 10708, 4820, 9940, 6868, 4289, 9409, 6337, 8641, 17857, 10689, 4801, 9921, 6849,
      4305, 9425, 6353, 8657, 17873, 10705, 4817, 9937, 6865, 4293, 9413, 6341, 8645, 17861, 10693,
      4805, 9925, 6853]
private def pieces : List (Term 6 × Fin 27) := [(⟨1, ![0, 0, 0, 0, 0, 1]⟩, 1),
  (⟨1, ![0, 0, 0, 0, 0, 2]⟩, 2),
  (⟨1, ![0, 0, 0, 0, 1, 0]⟩, 3),
  (⟨1, ![0, 0, 0, 0, 1, 1]⟩, 4),
  (⟨1, ![0, 0, 0, 0, 1, 2]⟩, 5),
  (⟨1, ![0, 0, 0, 0, 2, 0]⟩, 6),
  (⟨1, ![0, 0, 0, 0, 2, 1]⟩, 7),
  (⟨1, ![0, 0, 0, 0, 2, 2]⟩, 8),
  (⟨1, ![0, 0, 0, 1, 0, 0]⟩, 9),
  (⟨2, ![0, 0, 0, 1, 0, 1]⟩, 10),
  (⟨1, ![0, 0, 0, 1, 0, 2]⟩, 11),
  (⟨2, ![0, 0, 0, 1, 1, 0]⟩, 12),
  (⟨1, ![0, 0, 0, 1, 1, 1]⟩, 13),
  (⟨1, ![0, 0, 0, 1, 1, 2]⟩, 14),
  (⟨1, ![0, 0, 0, 1, 2, 0]⟩, 15),
  (⟨1, ![0, 0, 0, 1, 2, 1]⟩, 16),
  (⟨1, ![0, 0, 0, 1, 2, 2]⟩, 17),
  (⟨1, ![0, 0, 0, 2, 0, 0]⟩, 18),
  (⟨1, ![0, 0, 0, 2, 0, 1]⟩, 19),
  (⟨1, ![0, 0, 0, 2, 0, 2]⟩, 20),
  (⟨1, ![0, 0, 0, 2, 1, 0]⟩, 21),
  (⟨1, ![0, 0, 0, 2, 1, 1]⟩, 22),
  (⟨1, ![0, 0, 0, 2, 1, 2]⟩, 23),
  (⟨1, ![0, 0, 0, 2, 2, 0]⟩, 24),
  (⟨1, ![0, 0, 0, 2, 2, 1]⟩, 25),
  (⟨1, ![0, 0, 0, 2, 2, 2]⟩, 26)]

private theorem identity_checked : SectionCombination.check 3 1 1 (terms 7) high 0 rest pieces = true := by
  decide +kernel

theorem evaluate_pos : SectionFactorBudget.PositiveOnBudget (axes 7) (terms 7) := by
  intro U x hx hc
  have hr := SectionEmbedding.restrict_budget U 0 PrincipalCharts.firstThree (axes 7) placement
    (by decide +kernel) x hx hc
  have cover := PrincipalCharts.unitary_three (BudgetSymmetry.stabilizerUnitary 0 U) (x ∘ placement)
    (fun i => hx (placement i)) hr
  have hpos : 0 < value (x ∘ placement) (low 0) := SixPrincipal7Part0.p0_pos _ cover
  have hnn (i : Fin 27) : 0 ≤ value (x ∘ placement) (low i) := by
    fin_cases i
    · exact hpos.le
    · exact SixPrincipal7Part0.p1_nonneg _ cover
    · exact SixPrincipal7Part0.p2_nonneg _ cover
    · exact SixPrincipal7Part0.p3_nonneg _ cover
    · exact SixPrincipal7Part1.p4_nonneg _ cover
    · exact SixPrincipal7Part1.p5_nonneg _ cover
    · exact SixPrincipal7Part1.p6_nonneg _ cover
    · exact SixPrincipal7Part1.p7_nonneg _ cover
    · exact SixPrincipal7Part2.p8_nonneg _ cover
    · exact SixPrincipal7Part2.p9_nonneg _ cover
    · exact SixPrincipal7Part2.p10_nonneg _ cover
    · exact SixPrincipal7Part2.p11_nonneg _ cover
    · exact SixPrincipal7Part3.p12_nonneg _ cover
    · exact SixPrincipal7Part3.p13_nonneg _ cover
    · exact SixPrincipal7Part3.p14_nonneg _ cover
    · exact SixPrincipal7Part3.p15_nonneg _ cover
    · exact SixPrincipal7Part4.p16_nonneg _ cover
    · exact SixPrincipal7Part4.p17_nonneg _ cover
    · exact SixPrincipal7Part4.p18_nonneg _ cover
    · exact SixPrincipal7Part4.p19_nonneg _ cover
    · exact SixPrincipal7Part5.p20_nonneg _ cover
    · exact SixPrincipal7Part5.p21_nonneg _ cover
    · exact SixPrincipal7Part5.p22_nonneg _ cover
    · exact SixPrincipal7Part5.p23_nonneg _ cover
    · exact SixPrincipal7Part6.p24_nonneg _ cover
    · exact SixPrincipal7Part6.p25_nonneg _ cover
    · exact SixPrincipal7Part6.p26_nonneg _ cover
  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial]
  apply SectionCombination.value_pos_of_check 3 1 1 (terms 7) high 0 rest pieces identity_checked x hx
  · simpa only [high,SectionEmbedding.value_lift placement placement.injective] using hpos
  · intro t _
    simpa only [high,SectionEmbedding.value_lift placement placement.injective] using hnn t.2

end OMA.MDO4.SixPrincipalRow7
