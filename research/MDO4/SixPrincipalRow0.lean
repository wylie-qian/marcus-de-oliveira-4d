import MDO4.SixPrincipal0Part0
import MDO4.SixPrincipal0Part1
import MDO4.SixPrincipal0Part2
import MDO4.SixPrincipal0Part3
import MDO4.SixPrincipal0Part4
import MDO4.SixSectionData
import MDO4.SectionCombination

/-! Apply the principal charts to the original six-axis unitary budget. -/

namespace OMA.MDO4.SixPrincipalRow0

open SectionPolynomial (Term value)
open SixSectionData (axes terms)

set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

private def placement : Fin 3 ↪ Fin 6 := ⟨![5, 1, 2], by decide +kernel⟩
private def low : Fin 20 → List (Term 3) := ![SixPrincipal0Part0.p0, SixPrincipal0Part0.p1, SixPrincipal0Part0.p2, SixPrincipal0Part0.p3, SixPrincipal0Part1.p4, SixPrincipal0Part1.p5, SixPrincipal0Part1.p6, SixPrincipal0Part1.p7, SixPrincipal0Part2.p8, SixPrincipal0Part2.p9, SixPrincipal0Part2.p10, SixPrincipal0Part2.p11, SixPrincipal0Part3.p12, SixPrincipal0Part3.p13, SixPrincipal0Part3.p14, SixPrincipal0Part3.p15, SixPrincipal0Part4.p16, SixPrincipal0Part4.p17, SixPrincipal0Part4.p18, SixPrincipal0Part4.p19]
private def high (i : Fin 20) := SectionEmbedding.liftTable placement (low i)
private def rest : List (Term 6) := ProjectiveSection.natTable 4 [4864, 5888, 13120, 10048, 13184, 6016, 4288, 5312, 12736, 9664, 12992, 5824, 5056, 4880, 5904,
      13136, 10064, 13200, 6032, 4304, 5328, 12752, 9680, 13008, 5840, 5072, 4868, 5892, 13124, 10052,
      13188, 6020, 4292, 5316, 12740, 9668, 12996, 5828, 5060, 4884, 9044, 5012, 4308, 8660, 4820,
      13057, 14081, 37697, 26433, 37761, 14209, 12481, 13505, 37313, 26049, 37569, 14017, 13249, 8977, 10001,
      25425, 18257, 25489, 10129, 12497, 9425, 33233, 17873, 29393, 9937, 9169, 13061, 9989, 33605, 18245,
      29573, 10117, 8389, 9413, 25029, 17861, 25285, 9925, 9157, 8981, 17237, 9109, 8405, 16853, 8917,
      13058, 14082, 37698, 26434, 37762, 14210, 12482, 13506, 37314, 26050, 37570, 14018, 13250, 4882, 5906,
      13138, 10066, 13202, 6034, 12498, 5330, 29138, 9682, 21202, 5842, 5074, 13062, 5894, 29510, 10054,
      21382, 6022, 4294, 5318, 12742, 9670, 12998, 5830, 5062, 4886, 9046, 5014, 4310, 8662, 4822,
      4099, 5123, 12547, 13571, 12803, 13827, 4867, 5891, 12355, 13379, 37187, 34115, 37443, 30275, 13123,
      10051, 12419, 13443, 37251, 30083, 37507, 22147, 13187, 6019, 4291, 5315, 12739, 9667, 12995, 5827,
      5059, 4115, 5139, 8467, 9491, 4627, 5651, 12371, 9299, 24915, 17747, 12883, 9811, 12435, 5267,
      24979, 9619, 12947, 5779, 4307, 8659, 4819, 4103, 5127, 12551, 9479, 12807, 5639, 4871, 8263,
      9287, 24903, 17735, 25159, 9799, 9031, 4231, 5255, 12679, 9607, 12935, 5767, 4999, 4119, 8471,
      4631, 8279, 16727, 8791, 4247, 8599, 4759]
private def pieces : List (Term 6 × Fin 20) := [(⟨1, ![0, 0, 0, 0, 1, 0]⟩, 1),
  (⟨1, ![0, 0, 0, 0, 2, 0]⟩, 2),
  (⟨1, ![0, 0, 0, 1, 0, 0]⟩, 1),
  (⟨1, ![0, 0, 0, 1, 1, 0]⟩, 3),
  (⟨1, ![0, 0, 0, 1, 2, 0]⟩, 4),
  (⟨1, ![0, 0, 0, 2, 0, 0]⟩, 2),
  (⟨1, ![0, 0, 0, 2, 1, 0]⟩, 4),
  (⟨1, ![0, 0, 0, 2, 2, 0]⟩, 5),
  (⟨1, ![1, 0, 0, 0, 0, 0]⟩, 1),
  (⟨1, ![1, 0, 0, 0, 1, 0]⟩, 6),
  (⟨1, ![1, 0, 0, 0, 2, 0]⟩, 7),
  (⟨1, ![1, 0, 0, 1, 0, 0]⟩, 8),
  (⟨1, ![1, 0, 0, 1, 1, 0]⟩, 9),
  (⟨1, ![1, 0, 0, 1, 2, 0]⟩, 10),
  (⟨1, ![1, 0, 0, 2, 0, 0]⟩, 11),
  (⟨1, ![1, 0, 0, 2, 1, 0]⟩, 12),
  (⟨1, ![1, 0, 0, 2, 2, 0]⟩, 13),
  (⟨1, ![2, 0, 0, 0, 0, 0]⟩, 2),
  (⟨1, ![2, 0, 0, 0, 1, 0]⟩, 7),
  (⟨1, ![2, 0, 0, 0, 2, 0]⟩, 14),
  (⟨1, ![2, 0, 0, 1, 0, 0]⟩, 11),
  (⟨1, ![2, 0, 0, 1, 1, 0]⟩, 15),
  (⟨1, ![2, 0, 0, 1, 2, 0]⟩, 16),
  (⟨1, ![2, 0, 0, 2, 0, 0]⟩, 17),
  (⟨1, ![2, 0, 0, 2, 1, 0]⟩, 18),
  (⟨1, ![2, 0, 0, 2, 2, 0]⟩, 19)]

private theorem identity_checked : SectionCombination.check 3 1 1 (terms 0) high 0 rest pieces = true := by
  decide +kernel

theorem evaluate_pos : SectionFactorBudget.PositiveOnBudget (axes 0) (terms 0) := by
  intro U x hx hc
  have hr := SectionEmbedding.restrict_budget U 0 PrincipalCharts.firstThree (axes 0) placement
    (by decide +kernel) x hx hc
  have cover := PrincipalCharts.unitary_three (BudgetSymmetry.stabilizerUnitary 0 U) (x ∘ placement)
    (fun i => hx (placement i)) hr
  have hpos : 0 < value (x ∘ placement) (low 0) := SixPrincipal0Part0.p0_pos _ cover
  have hnn (i : Fin 20) : 0 ≤ value (x ∘ placement) (low i) := by
    fin_cases i
    · exact hpos.le
    · exact SixPrincipal0Part0.p1_nonneg _ cover
    · exact SixPrincipal0Part0.p2_nonneg _ cover
    · exact SixPrincipal0Part0.p3_nonneg _ cover
    · exact SixPrincipal0Part1.p4_nonneg _ cover
    · exact SixPrincipal0Part1.p5_nonneg _ cover
    · exact SixPrincipal0Part1.p6_nonneg _ cover
    · exact SixPrincipal0Part1.p7_nonneg _ cover
    · exact SixPrincipal0Part2.p8_nonneg _ cover
    · exact SixPrincipal0Part2.p9_nonneg _ cover
    · exact SixPrincipal0Part2.p10_nonneg _ cover
    · exact SixPrincipal0Part2.p11_nonneg _ cover
    · exact SixPrincipal0Part3.p12_nonneg _ cover
    · exact SixPrincipal0Part3.p13_nonneg _ cover
    · exact SixPrincipal0Part3.p14_nonneg _ cover
    · exact SixPrincipal0Part3.p15_nonneg _ cover
    · exact SixPrincipal0Part4.p16_nonneg _ cover
    · exact SixPrincipal0Part4.p17_nonneg _ cover
    · exact SixPrincipal0Part4.p18_nonneg _ cover
    · exact SixPrincipal0Part4.p19_nonneg _ cover
  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial]
  apply SectionCombination.value_pos_of_check 3 1 1 (terms 0) high 0 rest pieces identity_checked x hx
  · simpa only [high,SectionEmbedding.value_lift placement placement.injective] using hpos
  · intro t _
    simpa only [high,SectionEmbedding.value_lift placement placement.injective] using hnn t.2

end OMA.MDO4.SixPrincipalRow0
