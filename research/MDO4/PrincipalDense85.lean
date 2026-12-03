import MDO4.PrincipalDenseCoded
import MDO4.PrincipalDense85Donors
import MDO4.CompactChamberTable
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck

/-! Verify the original finite cone certificate at section 85. -/
namespace OMA.MDO4.PrincipalDense85

open scoped Matrix
open SectionExpression (Expr)
open CompactChamberTable
open FiveChamberGenerators PrincipalDense85Donors
open SectionEmbedding (liftTable)
open SectionFactorBudget (PositiveOnBudget)
open SixSectionData (axes terms)
open BudgetSymmetry (BudgetOn)
open PrincipalDenseCoded (Raw code use_budget)
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

set_option maxRecDepth 140000
set_option maxHeartbeats 0

private def costMap85_9 : Fin 3 ↪ Fin 6 := ⟨![0, 1, 3], by decide +kernel⟩

private def faceMap85_86 : Fin 3 → Fin 6 := ![0, 3, 4]

private def faceMap85_87 : Fin 4 → Fin 6 := ![0, 1, 3, 4]

private def costMap85_101 : Fin 3 ↪ Fin 6 := ⟨![0, 3, 4], by decide +kernel⟩

private def faceMap85_187 : Fin 5 → Fin 6 := ![0, 1, 2, 3, 4]

private def faceMap85_194 : Fin 5 → Fin 6 := ![0, 1, 5, 3, 4]

private def generators85 : Fin 14 → Expr 6 := ![differenceSquare 0 1 (1) (1),
    dcf costMap85_9,
    differenceSquare 1 3 (1) (1),
    .table (liftTable faceMap85_86 divisor86),
    .table (liftTable faceMap85_87 divisor87),
    differenceSquare 0 3 (1) (1),
    crossed costMap85_101,
    differenceSquare 0 2 (1) (1),
    differenceSquare 0 4 (1) (1),
    differenceSquare 2 4 (1) (1),
    .table (liftTable faceMap85_187 (FiveSectionData.terms 51)),
    .table (liftTable faceMap85_194 divisor194),
    differenceSquare 0 5 (1) (1),
    differenceSquare 2 5 (1) (1)]
private def strict85 : Fin 14 → Bool := ![false, false, false, true, true, false, true, false, false, false, true, true, false, false]
private def certificate85 : Certificate 6 14 :=
  ⟨terms 85,
   [⟨2549568, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨228960, ![0, 1, 0, 0, 0, 0]⟩,
    ⟨522912, ![1, 0, 0, 0, 0, 0]⟩],
   ![[⟨522912, ![0, 0, 1, 1, 0, 2]⟩,
    ⟨330480, ![0, 0, 1, 2, 0, 0]⟩,
    ⟨3072480, ![0, 0, 1, 2, 0, 1]⟩,
    ⟨2549568, ![0, 0, 1, 2, 0, 2]⟩,
    ⟨2091648, ![0, 0, 1, 2, 1, 2]⟩,
    ⟨1797696, ![0, 0, 2, 1, 0, 1]⟩,
    ⟨2549568, ![0, 0, 2, 1, 0, 2]⟩,
    ⟨2091648, ![0, 0, 2, 1, 1, 2]⟩,
    ⟨686880, ![0, 0, 2, 2, 0, 0]⟩,
    ⟨2549568, ![0, 0, 2, 2, 0, 1]⟩,
    ⟨101520, ![0, 0, 2, 2, 1, 0]⟩,
    ⟨2091648, ![0, 0, 2, 2, 1, 1]⟩,
    ⟨163884, ![0, 1, 1, 1, 0, 1]⟩,
    ⟨2778528, ![0, 1, 1, 1, 0, 2]⟩,
    ⟨845520, ![0, 1, 1, 1, 1, 1]⟩,
    ⟨3889344, ![0, 1, 1, 1, 1, 2]⟩,
    ⟨228960, ![0, 1, 1, 2, 0, 0]⟩,
    ⟨457920, ![0, 1, 1, 2, 0, 1]⟩,
    ⟨228960, ![0, 1, 1, 2, 0, 2]⟩,
    ⟨457920, ![0, 1, 1, 2, 1, 0]⟩,
    ⟨915840, ![0, 1, 1, 2, 1, 1]⟩,
    ⟨129984, ![0, 1, 1, 2, 2, 1]⟩,
    ⟨228960, ![0, 1, 2, 1, 0, 2]⟩,
    ⟨228960, ![0, 1, 2, 2, 0, 1]⟩,
    ⟨174304, ![0, 2, 1, 1, 0, 2]⟩,
    ⟨522912, ![1, 0, 1, 2, 0, 2]⟩,
    ⟨293952, ![1, 0, 2, 1, 0, 1]⟩,
    ⟨522912, ![1, 0, 2, 1, 0, 2]⟩,
    ⟨146976, ![1, 0, 2, 1, 1, 1]⟩,
    ⟨127440, ![1, 0, 2, 2, 0, 0]⟩,
    ⟨522912, ![1, 0, 2, 2, 0, 1]⟩,
    ⟨271854, ![1, 1, 1, 1, 0, 1]⟩,
    ⟨642560, ![1, 1, 1, 1, 0, 2]⟩,
    ⟨914910, ![1, 1, 1, 1, 1, 1]⟩,
    ⟨282624, ![1, 1, 1, 1, 1, 2]⟩,
    ⟨127440, ![1, 1, 1, 2, 0, 0]⟩,
    ⟨146976, ![1, 1, 1, 2, 0, 1]⟩,
    ⟨479088, ![1, 1, 1, 2, 1, 1]⟩],
   [⟨321816, ![0, 1, 0, 1, 0, 1]⟩,
    ⟨223872, ![0, 1, 0, 1, 0, 2]⟩,
    ⟨161544, ![0, 1, 0, 1, 1, 1]⟩,
    ⟨1797696, ![0, 1, 1, 0, 0, 2]⟩,
    ⟨1373760, ![0, 1, 1, 1, 0, 0]⟩,
    ⟨1274784, ![0, 1, 1, 1, 0, 1]⟩,
    ⟨4605120, ![0, 1, 1, 1, 1, 0]⟩,
    ⟨3954336, ![0, 1, 1, 1, 1, 1]⟩,
    ⟨3689280, ![0, 1, 1, 1, 2, 0]⟩,
    ⟨2887680, ![0, 1, 1, 1, 2, 1]⟩,
    ⟨321816, ![0, 2, 0, 0, 0, 1]⟩,
    ⟨223872, ![0, 2, 0, 0, 0, 2]⟩,
    ⟨161544, ![0, 2, 0, 0, 1, 1]⟩,
    ⟨457920, ![0, 2, 0, 1, 0, 1]⟩,
    ⟨228960, ![0, 2, 0, 1, 0, 2]⟩,
    ⟨915840, ![0, 2, 0, 1, 1, 1]⟩,
    ⟨457920, ![0, 2, 0, 1, 1, 2]⟩,
    ⟨457920, ![0, 2, 0, 1, 2, 1]⟩,
    ⟨228960, ![0, 2, 0, 1, 2, 2]⟩,
    ⟨457920, ![0, 2, 1, 0, 0, 2]⟩,
    ⟨356400, ![0, 2, 1, 1, 0, 0]⟩,
    ⟨375936, ![0, 2, 1, 1, 0, 1]⟩,
    ⟨686880, ![0, 2, 1, 1, 1, 0]⟩,
    ⟨708048, ![0, 2, 1, 1, 1, 1]⟩,
    ⟨457920, ![0, 2, 1, 1, 2, 0]⟩,
    ⟨457920, ![0, 3, 0, 0, 0, 1]⟩,
    ⟨228960, ![0, 3, 0, 0, 0, 2]⟩,
    ⟨915840, ![0, 3, 0, 0, 1, 1]⟩,
    ⟨457920, ![0, 3, 0, 0, 1, 2]⟩,
    ⟨457920, ![0, 3, 0, 0, 2, 1]⟩,
    ⟨228960, ![0, 3, 0, 0, 2, 2]⟩,
    ⟨544416, ![1, 0, 0, 1, 2, 1]⟩,
    ⟨1045824, ![1, 0, 1, 1, 1, 2]⟩,
    ⟨686880, ![1, 0, 1, 1, 2, 0]⟩,
    ⟨1045824, ![1, 0, 2, 0, 1, 2]⟩,
    ⟨483840, ![1, 0, 2, 1, 1, 0]⟩,
    ⟨1045824, ![1, 0, 2, 1, 1, 1]⟩,
    ⟨141192, ![1, 1, 0, 1, 1, 1]⟩,
    ⟨162816, ![1, 1, 0, 1, 1, 2]⟩,
    ⟨470640, ![1, 1, 0, 1, 2, 1]⟩,
    ⟨76320, ![1, 1, 0, 1, 2, 2]⟩,
    ⟨1144800, ![1, 1, 1, 0, 1, 2]⟩,
    ⟨12960, ![1, 1, 1, 0, 2, 0]⟩,
    ⟨751872, ![1, 1, 1, 0, 2, 1]⟩,
    ⟨522912, ![1, 1, 1, 0, 2, 2]⟩,
    ⟨1222560, ![1, 1, 1, 1, 1, 0]⟩,
    ⟨967680, ![1, 1, 1, 1, 2, 0]⟩,
    ⟨1045824, ![1, 1, 1, 1, 2, 1]⟩,
    ⟨305280, ![1, 2, 0, 0, 2, 1]⟩,
    ⟨76320, ![1, 2, 0, 0, 2, 2]⟩,
    ⟨50880, ![2, 0, 0, 1, 2, 1]⟩],
   [⟨145824, ![1, 1, 1, 0, 2, 2]⟩],
   [⟨211680, ![0, 0, 1, 1, 1, 0]⟩,
    ⟨2715132, ![0, 0, 1, 1, 1, 1]⟩,
    ⟨164088, ![0, 2, 0, 0, 1, 1]⟩,
    ⟨108000, ![0, 2, 1, 0, 1, 0]⟩,
    ⟨35616, ![1, 0, 0, 1, 0, 1]⟩,
    ⟨106848, ![1, 0, 0, 1, 1, 1]⟩,
    ⟨604800, ![1, 0, 1, 0, 1, 0]⟩,
    ⟨588276, ![1, 0, 1, 0, 1, 1]⟩,
    ⟨241920, ![1, 0, 1, 1, 0, 0]⟩,
    ⟨725760, ![1, 0, 1, 1, 1, 0]⟩,
    ⟨653640, ![1, 0, 1, 1, 1, 1]⟩,
    ⟨12720, ![1, 1, 0, 0, 1, 1]⟩,
    ⟨241920, ![1, 1, 1, 0, 1, 0]⟩,
    ⟨261456, ![1, 1, 1, 0, 1, 1]⟩],
   [⟨146280, ![0, 1, 0, 0, 0, 1]⟩,
    ⟨10176, ![0, 1, 0, 0, 0, 2]⟩,
    ⟨170448, ![0, 1, 0, 0, 1, 1]⟩,
    ⟨228960, ![0, 2, 0, 0, 0, 0]⟩,
    ⟨228960, ![0, 2, 0, 0, 1, 0]⟩,
    ⟨123744, ![1, 0, 0, 0, 0, 0]⟩,
    ⟨10176, ![1, 0, 0, 0, 0, 1]⟩,
    ⟨123744, ![1, 0, 0, 0, 1, 0]⟩,
    ⟨137376, ![1, 0, 0, 0, 1, 1]⟩,
    ⟨362880, ![1, 0, 1, 0, 0, 0]⟩,
    ⟨326820, ![1, 0, 1, 0, 0, 1]⟩,
    ⟨37248, ![1, 1, 0, 0, 0, 0]⟩,
    ⟨37248, ![1, 1, 0, 0, 1, 0]⟩,
    ⟨76320, ![1, 1, 0, 0, 1, 1]⟩],
   [⟨1764828, ![0, 2, 1, 0, 0, 1]⟩,
    ⟨362880, ![1, 0, 1, 0, 2, 0]⟩,
    ⟨76320, ![1, 2, 0, 0, 2, 1]⟩],
   [⟨1032864, ![1, 0, 0, 1, 1, 1]⟩,
    ⟨4626720, ![1, 0, 1, 1, 1, 0]⟩,
    ⟨132288, ![2, 0, 0, 0, 1, 1]⟩,
    ⟨315456, ![2, 0, 0, 1, 0, 1]⟩,
    ⟨784368, ![2, 0, 1, 1, 1, 1]⟩],
   [⟨1074840, ![0, 2, 0, 1, 0, 1]⟩,
    ⟨381600, ![0, 2, 0, 1, 1, 1]⟩,
    ⟨66144, ![0, 2, 0, 1, 2, 2]⟩,
    ⟨70935, ![0, 3, 0, 1, 0, 1]⟩,
    ⟨76320, ![0, 3, 0, 1, 1, 2]⟩,
    ⟨228960, ![0, 3, 0, 2, 1, 1]⟩,
    ⟨228960, ![0, 3, 0, 2, 2, 1]⟩,
    ⟨152640, ![1, 2, 0, 1, 0, 1]⟩,
    ⟨76320, ![1, 2, 0, 1, 1, 2]⟩,
    ⟨76320, ![1, 2, 0, 2, 1, 1]⟩],
   [⟨45792, ![1, 0, 0, 2, 0, 1]⟩,
    ⟨362880, ![1, 0, 1, 2, 0, 0]⟩],
   [⟨141312, ![1, 2, 0, 1, 0, 1]⟩],
   [⟨463008, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨39072, ![1, 0, 0, 0, 0, 0]⟩],
   [⟨2086560, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨2315520, ![0, 1, 0, 0, 0, 0]⟩,
    ⟨360096, ![1, 0, 0, 0, 0, 0]⟩,
    ⟨446592, ![1, 1, 0, 0, 0, 0]⟩],
   [⟨336960, ![0, 2, 1, 1, 0, 0]⟩],
   [⟨483840, ![1, 2, 0, 1, 0, 0]⟩,
    ⟨1196640, ![1, 2, 0, 1, 1, 0]⟩,
    ⟨223872, ![1, 2, 0, 2, 2, 0]⟩,
    ⟨488448, ![2, 0, 0, 2, 2, 0]⟩]],
   [],
   0, ![3, 4, 2, 2, 2, 2], 33⟩

private theorem checked85 : check generators85 strict85 certificate85 = true := by
  decide +kernel

theorem row85_pos : PositiveOnBudget (axes 85) (terms 85) := by
  intro U x hx hc
  have h7 : 0 ≤ (generators85 0).value x :=
    differenceSquare_nonneg x 0 1 (1) (1)
  have h9 : 0 ≤ (generators85 1).value x :=
    dcf_nonneg U (axes 85) 0 costMap85_9 (by decide +kernel) x hx hc
  have h17 : 0 ≤ (generators85 2).value x :=
    differenceSquare_nonneg x 1 3 (1) (1)
  have h86 : 0 < (generators85 3).value x :=
    lift_pos U 0 (TripleSectionData.axes 13) (axes 85) faceMap85_86
      (by decide +kernel) (by decide +kernel) divisor86 divisor86_pos x hx hc
  have h87 : 0 < (generators85 4).value x :=
    lift_pos U 0 (FourSectionData.axes 28) (axes 85) faceMap85_87
      (by decide +kernel) (by decide +kernel) divisor87 divisor87_pos x hx hc
  have h89 : 0 ≤ (generators85 5).value x :=
    differenceSquare_nonneg x 0 3 (1) (1)
  have h101 : 0 < (generators85 6).value x :=
    dff_pos U (axes 85) 0 costMap85_101 (by decide +kernel) x hx hc
  have h131 : 0 ≤ (generators85 7).value x :=
    differenceSquare_nonneg x 0 2 (1) (1)
  have h164 : 0 ≤ (generators85 8).value x :=
    differenceSquare_nonneg x 0 4 (1) (1)
  have h166 : 0 ≤ (generators85 9).value x :=
    differenceSquare_nonneg x 2 4 (1) (1)
  have h187 : 0 < (generators85 10).value x :=
    lift_pos U 0 (FiveSectionData.axes 51) (axes 85) faceMap85_187
      (by decide +kernel) (by decide +kernel) (FiveSectionData.terms 51) PrincipalDense85Donors.Faces.row51_pos x hx hc
  have h194 : 0 < (generators85 11).value x :=
    lift_pos U 1 (FiveSectionData.axes 56) (axes 85) faceMap85_194
      (by decide +kernel) (by decide +kernel) divisor194 divisor194_pos x hx hc
  have h195 : 0 ≤ (generators85 12).value x :=
    differenceSquare_nonneg x 0 5 (1) (1)
  have h196 : 0 ≤ (generators85 13).value x :=
    differenceSquare_nonneg x 2 5 (1) (1)
  have hg (i : Fin 14) : 0 ≤ (generators85 i).value x := by
    fin_cases i
    · exact h7
    · exact h9
    · exact h17
    · exact h86.le
    · exact h87.le
    · exact h89
    · exact h101.le
    · exact h131
    · exact h164
    · exact h166
    · exact h187.le
    · exact h194.le
    · exact h195
    · exact h196
  have hs (i : Fin 14) (hi : strict85 i = true) : 0 < (generators85 i).value x := by
    fin_cases i
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · exact h86
    · exact h87
    · change false = true at hi
      cases hi
    · exact h101
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · exact h187
    · exact h194
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact section_pos _ _ _ checked85 x hx hg hs

private theorem bounds85 : boundsCheck 85 = true := by decide +kernel

private theorem comparison85 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 85) (terms 85) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity85 : GaleNumeratorBudget.SectionIdentity (axes 85)
    (fun x => SectionPolynomial.value x (terms 85)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 85 bounds85 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison85

private theorem budget85 : BudgetOn (Finset.univ.map (axes 85)) :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 85) (Finset.Subset.refl _) (terms 85) identity85 row85_pos

private theorem code85 : code (Finset.univ.map (axes 85)) = 4653 := by decide +kernel

theorem certified : Raw [4653] := by
  intro V A M μ x hA hμ hx hg hn hcode
  have h : code _ = 4653 := List.mem_singleton.mp hcode
  exact use_budget budget85 V A M μ x hA hμ hx hg hn (h.trans code85.symm)

end OMA.MDO4.PrincipalDense85
