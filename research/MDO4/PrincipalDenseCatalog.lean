import MDO4.PrincipalDenseCoded
import MDO4.PrincipalDense86Donors
import MDO4.CompactChamberTable
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck

/-! The genuine unitary budget in the four catalog sections. -/
namespace OMA.MDO4.PrincipalDenseCatalog

open scoped Matrix
open SectionExpression (Expr)
open CompactChamberTable
open FiveChamberGenerators PrincipalDense86Donors
open SectionEmbedding (liftTable)
open SectionFactorBudget (PositiveOnBudget)
open SixSectionData (axes terms)
open BudgetSymmetry (BudgetOn)
open PrincipalDenseCoded (Raw code use_budget)
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

set_option maxRecDepth 140000
set_option maxHeartbeats 0

private def costMap79_9 : Fin 3 ↪ Fin 6 := ⟨![0, 1, 4], by decide +kernel⟩

private def generators79 : Fin 5 → Expr 6 := ![differenceSquare 0 1 (1) (1),
    dcf costMap79_9,
    differenceSquare 0 5 (1) (1),
    differenceSquare 0 2 (1) (1),
    differenceSquare 3 5 (1) (1)]
private def strict79 : Fin 5 → Bool := ![false, false, false, false, false]
private def certificate79 : Certificate 6 5 :=
  ⟨terms 79,
   [⟨36, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨6, ![0, 1, 0, 0, 0, 0]⟩,
    ⟨6, ![1, 0, 0, 0, 0, 0]⟩],
   ![[⟨6, ![0, 0, 0, 0, 2, 1]⟩,
    ⟨12, ![0, 0, 0, 0, 2, 2]⟩,
    ⟨24, ![0, 0, 0, 1, 1, 2]⟩,
    ⟨42, ![0, 0, 0, 1, 2, 1]⟩,
    ⟨36, ![0, 0, 0, 1, 2, 2]⟩,
    ⟨6, ![0, 0, 0, 2, 1, 1]⟩,
    ⟨36, ![0, 0, 0, 2, 1, 2]⟩,
    ⟨36, ![0, 0, 0, 2, 2, 1]⟩,
    ⟨6, ![0, 0, 1, 0, 2, 0]⟩,
    ⟨24, ![0, 0, 1, 1, 2, 2]⟩,
    ⟨24, ![0, 0, 1, 2, 1, 2]⟩,
    ⟨24, ![0, 0, 1, 2, 2, 1]⟩,
    ⟨12, ![0, 0, 2, 0, 2, 0]⟩,
    ⟨24, ![0, 0, 2, 1, 2, 0]⟩,
    ⟨12, ![0, 0, 2, 2, 2, 0]⟩,
    ⟨6, ![0, 1, 0, 0, 2, 1]⟩,
    ⟨12, ![0, 1, 0, 1, 2, 1]⟩,
    ⟨6, ![0, 1, 0, 1, 2, 2]⟩,
    ⟨42, ![0, 1, 0, 2, 1, 1]⟩,
    ⟨6, ![0, 1, 0, 2, 1, 2]⟩,
    ⟨6, ![0, 1, 0, 2, 2, 1]⟩,
    ⟨6, ![0, 1, 1, 0, 2, 0]⟩,
    ⟨3, ![0, 1, 1, 0, 2, 1]⟩,
    ⟨12, ![0, 1, 1, 1, 2, 0]⟩,
    ⟨6, ![0, 1, 1, 1, 2, 1]⟩,
    ⟨3, ![0, 1, 1, 2, 1, 1]⟩,
    ⟨6, ![0, 1, 1, 2, 2, 0]⟩,
    ⟨2, ![0, 2, 0, 2, 1, 1]⟩,
    ⟨6, ![1, 0, 0, 1, 2, 2]⟩,
    ⟨6, ![1, 0, 0, 2, 1, 2]⟩,
    ⟨6, ![1, 0, 0, 2, 2, 1]⟩,
    ⟨4, ![1, 1, 0, 2, 1, 1]⟩],
   [⟨36, ![0, 1, 0, 0, 1, 0]⟩,
    ⟨24, ![0, 1, 0, 0, 1, 1]⟩,
    ⟨72, ![0, 1, 0, 1, 1, 0]⟩,
    ⟨18, ![0, 1, 0, 1, 1, 1]⟩,
    ⟨24, ![0, 1, 0, 2, 0, 1]⟩,
    ⟨36, ![0, 1, 0, 2, 1, 0]⟩,
    ⟨24, ![0, 1, 1, 0, 1, 0]⟩,
    ⟨6, ![0, 1, 1, 0, 1, 2]⟩,
    ⟨48, ![0, 1, 1, 1, 1, 0]⟩,
    ⟨6, ![0, 1, 1, 1, 1, 1]⟩,
    ⟨12, ![0, 1, 1, 1, 1, 2]⟩,
    ⟨12, ![0, 1, 1, 2, 0, 2]⟩,
    ⟨24, ![0, 1, 1, 2, 1, 0]⟩,
    ⟨12, ![0, 1, 1, 2, 1, 1]⟩,
    ⟨6, ![0, 1, 2, 0, 1, 1]⟩,
    ⟨6, ![0, 1, 2, 1, 1, 1]⟩,
    ⟨36, ![0, 2, 0, 0, 0, 0]⟩,
    ⟨6, ![0, 2, 0, 0, 1, 0]⟩,
    ⟨6, ![0, 2, 0, 0, 1, 1]⟩,
    ⟨72, ![0, 2, 0, 1, 0, 0]⟩,
    ⟨12, ![0, 2, 0, 1, 0, 1]⟩,
    ⟨12, ![0, 2, 0, 1, 1, 0]⟩,
    ⟨6, ![0, 2, 0, 1, 1, 1]⟩,
    ⟨36, ![0, 2, 0, 2, 0, 0]⟩,
    ⟨12, ![0, 2, 0, 2, 0, 1]⟩,
    ⟨6, ![0, 2, 0, 2, 1, 0]⟩,
    ⟨6, ![0, 2, 1, 0, 1, 0]⟩,
    ⟨6, ![0, 2, 1, 1, 0, 1]⟩,
    ⟨12, ![0, 2, 1, 1, 1, 0]⟩,
    ⟨6, ![0, 2, 1, 2, 0, 1]⟩,
    ⟨6, ![0, 2, 1, 2, 1, 0]⟩,
    ⟨6, ![0, 3, 0, 0, 0, 0]⟩,
    ⟨12, ![0, 3, 0, 1, 0, 0]⟩,
    ⟨6, ![0, 3, 0, 2, 0, 0]⟩],
   [⟨30, ![0, 1, 1, 1, 2, 0]⟩,
    ⟨48, ![0, 2, 0, 1, 1, 0]⟩],
   [⟨6, ![0, 1, 0, 0, 2, 1]⟩,
    ⟨12, ![0, 1, 0, 1, 2, 0]⟩,
    ⟨6, ![0, 1, 0, 2, 2, 0]⟩],
   [⟨6, ![1, 2, 0, 0, 1, 0]⟩]],
   [],
   36, ![3, 4, 2, 2, 2, 2], 17⟩

private theorem checked79 : check generators79 strict79 certificate79 = true := by
  decide +kernel

theorem row79_pos : PositiveOnBudget (axes 79) (terms 79) := by
  intro U x hx hc
  have h7 : 0 ≤ (generators79 0).value x :=
    differenceSquare_nonneg x 0 1 (1) (1)
  have h9 : 0 ≤ (generators79 1).value x :=
    dcf_nonneg U (axes 79) 0 costMap79_9 (by decide +kernel) x hx hc
  have h107 : 0 ≤ (generators79 2).value x :=
    differenceSquare_nonneg x 0 5 (1) (1)
  have h131 : 0 ≤ (generators79 3).value x :=
    differenceSquare_nonneg x 0 2 (1) (1)
  have h190 : 0 ≤ (generators79 4).value x :=
    differenceSquare_nonneg x 3 5 (1) (1)
  have hg (i : Fin 5) : 0 ≤ (generators79 i).value x := by
    fin_cases i
    · exact h7
    · exact h9
    · exact h107
    · exact h131
    · exact h190
  have hs (i : Fin 5) (hi : strict79 i = true) : 0 < (generators79 i).value x := by
    fin_cases i
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact section_pos _ _ _ checked79 x hx hg hs

private def costMap86_9 : Fin 3 ↪ Fin 6 := ⟨![0, 1, 3], by decide +kernel⟩

private def faceMap86_86 : Fin 3 → Fin 6 := ![0, 3, 4]

private def faceMap86_87 : Fin 4 → Fin 6 := ![0, 1, 3, 4]

private def costMap86_101 : Fin 3 ↪ Fin 6 := ⟨![0, 3, 4], by decide +kernel⟩

private def faceMap86_188 : Fin 5 → Fin 6 := ![0, 1, 2, 3, 4]

private def faceMap86_194 : Fin 5 → Fin 6 := ![0, 1, 5, 3, 4]

private def generators86 : Fin 7 → Expr 6 := ![dcf costMap86_9,
    .table (liftTable faceMap86_86 divisor86),
    .table (liftTable faceMap86_87 divisor87),
    crossed costMap86_101,
    differenceSquare 1 2 (1) (1),
    .table (liftTable faceMap86_188 divisor194),
    .table (liftTable faceMap86_194 divisor194)]
private def strict86 : Fin 7 → Bool := ![false, true, true, true, false, true, true]
private def certificate86 : Certificate 6 7 :=
  ⟨terms 86,
   [⟨96, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨16, ![0, 1, 0, 0, 0, 0]⟩],
   ![[⟨16, ![0, 0, 0, 1, 0, 1]⟩,
    ⟨32, ![0, 0, 0, 1, 0, 2]⟩,
    ⟨16, ![0, 0, 0, 1, 1, 1]⟩,
    ⟨32, ![0, 0, 0, 1, 1, 2]⟩,
    ⟨16, ![0, 0, 1, 1, 0, 0]⟩,
    ⟨236, ![0, 0, 1, 1, 0, 1]⟩,
    ⟨160, ![0, 0, 1, 1, 0, 2]⟩,
    ⟨16, ![0, 0, 1, 1, 1, 0]⟩,
    ⟨232, ![0, 0, 1, 1, 1, 1]⟩,
    ⟨64, ![0, 0, 1, 1, 1, 2]⟩,
    ⟨32, ![0, 0, 2, 1, 0, 0]⟩,
    ⟨159, ![0, 0, 2, 1, 0, 1]⟩,
    ⟨80, ![0, 0, 2, 1, 0, 2]⟩,
    ⟨32, ![0, 0, 2, 1, 1, 0]⟩,
    ⟨63, ![0, 0, 2, 1, 1, 1]⟩,
    ⟨16, ![0, 1, 0, 0, 0, 1]⟩,
    ⟨32, ![0, 1, 0, 0, 0, 2]⟩,
    ⟨16, ![0, 1, 0, 0, 1, 1]⟩,
    ⟨32, ![0, 1, 0, 0, 1, 2]⟩,
    ⟨32, ![0, 1, 0, 1, 0, 1]⟩,
    ⟨16, ![0, 1, 0, 1, 0, 2]⟩,
    ⟨48, ![0, 1, 0, 1, 1, 1]⟩,
    ⟨32, ![0, 1, 0, 1, 1, 2]⟩,
    ⟨16, ![0, 1, 0, 1, 2, 1]⟩,
    ⟨16, ![0, 1, 0, 1, 2, 2]⟩,
    ⟨16, ![0, 1, 1, 0, 0, 0]⟩,
    ⟨236, ![0, 1, 1, 0, 0, 1]⟩,
    ⟨160, ![0, 1, 1, 0, 0, 2]⟩,
    ⟨16, ![0, 1, 1, 0, 1, 0]⟩,
    ⟨232, ![0, 1, 1, 0, 1, 1]⟩,
    ⟨64, ![0, 1, 1, 0, 1, 2]⟩,
    ⟨32, ![0, 1, 1, 1, 0, 0]⟩,
    ⟨64, ![0, 1, 1, 1, 0, 1]⟩,
    ⟨32, ![0, 1, 1, 1, 0, 2]⟩,
    ⟨48, ![0, 1, 1, 1, 1, 0]⟩,
    ⟨96, ![0, 1, 1, 1, 1, 1]⟩,
    ⟨32, ![0, 1, 1, 1, 1, 2]⟩,
    ⟨16, ![0, 1, 1, 1, 2, 0]⟩,
    ⟨32, ![0, 1, 1, 1, 2, 1]⟩,
    ⟨32, ![0, 1, 2, 0, 0, 0]⟩,
    ⟨159, ![0, 1, 2, 0, 0, 1]⟩,
    ⟨80, ![0, 1, 2, 0, 0, 2]⟩,
    ⟨32, ![0, 1, 2, 0, 1, 0]⟩,
    ⟨63, ![0, 1, 2, 0, 1, 1]⟩,
    ⟨16, ![0, 1, 2, 1, 0, 0]⟩,
    ⟨32, ![0, 1, 2, 1, 0, 1]⟩,
    ⟨16, ![0, 1, 2, 1, 0, 2]⟩,
    ⟨32, ![0, 1, 2, 1, 1, 0]⟩,
    ⟨32, ![0, 1, 2, 1, 1, 1]⟩,
    ⟨16, ![0, 1, 2, 1, 2, 0]⟩,
    ⟨32, ![0, 2, 0, 0, 0, 1]⟩,
    ⟨16, ![0, 2, 0, 0, 0, 2]⟩,
    ⟨48, ![0, 2, 0, 0, 1, 1]⟩,
    ⟨32, ![0, 2, 0, 0, 1, 2]⟩,
    ⟨16, ![0, 2, 0, 0, 2, 1]⟩,
    ⟨16, ![0, 2, 0, 0, 2, 2]⟩,
    ⟨32, ![0, 2, 1, 0, 0, 0]⟩,
    ⟨64, ![0, 2, 1, 0, 0, 1]⟩,
    ⟨32, ![0, 2, 1, 0, 0, 2]⟩,
    ⟨48, ![0, 2, 1, 0, 1, 0]⟩,
    ⟨96, ![0, 2, 1, 0, 1, 1]⟩,
    ⟨32, ![0, 2, 1, 0, 1, 2]⟩,
    ⟨16, ![0, 2, 1, 0, 2, 0]⟩,
    ⟨32, ![0, 2, 1, 0, 2, 1]⟩,
    ⟨16, ![0, 2, 2, 0, 0, 0]⟩,
    ⟨32, ![0, 2, 2, 0, 0, 1]⟩,
    ⟨16, ![0, 2, 2, 0, 0, 2]⟩,
    ⟨32, ![0, 2, 2, 0, 1, 0]⟩,
    ⟨32, ![0, 2, 2, 0, 1, 1]⟩,
    ⟨16, ![0, 2, 2, 0, 2, 0]⟩,
    ⟨32, ![1, 0, 0, 1, 1, 1]⟩,
    ⟨16, ![1, 0, 0, 1, 2, 1]⟩,
    ⟨32, ![1, 0, 1, 1, 1, 0]⟩,
    ⟨16, ![1, 0, 1, 1, 2, 0]⟩,
    ⟨100, ![1, 0, 1, 1, 2, 1]⟩,
    ⟨1, ![1, 0, 2, 1, 1, 1]⟩],
   [⟨36, ![0, 0, 1, 1, 1, 1]⟩],
   [⟨48, ![0, 0, 0, 0, 0, 1]⟩,
    ⟨48, ![0, 0, 0, 0, 1, 1]⟩,
    ⟨48, ![0, 0, 1, 0, 0, 0]⟩,
    ⟨84, ![0, 0, 1, 0, 0, 1]⟩,
    ⟨48, ![0, 0, 1, 0, 1, 0]⟩,
    ⟨36, ![0, 0, 1, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0, 0, 1]⟩,
    ⟨16, ![0, 1, 0, 0, 0, 0]⟩,
    ⟨16, ![0, 1, 0, 0, 1, 0]⟩,
    ⟨16, ![0, 1, 0, 0, 1, 1]⟩,
    ⟨16, ![0, 1, 1, 0, 1, 0]⟩],
   [⟨48, ![1, 0, 0, 1, 1, 1]⟩,
    ⟨48, ![1, 0, 1, 1, 1, 0]⟩,
    ⟨240, ![1, 0, 1, 1, 1, 1]⟩],
   [⟨2, ![2, 0, 0, 2, 1, 1]⟩],
   [⟨48, ![0, 0, 0, 0, 0, 0]⟩],
   [⟨48, ![0, 0, 0, 0, 0, 0]⟩]],
   [[⟨1, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0, 0]⟩]],
   0, ![2, 4, 2, 2, 2, 2], 19⟩

private theorem checked86 : check generators86 strict86 certificate86 = true := by
  decide +kernel

theorem row86_pos : PositiveOnBudget (axes 86) (terms 86) := by
  intro U x hx hc
  have h9 : 0 ≤ (generators86 0).value x :=
    dcf_nonneg U (axes 86) 0 costMap86_9 (by decide +kernel) x hx hc
  have h86 : 0 < (generators86 1).value x :=
    lift_pos U 0 (TripleSectionData.axes 13) (axes 86) faceMap86_86
      (by decide +kernel) (by decide +kernel) divisor86 divisor86_pos x hx hc
  have h87 : 0 < (generators86 2).value x :=
    lift_pos U 0 (FourSectionData.axes 28) (axes 86) faceMap86_87
      (by decide +kernel) (by decide +kernel) divisor87 divisor87_pos x hx hc
  have h101 : 0 < (generators86 3).value x :=
    dff_pos U (axes 86) 0 costMap86_101 (by decide +kernel) x hx hc
  have h175 : 0 ≤ (generators86 4).value x :=
    differenceSquare_nonneg x 1 2 (1) (1)
  have h188 : 0 < (generators86 5).value x :=
    lift_pos U 0 (FiveSectionData.axes 56) (axes 86) faceMap86_188
      (by decide +kernel) (by decide +kernel) divisor194 divisor194_pos x hx hc
  have h194 : 0 < (generators86 6).value x :=
    lift_pos U 1 (FiveSectionData.axes 56) (axes 86) faceMap86_194
      (by decide +kernel) (by decide +kernel) divisor194 divisor194_pos x hx hc
  have hg (i : Fin 7) : 0 ≤ (generators86 i).value x := by
    fin_cases i
    · exact h9
    · exact h86.le
    · exact h87.le
    · exact h101.le
    · exact h175
    · exact h188.le
    · exact h194.le
  have hs (i : Fin 7) (hi : strict86 i = true) : 0 < (generators86 i).value x := by
    fin_cases i
    · change false = true at hi
      cases hi
    · exact h86
    · exact h87
    · exact h101
    · change false = true at hi
      cases hi
    · exact h188
    · exact h194
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact section_pos _ _ _ checked86 x hx hg hs

private theorem row81_pos : PositiveOnBudget (axes 81) (terms 81) :=
  fun _ x hx _ => SectionSupportTable.positive_of_coefficients (terms 81) (by decide +kernel) x hx

private theorem row82_pos : PositiveOnBudget (axes 82) (terms 82) :=
  fun _ x hx _ => SectionSupportTable.positive_of_coefficients (terms 82) (by decide +kernel) x hx

private theorem bounds79 : boundsCheck 79 = true := by decide +kernel

private theorem comparison79 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 79) (terms 79) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity79 : GaleNumeratorBudget.SectionIdentity (axes 79)
    (fun x => SectionPolynomial.value x (terms 79)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 79 bounds79 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison79

private theorem budget79 : BudgetOn (Finset.univ.map (axes 79)) :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 79) (Finset.Subset.refl _) (terms 79) identity79 row79_pos

private theorem code79 : code (Finset.univ.map (axes 79)) = 4666 := by decide +kernel

private theorem bounds81 : boundsCheck 81 = true := by decide +kernel

private theorem comparison81 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 81) (terms 81) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity81 : GaleNumeratorBudget.SectionIdentity (axes 81)
    (fun x => SectionPolynomial.value x (terms 81)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 81 bounds81 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison81

private theorem budget81 : BudgetOn (Finset.univ.map (axes 81)) :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 81) (Finset.Subset.refl _) (terms 81) identity81 row81_pos

private theorem code81 : code (Finset.univ.map (axes 81)) = 4662 := by decide +kernel

private theorem bounds82 : boundsCheck 82 = true := by decide +kernel

private theorem comparison82 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 82) (terms 82) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity82 : GaleNumeratorBudget.SectionIdentity (axes 82)
    (fun x => SectionPolynomial.value x (terms 82)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 82 bounds82 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison82

private theorem budget82 : BudgetOn (Finset.univ.map (axes 82)) :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 82) (Finset.Subset.refl _) (terms 82) identity82 row82_pos

private theorem code82 : code (Finset.univ.map (axes 82)) = 4661 := by decide +kernel

private theorem bounds86 : boundsCheck 86 = true := by decide +kernel

private theorem comparison86 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 86) (terms 86) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity86 : GaleNumeratorBudget.SectionIdentity (axes 86)
    (fun x => SectionPolynomial.value x (terms 86)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 86 bounds86 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison86

private theorem budget86 : BudgetOn (Finset.univ.map (axes 86)) :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 86) (Finset.Subset.refl _) (terms 86) identity86 row86_pos

private theorem code86 : code (Finset.univ.map (axes 86)) = 4637 := by decide +kernel

theorem certified : Raw [4666,4662,4661,4637] := by
  intro V A M μ x hA hμ hx hg hn hcode
  rcases List.mem_cons.mp hcode with h | h
  · exact use_budget budget79 V A M μ x hA hμ hx hg hn (h.trans code79.symm)
  · rcases List.mem_cons.mp h with h | h
    · exact use_budget budget81 V A M μ x hA hμ hx hg hn (h.trans code81.symm)
    · rcases List.mem_cons.mp h with h | h
      · exact use_budget budget82 V A M μ x hA hμ hx hg hn (h.trans code82.symm)
      · exact use_budget budget86 V A M μ x hA hμ hx hg hn ((List.mem_singleton.mp h).trans code86.symm)

end OMA.MDO4.PrincipalDenseCatalog
