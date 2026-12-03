import MDO4.CompactChamberTable
import MDO4.SixChamberMergedCosts
import MDO4.FourSectionData
import MDO4.FiveSectionData

/-! Direct unitary cost and square certificates for the face factors of sections 48 and 57. -/
namespace OMA.MDO4.OnePrincipalClosedLowerFactors

open SectionExpression (Expr)
open SectionPolynomial (Term)
open SectionFactorBudget (PositiveOnBudget)
open CompactChamberTable FiveChamberGenerators

set_option Elab.async false
set_option maxRecDepth 140000
set_option maxHeartbeats 0

namespace F4

def factor : List (Term 4) := [⟨1, ![0,0,0,0]⟩, ⟨2, ![0,0,0,1]⟩, ⟨1, ![0,0,0,2]⟩, ⟨2, ![0,0,1,0]⟩, ⟨2, ![0,0,1,1]⟩, ⟨1, ![0,0,2,0]⟩, ⟨2, ![0,1,0,0]⟩, ⟨2, ![0,1,0,1]⟩, ⟨4, ![0,1,1,0]⟩, ⟨1, ![0,1,1,1]⟩, ⟨-1, ![0,1,1,2]⟩, ⟨2, ![0,1,2,0]⟩, ⟨-1, ![0,1,2,1]⟩, ⟨1, ![0,2,0,0]⟩, ⟨2, ![0,2,1,0]⟩, ⟨-1, ![0,2,1,1]⟩, ⟨1, ![0,2,2,0]⟩, ⟨-1, ![0,2,2,1]⟩, ⟨1, ![1,0,0,0]⟩, ⟨2, ![1,0,0,1]⟩, ⟨1, ![1,0,0,2]⟩, ⟨2, ![1,0,1,0]⟩, ⟨1, ![1,0,1,1]⟩, ⟨-1, ![1,0,1,2]⟩, ⟨1, ![1,0,2,0]⟩, ⟨-1, ![1,0,2,1]⟩, ⟨2, ![1,1,0,0]⟩, ⟨1, ![1,1,0,1]⟩, ⟨-1, ![1,1,0,2]⟩, ⟨3, ![1,1,1,0]⟩, ⟨1, ![1,1,1,2]⟩, ⟨1, ![1,1,2,0]⟩, ⟨-1, ![1,1,2,1]⟩, ⟨1, ![1,2,0,0]⟩, ⟨-1, ![1,2,0,1]⟩, ⟨1, ![1,2,1,0]⟩, ⟨-1, ![1,2,1,1]⟩, ⟨1, ![2,0,0,1]⟩, ⟨1, ![2,0,0,2]⟩, ⟨1, ![2,0,1,1]⟩, ⟨1, ![2,1,0,1]⟩, ⟨1, ![2,1,1,1]⟩, ⟨-1, ![2,1,1,2]⟩]
private def projection14_4 : Fin 3 ↪ Fin 4 := ⟨![3,1,2], by decide +kernel⟩
private def projection14_5 : Fin 4 ↪ Fin 4 := ⟨![0,1,2,3], by decide +kernel⟩
private def projection14_6 : Fin 4 ↪ Fin 4 := ⟨![0,1,2,3], by decide +kernel⟩
private def projection14_7 : Fin 4 ↪ Fin 4 := ⟨![0,1,2,3], by decide +kernel⟩

private def generators : Fin 8 → Expr 4 := ![differenceSquare 0 1 1 1,differenceSquare 0 2 1 1,differenceSquare 1 3 1 1,differenceSquare 2 3 1 1,crossed projection14_4,SixChamberMergedCosts.merged projection14_5,SixChamberMergedCosts.shifted false projection14_6,SixChamberMergedCosts.shifted true projection14_7]
private def strict : Fin 8 → Bool := ![false,false,false,false,true,false,false,false]
private def certificate : Certificate 4 8 :=
  ⟨factor, [⟨240, ![0,0,0,0]⟩, ⟨28, ![0,0,0,1]⟩, ⟨64, ![0,0,1,0]⟩, ⟨8, ![0,0,1,1]⟩, ⟨52, ![0,1,0,0]⟩, ⟨20, ![0,1,0,1]⟩, ⟨8, ![1,0,0,1]⟩],
   ![[⟨5, ![1,0,1,3]⟩],
    [⟨5, ![1,1,0,3]⟩],
    [⟨20, ![1,0,0,1]⟩, ⟨8, ![2,0,1,1]⟩],
    [⟨8, ![2,1,0,1]⟩],
    [⟨240, ![0,0,0,0]⟩, ⟨80, ![0,0,1,0]⟩, ⟨8, ![0,0,1,1]⟩, ⟨60, ![0,1,0,0]⟩, ⟨20, ![0,1,0,1]⟩, ⟨56, ![0,1,1,1]⟩, ⟨80, ![1,0,1,0]⟩, ⟨60, ![1,1,0,0]⟩, ⟨116, ![1,1,1,0]⟩, ⟨164, ![2,0,0,1]⟩, ⟨64, ![2,0,1,1]⟩, ⟨16, ![2,1,0,1]⟩, ⟨4, ![2,1,0,2]⟩],
    [⟨8, ![1,1,1,2]⟩, ⟨5, ![2,0,0,2]⟩],
    [⟨108, ![0,0,0,1]⟩, ⟨8, ![0,0,0,2]⟩, ⟨232, ![0,1,0,0]⟩, ⟨80, ![0,1,0,1]⟩, ⟨20, ![0,1,0,2]⟩, ⟨188, ![0,1,1,0]⟩, ⟨52, ![0,2,0,0]⟩, ⟨20, ![0,2,0,1]⟩, ⟨52, ![0,2,1,0]⟩, ⟨20, ![0,2,1,1]⟩, ⟨8, ![1,0,0,2]⟩, ⟨36, ![1,1,1,1]⟩],
    [⟨160, ![0,0,0,1]⟩, ⟨20, ![0,0,0,2]⟩, ⟨224, ![0,0,1,0]⟩, ⟨92, ![0,0,1,1]⟩, ⟨8, ![0,0,1,2]⟩, ⟨64, ![0,0,2,0]⟩, ⟨8, ![0,0,2,1]⟩, ⟨168, ![0,1,1,0]⟩, ⟨64, ![0,1,2,0]⟩, ⟨8, ![0,1,2,1]⟩, ⟨8, ![1,0,0,2]⟩, ⟨8, ![2,1,0,2]⟩]], [], 0, ![3,3,3,3], 19⟩

private theorem checked : check generators strict certificate = true := by decide +kernel

/-- The coefficient identity has 27 positive residual coefficients. -/
theorem factor_pos : PositiveOnBudget (FourSectionData.axes 14) factor := by
  intro U x hx hc
  have h0 : 0 ≤ (generators 0).value x :=
    differenceSquare_nonneg x 0 1 1 1
  have h1 : 0 ≤ (generators 1).value x :=
    differenceSquare_nonneg x 0 2 1 1
  have h2 : 0 ≤ (generators 2).value x :=
    differenceSquare_nonneg x 1 3 1 1
  have h3 : 0 ≤ (generators 3).value x :=
    differenceSquare_nonneg x 2 3 1 1
  have h4 : 0 < (generators 4).value x :=
    ccf_pos U (FourSectionData.axes 14) 0 projection14_4 (by decide +kernel) x hx hc
  have h5 : 0 ≤ (generators 5).value x :=
    SixChamberMergedCosts.merged_nonneg U (FourSectionData.axes 14) 0 projection14_5 (by decide +kernel) x hx hc
  have h6 : 0 < (generators 6).value x :=
    SixChamberMergedCosts.shifted_pos U false (FourSectionData.axes 14) 0 projection14_6 (by decide +kernel) x hx hc
  have h7 : 0 < (generators 7).value x :=
    SixChamberMergedCosts.shifted_pos U true (FourSectionData.axes 14) 0 projection14_7 (by decide +kernel) x hx hc
  have hg (i : Fin 8) : 0 ≤ (generators i).value x := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4.le
    · exact h5
    · exact h6.le
    · exact h7.le
  have hs (i : Fin 8) (hi : strict i = true) : 0 < (generators i).value x := by
    fin_cases i
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · exact h4
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact section_pos _ _ _ checked x hx hg hs

end F4

namespace F5

def factor : List (Term 4) := [⟨1, ![0,0,0,0]⟩, ⟨1, ![0,0,0,1]⟩, ⟨1, ![0,0,1,0]⟩, ⟨1, ![0,1,0,0]⟩, ⟨1, ![0,1,1,0]⟩, ⟨-1, ![0,1,1,1]⟩, ⟨1, ![1,0,0,0]⟩, ⟨1, ![1,0,0,1]⟩, ⟨1, ![1,0,1,0]⟩, ⟨1, ![1,1,0,0]⟩, ⟨1, ![1,1,1,0]⟩]
private def projection36_0 : Fin 3 ↪ Fin 4 := ⟨![3,1,2], by decide +kernel⟩

private def generators : Fin 1 → Expr 4 := ![crossed projection36_0]
private def strict : Fin 1 → Bool := ![true]
private def certificate : Certificate 4 1 :=
  ⟨factor, [⟨1, ![0,0,0,0]⟩],
   ![[⟨1, ![0,0,0,0]⟩]], [], 0, ![1,1,1,1], 8⟩

private theorem checked : check generators strict certificate = true := by decide +kernel

/-- The coefficient identity has 5 positive residual coefficients. -/
theorem factor_pos : PositiveOnBudget (FourSectionData.axes 36) factor := by
  intro U x hx hc
  have h0 : 0 < (generators 0).value x :=
    ccf_pos U (FourSectionData.axes 36) 8 projection36_0 (by decide +kernel) x hx hc
  have hg (i : Fin 1) : 0 ≤ (generators i).value x := by
    fin_cases i
    exact h0.le
  have hs (i : Fin 1) (_ : strict i = true) : 0 < (generators i).value x := by
    fin_cases i
    exact h0
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact section_pos _ _ _ checked x hx hg hs

end F5

namespace F6

def factor : List (Term 5) := [⟨1, ![0,0,0,0,0]⟩, ⟨2, ![0,0,0,0,1]⟩, ⟨1, ![0,0,0,0,2]⟩, ⟨2, ![0,0,0,1,0]⟩, ⟨4, ![0,0,0,1,1]⟩, ⟨2, ![0,0,0,1,2]⟩, ⟨1, ![0,0,0,2,0]⟩, ⟨2, ![0,0,0,2,1]⟩, ⟨1, ![0,0,0,2,2]⟩, ⟨3, ![0,0,1,0,0]⟩, ⟨4, ![0,0,1,0,1]⟩, ⟨1, ![0,0,1,0,2]⟩, ⟨6, ![0,0,1,1,0]⟩, ⟨8, ![0,0,1,1,1]⟩, ⟨2, ![0,0,1,1,2]⟩, ⟨3, ![0,0,1,2,0]⟩, ⟨4, ![0,0,1,2,1]⟩, ⟨1, ![0,0,1,2,2]⟩, ⟨3, ![0,0,2,0,0]⟩, ⟨2, ![0,0,2,0,1]⟩, ⟨6, ![0,0,2,1,0]⟩, ⟨4, ![0,0,2,1,1]⟩, ⟨3, ![0,0,2,2,0]⟩, ⟨2, ![0,0,2,2,1]⟩, ⟨1, ![0,0,3,0,0]⟩, ⟨2, ![0,0,3,1,0]⟩, ⟨1, ![0,0,3,2,0]⟩, ⟨3, ![0,1,0,0,0]⟩, ⟨4, ![0,1,0,0,1]⟩, ⟨1, ![0,1,0,0,2]⟩, ⟨6, ![0,1,0,1,0]⟩, ⟨8, ![0,1,0,1,1]⟩, ⟨2, ![0,1,0,1,2]⟩, ⟨3, ![0,1,0,2,0]⟩, ⟨4, ![0,1,0,2,1]⟩, ⟨1, ![0,1,0,2,2]⟩, ⟨9, ![0,1,1,0,0]⟩, ⟨7, ![0,1,1,0,1]⟩, ⟨18, ![0,1,1,1,0]⟩, ⟨15, ![0,1,1,1,1]⟩, ⟨1, ![0,1,1,1,2]⟩, ⟨9, ![0,1,1,2,0]⟩, ⟨8, ![0,1,1,2,1]⟩, ⟨1, ![0,1,1,2,2]⟩, ⟨9, ![0,1,2,0,0]⟩, ⟨2, ![0,1,2,0,1]⟩, ⟨-1, ![0,1,2,0,2]⟩, ⟨18, ![0,1,2,1,0]⟩, ⟨6, ![0,1,2,1,1]⟩, ⟨-1, ![0,1,2,1,2]⟩, ⟨9, ![0,1,2,2,0]⟩, ⟨4, ![0,1,2,2,1]⟩, ⟨3, ![0,1,3,0,0]⟩, ⟨-1, ![0,1,3,0,1]⟩, ⟨6, ![0,1,3,1,0]⟩, ⟨-1, ![0,1,3,1,1]⟩, ⟨3, ![0,1,3,2,0]⟩, ⟨3, ![0,2,0,0,0]⟩, ⟨2, ![0,2,0,0,1]⟩, ⟨6, ![0,2,0,1,0]⟩, ⟨4, ![0,2,0,1,1]⟩, ⟨3, ![0,2,0,2,0]⟩, ⟨2, ![0,2,0,2,1]⟩, ⟨9, ![0,2,1,0,0]⟩, ⟨2, ![0,2,1,0,1]⟩, ⟨-1, ![0,2,1,0,2]⟩, ⟨18, ![0,2,1,1,0]⟩, ⟨6, ![0,2,1,1,1]⟩, ⟨-1, ![0,2,1,1,2]⟩, ⟨9, ![0,2,1,2,0]⟩, ⟨4, ![0,2,1,2,1]⟩, ⟨9, ![0,2,2,0,0]⟩, ⟨-2, ![0,2,2,0,1]⟩, ⟨-1, ![0,2,2,0,2]⟩, ⟨18, ![0,2,2,1,0]⟩, ⟨-1, ![0,2,2,1,2]⟩, ⟨9, ![0,2,2,2,0]⟩, ⟨2, ![0,2,2,2,1]⟩, ⟨3, ![0,2,3,0,0]⟩, ⟨-2, ![0,2,3,0,1]⟩, ⟨6, ![0,2,3,1,0]⟩, ⟨-2, ![0,2,3,1,1]⟩, ⟨3, ![0,2,3,2,0]⟩, ⟨1, ![0,3,0,0,0]⟩, ⟨2, ![0,3,0,1,0]⟩, ⟨1, ![0,3,0,2,0]⟩, ⟨3, ![0,3,1,0,0]⟩, ⟨-1, ![0,3,1,0,1]⟩, ⟨6, ![0,3,1,1,0]⟩, ⟨-1, ![0,3,1,1,1]⟩, ⟨3, ![0,3,1,2,0]⟩, ⟨3, ![0,3,2,0,0]⟩, ⟨-2, ![0,3,2,0,1]⟩, ⟨6, ![0,3,2,1,0]⟩, ⟨-2, ![0,3,2,1,1]⟩, ⟨3, ![0,3,2,2,0]⟩, ⟨1, ![0,3,3,0,0]⟩, ⟨-1, ![0,3,3,0,1]⟩, ⟨2, ![0,3,3,1,0]⟩, ⟨-1, ![0,3,3,1,1]⟩, ⟨1, ![0,3,3,2,0]⟩, ⟨1, ![1,0,0,0,0]⟩, ⟨2, ![1,0,0,0,1]⟩, ⟨1, ![1,0,0,0,2]⟩, ⟨2, ![1,0,0,1,0]⟩, ⟨4, ![1,0,0,1,1]⟩, ⟨2, ![1,0,0,1,2]⟩, ⟨1, ![1,0,0,2,0]⟩, ⟨2, ![1,0,0,2,1]⟩, ⟨1, ![1,0,0,2,2]⟩, ⟨3, ![1,0,1,0,0]⟩, ⟨3, ![1,0,1,0,1]⟩, ⟨6, ![1,0,1,1,0]⟩, ⟨7, ![1,0,1,1,1]⟩, ⟨1, ![1,0,1,1,2]⟩, ⟨3, ![1,0,1,2,0]⟩, ⟨4, ![1,0,1,2,1]⟩, ⟨1, ![1,0,1,2,2]⟩, ⟨3, ![1,0,2,0,0]⟩, ⟨-1, ![1,0,2,0,2]⟩, ⟨6, ![1,0,2,1,0]⟩, ⟨2, ![1,0,2,1,1]⟩, ⟨-1, ![1,0,2,1,2]⟩, ⟨3, ![1,0,2,2,0]⟩, ⟨2, ![1,0,2,2,1]⟩, ⟨1, ![1,0,3,0,0]⟩, ⟨-1, ![1,0,3,0,1]⟩, ⟨2, ![1,0,3,1,0]⟩, ⟨-1, ![1,0,3,1,1]⟩, ⟨1, ![1,0,3,2,0]⟩, ⟨3, ![1,1,0,0,0]⟩, ⟨3, ![1,1,0,0,1]⟩, ⟨6, ![1,1,0,1,0]⟩, ⟨7, ![1,1,0,1,1]⟩, ⟨1, ![1,1,0,1,2]⟩, ⟨3, ![1,1,0,2,0]⟩, ⟨4, ![1,1,0,2,1]⟩, ⟨1, ![1,1,0,2,2]⟩, ⟨8, ![1,1,1,0,0]⟩, ⟨4, ![1,1,1,0,1]⟩, ⟨16, ![1,1,1,1,0]⟩, ⟨10, ![1,1,1,1,1]⟩, ⟨8, ![1,1,1,2,0]⟩, ⟨6, ![1,1,1,2,1]⟩, ⟨7, ![1,1,2,0,0]⟩, ⟨-1, ![1,1,2,0,1]⟩, ⟨14, ![1,1,2,1,0]⟩, ⟨1, ![1,1,2,1,1]⟩, ⟨-1, ![1,1,2,1,2]⟩, ⟨7, ![1,1,2,2,0]⟩, ⟨2, ![1,1,2,2,1]⟩, ⟨2, ![1,1,3,0,0]⟩, ⟨-2, ![1,1,3,0,1]⟩, ⟨4, ![1,1,3,1,0]⟩, ⟨-2, ![1,1,3,1,1]⟩, ⟨2, ![1,1,3,2,0]⟩, ⟨3, ![1,2,0,0,0]⟩, ⟨-1, ![1,2,0,0,2]⟩, ⟨6, ![1,2,0,1,0]⟩, ⟨2, ![1,2,0,1,1]⟩, ⟨-1, ![1,2,0,1,2]⟩, ⟨3, ![1,2,0,2,0]⟩, ⟨2, ![1,2,0,2,1]⟩, ⟨7, ![1,2,1,0,0]⟩, ⟨-1, ![1,2,1,0,1]⟩, ⟨14, ![1,2,1,1,0]⟩, ⟨1, ![1,2,1,1,1]⟩, ⟨-1, ![1,2,1,1,2]⟩, ⟨7, ![1,2,1,2,0]⟩, ⟨2, ![1,2,1,2,1]⟩, ⟨5, ![1,2,2,0,0]⟩, ⟨-2, ![1,2,2,0,1]⟩, ⟨1, ![1,2,2,0,2]⟩, ⟨10, ![1,2,2,1,0]⟩, ⟨-2, ![1,2,2,1,1]⟩, ⟨5, ![1,2,2,2,0]⟩, ⟨1, ![1,2,3,0,0]⟩, ⟨-1, ![1,2,3,0,1]⟩, ⟨2, ![1,2,3,1,0]⟩, ⟨-1, ![1,2,3,1,1]⟩, ⟨1, ![1,2,3,2,0]⟩, ⟨1, ![1,3,0,0,0]⟩, ⟨-1, ![1,3,0,0,1]⟩, ⟨2, ![1,3,0,1,0]⟩, ⟨-1, ![1,3,0,1,1]⟩, ⟨1, ![1,3,0,2,0]⟩, ⟨2, ![1,3,1,0,0]⟩, ⟨-2, ![1,3,1,0,1]⟩, ⟨4, ![1,3,1,1,0]⟩, ⟨-2, ![1,3,1,1,1]⟩, ⟨2, ![1,3,1,2,0]⟩, ⟨1, ![1,3,2,0,0]⟩, ⟨-1, ![1,3,2,0,1]⟩, ⟨2, ![1,3,2,1,0]⟩, ⟨-1, ![1,3,2,1,1]⟩, ⟨1, ![1,3,2,2,0]⟩, ⟨1, ![2,0,0,0,1]⟩, ⟨1, ![2,0,0,0,2]⟩, ⟨1, ![2,0,0,1,1]⟩, ⟨1, ![2,0,0,1,2]⟩, ⟨2, ![2,0,1,0,1]⟩, ⟨1, ![2,0,1,0,2]⟩, ⟨2, ![2,0,1,1,1]⟩, ⟨1, ![2,0,1,1,2]⟩, ⟨1, ![2,0,2,0,1]⟩, ⟨1, ![2,0,2,1,1]⟩, ⟨2, ![2,1,0,0,1]⟩, ⟨1, ![2,1,0,0,2]⟩, ⟨2, ![2,1,0,1,1]⟩, ⟨1, ![2,1,0,1,2]⟩, ⟨4, ![2,1,1,0,1]⟩, ⟨4, ![2,1,1,1,1]⟩, ⟨1, ![2,1,1,1,2]⟩, ⟨2, ![2,1,2,0,1]⟩, ⟨-1, ![2,1,2,0,2]⟩, ⟨2, ![2,1,2,1,1]⟩, ⟨1, ![2,2,0,0,1]⟩, ⟨1, ![2,2,0,1,1]⟩, ⟨2, ![2,2,1,0,1]⟩, ⟨-1, ![2,2,1,0,2]⟩, ⟨2, ![2,2,1,1,1]⟩, ⟨1, ![2,2,2,0,1]⟩, ⟨-1, ![2,2,2,0,2]⟩, ⟨1, ![2,2,2,1,1]⟩]
private def projection30_9 : Fin 3 ↪ Fin 5 := ⟨![4,1,2], by decide +kernel⟩
private def projection30_10 : Fin 4 ↪ Fin 5 := ⟨![0,1,2,4], by decide +kernel⟩
private def projection30_11 : Fin 4 ↪ Fin 5 := ⟨![0,1,2,4], by decide +kernel⟩
private def projection30_12 : Fin 4 ↪ Fin 5 := ⟨![0,1,2,4], by decide +kernel⟩

private def generators : Fin 13 → Expr 5 := ![differenceSquare 0 1 1 1,differenceSquare 0 2 1 1,differenceSquare 0 3 1 1,differenceSquare 0 4 1 1,differenceSquare 1 2 1 1,differenceSquare 1 3 1 1,differenceSquare 1 4 1 1,differenceSquare 2 3 1 1,differenceSquare 2 4 1 1,crossed projection30_9,SixChamberMergedCosts.merged projection30_10,SixChamberMergedCosts.shifted false projection30_11,SixChamberMergedCosts.shifted true projection30_12]
private def strict : Fin 13 → Bool := ![false,false,false,false,false,false,false,false,false,true,false,false,false]
private def certificate : Certificate 5 13 :=
  ⟨factor, [⟨13200, ![0,0,0,0,0]⟩, ⟨564, ![0,0,1,0,0]⟩, ⟨1608, ![0,0,1,0,1]⟩, ⟨564, ![0,1,0,0,0]⟩, ⟨1608, ![0,1,0,0,1]⟩, ⟨348, ![1,0,0,0,1]⟩],
   ![[⟨717, ![1,0,3,0,3]⟩, ⟨717, ![1,1,2,0,3]⟩],
    [⟨798, ![0,0,1,1,2]⟩, ⟨192, ![0,1,2,1,1]⟩, ⟨717, ![1,2,1,0,3]⟩, ⟨717, ![1,3,0,0,3]⟩],
    [⟨864, ![0,0,3,0,1]⟩, ⟨174, ![0,1,3,0,3]⟩, ⟨864, ![0,3,0,0,1]⟩, ⟨174, ![0,3,1,0,3]⟩],
    [⟨798, ![0,2,0,1,1]⟩],
    [⟨2904, ![0,2,2,1,2]⟩, ⟨576, ![1,0,2,1,1]⟩, ⟨1848, ![1,2,0,1,1]⟩],
    [⟨174, ![1,0,3,0,3]⟩],
    [⟨536, ![0,2,1,1,1]⟩, ⟨792, ![0,2,2,1,1]⟩, ⟨564, ![1,0,3,0,0]⟩, ⟨1044, ![1,0,3,1,0]⟩, ⟨188, ![1,1,3,1,1]⟩, ⟨1044, ![1,2,2,1,1]⟩, ⟨327, ![2,0,2,0,1]⟩, ⟨1824, ![2,1,1,0,1]⟩],
    [⟨174, ![1,3,0,0,3]⟩],
    [⟨472, ![0,1,2,1,1]⟩, ⟨792, ![0,2,2,1,1]⟩, ⟨132, ![1,1,2,1,1]⟩, ⟨1044, ![1,2,2,1,1]⟩, ⟨564, ![1,3,0,0,0]⟩, ⟨124, ![1,3,1,1,1]⟩, ⟨1824, ![2,1,1,0,1]⟩, ⟨327, ![2,2,0,0,1]⟩],
    [⟨13200, ![0,0,0,0,0]⟩, ⟨13200, ![0,0,0,0,1]⟩, ⟨21936, ![0,0,1,0,0]⟩, ⟨5520, ![0,0,1,0,1]⟩, ⟨1956, ![0,0,2,0,0]⟩, ⟨1044, ![0,0,2,0,1]⟩, ⟨1608, ![0,0,3,1,1]⟩, ⟨22368, ![0,1,0,0,0]⟩, ⟨5952, ![0,1,0,0,1]⟩, ⟨1608, ![0,1,0,0,2]⟩, ⟨37854, ![0,1,1,0,0]⟩, ⟨19716, ![0,1,1,0,1]⟩, ⟨2508, ![0,1,1,1,1]⟩, ⟨756, ![0,1,1,1,2]⟩, ⟨5040, ![0,1,2,0,1]⟩, ⟨1608, ![0,1,2,0,2]⟩, ⟨1956, ![0,2,0,0,0]⟩, ⟨1044, ![0,2,0,0,1]⟩, ⟨5040, ![0,2,1,0,1]⟩, ⟨1260, ![0,2,1,0,2]⟩, ⟨1608, ![0,3,0,1,1]⟩, ⟨6504, ![1,1,1,0,0]⟩, ⟨4572, ![1,1,1,1,2]⟩, ⟨6468, ![1,1,2,0,0]⟩, ⟨7860, ![1,2,1,0,0]⟩, ⟨1128, ![1,2,2,0,0]⟩, ⟨1740, ![1,2,2,0,1]⟩, ⟨3564, ![1,2,2,1,1]⟩, ⟨5112, ![2,1,1,0,1]⟩, ⟨1260, ![2,1,2,0,2]⟩, ⟨1608, ![2,2,1,0,2]⟩],
    [⟨1608, ![0,0,3,1,1]⟩, ⟨692, ![0,1,3,1,1]⟩, ⟨1608, ![0,3,0,1,1]⟩, ⟨820, ![0,3,1,1,1]⟩, ⟨3879, ![1,1,1,0,1]⟩, ⟨1608, ![1,1,1,0,2]⟩, ⟨717, ![2,0,2,0,2]⟩, ⟨717, ![2,2,0,0,2]⟩],
    [⟨1608, ![0,0,1,0,2]⟩, ⟨472, ![0,0,1,1,2]⟩, ⟨4596, ![0,1,0,0,0]⟩, ⟨9420, ![0,1,0,0,1]⟩, ⟨8079, ![0,1,1,0,0]⟩, ⟨1824, ![0,1,1,0,2]⟩, ⟨516, ![0,1,1,1,1]⟩, ⟨1956, ![0,1,1,1,2]⟩, ⟨5904, ![0,1,2,0,0]⟩, ⟨3664, ![0,1,2,1,1]⟩, ⟨508, ![0,1,2,1,2]⟩, ⟨3596, ![0,1,3,1,1]⟩, ⟨12372, ![0,2,0,0,0]⟩, ⟨2736, ![0,2,0,0,1]⟩, ⟨1608, ![0,2,0,0,2]⟩, ⟨1608, ![0,2,0,1,2]⟩, ⟨174, ![0,2,0,2,2]⟩, ⟨21924, ![0,2,1,0,0]⟩, ⟨3564, ![0,2,1,0,1]⟩, ⟨1348, ![0,2,1,1,0]⟩, ⟨340, ![0,2,1,1,1]⟩, ⟨1036, ![0,2,1,1,2]⟩, ⟨7032, ![0,2,2,0,0]⟩, ⟨3912, ![0,2,2,0,1]⟩, ⟨248, ![0,2,2,1,1]⟩, ⟨564, ![0,3,0,0,0]⟩, ⟨1608, ![0,3,0,0,1]⟩, ⟨1128, ![0,3,1,0,0]⟩, ⟨3216, ![0,3,1,0,1]⟩, ⟨2396, ![0,3,1,1,1]⟩, ⟨564, ![0,3,2,0,0]⟩, ⟨1608, ![0,3,2,0,1]⟩, ⟨1608, ![0,3,2,1,1]⟩, ⟨432, ![1,0,1,0,2]⟩, ⟨132, ![1,1,0,0,2]⟩, ⟨4044, ![1,1,2,0,1]⟩, ⟨912, ![1,2,2,0,1]⟩, ⟨348, ![2,0,2,0,2]⟩, ⟨348, ![2,1,2,0,2]⟩],
    [⟨5028, ![0,0,1,0,0]⟩, ⟨9852, ![0,0,1,0,1]⟩, ⟨12372, ![0,0,2,0,0]⟩, ⟨2736, ![0,0,2,0,1]⟩, ⟨1608, ![0,0,2,0,2]⟩, ⟨1608, ![0,0,2,1,2]⟩, ⟨174, ![0,0,2,2,2]⟩, ⟨564, ![0,0,3,0,0]⟩, ⟨1608, ![0,0,3,0,1]⟩, ⟨536, ![0,1,0,1,2]⟩, ⟨9123, ![0,1,1,0,0]⟩, ⟨1044, ![0,1,1,0,1]⟩, ⟨1392, ![0,1,1,0,2]⟩, ⟨648, ![0,1,1,1,1]⟩, ⟨2088, ![0,1,1,1,2]⟩, ⟨23316, ![0,1,2,0,0]⟩, ⟨3564, ![0,1,2,0,1]⟩, ⟨1220, ![0,1,2,1,0]⟩, ⟨140, ![0,1,2,1,1]⟩, ⟨1100, ![0,1,2,1,2]⟩, ⟨1128, ![0,1,3,0,0]⟩, ⟨3216, ![0,1,3,0,1]⟩, ⟨2524, ![0,1,3,1,1]⟩, ⟨7296, ![0,2,1,0,0]⟩, ⟨348, ![0,2,1,0,2]⟩, ⟨3464, ![0,2,1,1,1]⟩, ⟨572, ![0,2,1,1,2]⟩, ⟨8424, ![0,2,2,0,0]⟩, ⟨2520, ![0,2,2,0,1]⟩, ⟨376, ![0,2,2,1,1]⟩, ⟨564, ![0,2,3,0,0]⟩, ⟨1608, ![0,2,3,0,1]⟩, ⟨1608, ![0,2,3,1,1]⟩, ⟨3724, ![0,3,1,1,1]⟩, ⟨132, ![1,0,1,0,2]⟩, ⟨2652, ![1,2,1,0,1]⟩, ⟨912, ![1,2,2,0,1]⟩, ⟨348, ![2,2,0,0,2]⟩]], [], 0, ![3,4,4,3,3], 28⟩

private theorem checked : check generators strict certificate = true := by decide +kernel

/-- The coefficient identity has 363 positive residual coefficients. -/
theorem factor_pos : PositiveOnBudget (FiveSectionData.axes 30) factor := by
  intro U x hx hc
  have h0 : 0 ≤ (generators 0).value x :=
    differenceSquare_nonneg x 0 1 1 1
  have h1 : 0 ≤ (generators 1).value x :=
    differenceSquare_nonneg x 0 2 1 1
  have h2 : 0 ≤ (generators 2).value x :=
    differenceSquare_nonneg x 0 3 1 1
  have h3 : 0 ≤ (generators 3).value x :=
    differenceSquare_nonneg x 0 4 1 1
  have h4 : 0 ≤ (generators 4).value x :=
    differenceSquare_nonneg x 1 2 1 1
  have h5 : 0 ≤ (generators 5).value x :=
    differenceSquare_nonneg x 1 3 1 1
  have h6 : 0 ≤ (generators 6).value x :=
    differenceSquare_nonneg x 1 4 1 1
  have h7 : 0 ≤ (generators 7).value x :=
    differenceSquare_nonneg x 2 3 1 1
  have h8 : 0 ≤ (generators 8).value x :=
    differenceSquare_nonneg x 2 4 1 1
  have h9 : 0 < (generators 9).value x :=
    ccf_pos U (FiveSectionData.axes 30) 0 projection30_9 (by decide +kernel) x hx hc
  have h10 : 0 ≤ (generators 10).value x :=
    SixChamberMergedCosts.merged_nonneg U (FiveSectionData.axes 30) 0 projection30_10 (by decide +kernel) x hx hc
  have h11 : 0 < (generators 11).value x :=
    SixChamberMergedCosts.shifted_pos U false (FiveSectionData.axes 30) 0 projection30_11 (by decide +kernel) x hx hc
  have h12 : 0 < (generators 12).value x :=
    SixChamberMergedCosts.shifted_pos U true (FiveSectionData.axes 30) 0 projection30_12 (by decide +kernel) x hx hc
  have hg (i : Fin 13) : 0 ≤ (generators i).value x := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9.le
    · exact h10
    · exact h11.le
    · exact h12.le
  have hs (i : Fin 13) (hi : strict i = true) : 0 < (generators i).value x := by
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
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · exact h9
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact section_pos _ _ _ checked x hx hg hs

end F6

namespace F7

def factor : List (Term 5) := [⟨1, ![0,0,0,0,0]⟩, ⟨1, ![0,0,0,0,1]⟩, ⟨1, ![0,0,0,1,0]⟩, ⟨1, ![0,0,1,0,0]⟩, ⟨1, ![0,0,1,0,1]⟩, ⟨1, ![0,0,1,1,0]⟩, ⟨1, ![0,1,0,0,0]⟩, ⟨1, ![0,1,0,0,1]⟩, ⟨1, ![0,1,0,1,0]⟩, ⟨1, ![0,1,1,0,0]⟩, ⟨1, ![0,1,1,0,1]⟩, ⟨1, ![0,1,1,1,0]⟩, ⟨1, ![1,0,0,0,0]⟩, ⟨1, ![1,0,0,1,0]⟩, ⟨-1, ![1,0,0,1,1]⟩, ⟨1, ![1,0,1,0,0]⟩, ⟨1, ![1,0,1,1,0]⟩, ⟨1, ![1,1,0,0,0]⟩, ⟨1, ![1,1,0,1,0]⟩, ⟨1, ![1,1,1,0,0]⟩]
private def projection63_0 : Fin 3 ↪ Fin 5 := ⟨![4,0,3], by decide +kernel⟩

private def generators : Fin 1 → Expr 5 := ![crossed projection63_0]
private def strict : Fin 1 → Bool := ![true]
private def certificate : Certificate 5 1 :=
  ⟨factor, [⟨1, ![0,0,0,0,0]⟩],
   ![[⟨1, ![0,0,0,0,0]⟩]], [], 0, ![1,1,1,1,1], 8⟩

private theorem checked : check generators strict certificate = true := by decide +kernel

/-- The coefficient identity has 14 positive residual coefficients. -/
theorem factor_pos : PositiveOnBudget (FiveSectionData.axes 63) factor := by
  intro U x hx hc
  have h0 : 0 < (generators 0).value x :=
    ccf_pos U (FiveSectionData.axes 63) 4 projection63_0 (by decide +kernel) x hx hc
  have hg (i : Fin 1) : 0 ≤ (generators i).value x := by
    fin_cases i
    exact h0.le
  have hs (i : Fin 1) (_ : strict i = true) : 0 < (generators i).value x := by
    fin_cases i
    exact h0
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact section_pos _ _ _ checked x hx hg hs

end F7

namespace F33

def factor : List (Term 4) := [⟨1, ![0,0,0,0]⟩, ⟨1, ![0,0,0,1]⟩, ⟨1, ![0,0,1,0]⟩, ⟨1, ![0,0,1,1]⟩, ⟨1, ![0,1,0,0]⟩, ⟨1, ![0,1,1,0]⟩, ⟨1, ![1,0,0,0]⟩, ⟨1, ![1,0,0,1]⟩, ⟨1, ![1,0,1,0]⟩, ⟨1, ![1,0,1,1]⟩, ⟨1, ![1,1,0,0]⟩, ⟨-1, ![1,1,0,1]⟩, ⟨1, ![1,1,1,0]⟩, ⟨1, ![2,0,0,1]⟩]
private def projection17_0 : Fin 3 ↪ Fin 4 := ⟨![0,1,3], by decide +kernel⟩

private def generators : Fin 1 → Expr 4 := ![dcf projection17_0]
private def strict : Fin 1 → Bool := ![false]
private def certificate : Certificate 4 1 :=
  ⟨factor, [⟨32, ![0,0,0,0]⟩],
   ![[⟨32, ![0,0,0,0]⟩]], [], 1, ![2,1,1,1], 13⟩

private theorem checked : check generators strict certificate = true := by decide +kernel

/-- The coefficient identity has 11 positive residual coefficients. -/
theorem factor_pos : PositiveOnBudget (FourSectionData.axes 17) factor := by
  intro U x hx hc
  have h0 : 0 ≤ (generators 0).value x :=
    dcf_nonneg U (FourSectionData.axes 17) 0 projection17_0 (by decide +kernel) x hx hc
  have hg (i : Fin 1) : 0 ≤ (generators i).value x := by
    fin_cases i
    exact h0
  have hs (i : Fin 1) (hi : strict i = true) : 0 < (generators i).value x := by
    fin_cases i
    change false = true at hi
    cases hi
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact section_pos _ _ _ checked x hx hg hs

end F33

end OMA.MDO4.OnePrincipalClosedLowerFactors
