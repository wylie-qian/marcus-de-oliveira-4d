import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
import MDO4.ThreePrincipalOneCrossed
import MDO4.GaleSixBudget
import MDO4.SixHarmonicRow1
import MDO4.Row2Verified
import MDO4.PrincipalFiberRows
import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
import MDO4.ThreePrincipalOrbit
import MDO4.ThreePrincipalRow8Compact
import MDO4.ThreePrincipalRow9
import MDO4.ThreePrincipalRow10
import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
import MDO4.ThreePrincipalPairRow5
import MDO4.ThreePrincipalPairRow6
import MDO4.ThreePrincipalTwoCrossed
import MDO4.PrincipalThreeNoCrossed
import MDO4.SixPrincipalDFFCap

/-! Compose the full three-principal budget at the original principal-count target. -/

/- Check the original parent type using the three already proved analytic section signs. -/
namespace OMA.MDO4.ThreePrincipalOneCrossedTyped

open scoped BigOperators Matrix
open SixSectionData (axes)
open SpectralOrbit (Unitary4)
open BlockGapRelabel (Mat)
open BlockGapCoordinates (ordinaryCost)
open BudgetSymmetry (BudgetOn)
open PrincipalPairClosed (Bad RawGap RawClosed rawClosed_of_budget rawGap_iff)
open CanonicalContactNormalization (ray mean_ray)
open SevenContactTarget (positiveSupport)

private theorem rawFull_of_budget {S : Finset (Fin 13)} (h : BudgetOn S)
    (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i) (hg : RawGap A M μ x)
    (hn : (∑ s, ray s * weight V s) < 0) (hS : positiveSupport x = S) :
    -(∑ s, ray s * weight V s) ≤ ∑ i, x i * ordinaryCost (weight V) i := by
  rw [← mean_ray]
  exact h V A M μ x hA hμ hx ((rawGap_iff ..).mp hg) hS (mean_ray V ▸ hn)

/-- The full support of section 1. -/
theorem row1 : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  apply rawFull_of_budget
  have h : Finset.univ.map (axes 1) = ({0,1,2,3,4,7} : Finset (Fin 13)) := by decide +kernel
  exact h ▸ GaleSixBudget.budgetOn_interior 1 SixHarmonicRow1.evaluate_pos

/-- The full support of section 2. -/
theorem row2 : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
  apply rawFull_of_budget
  have h : Finset.univ.map (axes 2) = ({0,1,2,3,4,9} : Finset (Fin 13)) := by decide +kernel
  exact h ▸ GaleSixBudget.budgetOn_interior 2 Row2Verified.evaluate_pos

/-- The closed support of section 3. -/
theorem row3 : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H4 := by
  apply rawClosed_of_budget
  intro S hS
  have h : Finset.univ.map (axes 3) = ({0,1,2,3,4,10} : Finset (Fin 13)) := by decide +kernel
  exact GaleSixBudget.budgetOn_closed 3 (h.symm ▸ hS) PrincipalFiberRows.row3_pos

/-- The proved leaves give the exact three-principal one-crossed parent statement. -/
theorem parent : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 :=
  OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.main
    ThreePrincipalOneCrossed.normalize row1 row2 row3



end OMA.MDO4.ThreePrincipalOneCrossedTyped

/- The complete three-principal, three-crossed section budget. -/
namespace OMA.MDO4.SaturatedPrincipal

private theorem row8 : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro V A M μ x hA hμ hx hg hn hS
  exact ThreePrincipalRow8Compact.closed V A M μ x hA hμ hx hg hn hS.le

private theorem row9 : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro V A M μ x hA hμ hx hg hn hS
  exact ThreePrincipalRow9.closed V A M μ x hA hμ hx hg hn hS.le

private theorem row10 : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H4 := by
  intro V A M μ x hA hμ hx hg hn hS
  exact ThreePrincipalRow10.closed V A M μ x hA hμ hx hg hn hS.le

theorem certified : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.main ThreePrincipalOrbit.normalize row8 row9 row10

end OMA.MDO4.SaturatedPrincipal

namespace OMA.MDO4.ThreePrincipalComposition

open SixSectionData (axes)

private theorem row4 : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  apply PrincipalPairClosed.rawClosed_of_budget
  intro S hs
  have e : Finset.univ.map (axes 4) = ({0,1,2,3,7,8} : Finset (Fin 13)) := by decide +kernel
  exact GaleSixBudget.budgetOn_closed 4 (e.symm ▸ hs) SixPrincipalDFFCap.evaluate_pos

private theorem row7 : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  apply PrincipalPairClosed.rawClosed_of_budget
  intro S hs
  have e : Finset.univ.map (axes 7) = ({0,1,2,3,8,10} : Finset (Fin 13)) := by decide +kernel
  exact GaleSixBudget.budgetOn_closed 7 (e.symm ▸ hs) PrincipalFiberRows.row7_pos

theorem two_crossed : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.main ThreePrincipalTwoCrossed.normalize
    (_root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.main row4 row7) ThreePrincipalPairRow5.certified ThreePrincipalPairRow6.certified

theorem positive_crossed : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.main ThreePrincipalOneCrossedTyped.parent two_crossed SaturatedPrincipal.certified

theorem certified : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.main PrincipalThreeNoCrossed.certified positive_crossed

end OMA.MDO4.ThreePrincipalComposition

theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := OMA.MDO4.ThreePrincipalComposition.certified

#check OMA.solution
#print axioms OMA.solution
