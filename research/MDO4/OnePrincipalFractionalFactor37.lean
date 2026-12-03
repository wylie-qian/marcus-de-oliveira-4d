import MDO4.CompactChamberTable
import MDO4.SixChamberMergedCosts
import MDO4.SixTwoSingletonCosts
import MDO4.FiveSectionData

/-! A positive multiplier and projected unitary costs prove the common five-axis factor on sections 57 and 61. -/
namespace OMA.MDO4.OnePrincipalFractionalFactor37

open scoped Matrix
open SectionExpression (Expr)
open SectionPolynomial (Term)
open SectionFactorBudget (PositiveOnBudget)
open CompactChamberTable FiveChamberGenerators
open FiveChamberCertificate (coordinate constant sub scale)
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost expectation exceptional)

set_option Elab.async false
set_option maxRecDepth 140000
set_option maxHeartbeats 0

private def projected (spectral both : Bool) : Expr 5 :=
  let a := coordinate 0
  let d := coordinate 3
  let h := if both then .add (.add (coordinate 4) (coordinate 1)) (coordinate 2) else coordinate 4
  let one := constant 1
  let aa := .mul a a
  if spectral then
    .add (.add (.mul (.add (.add aa a) one) (.add d h)) (.add one a))
      (.mul (.mul (sub (.add one a) (scale 2 aa)) d) h)
  else
    .add (.mul (.add one d) (.add one h)) (.mul a (sub one (.mul d h)))

private theorem projected_pos (spectral both : Bool) (U : Unitary4) (x : Fin 5 → ℝ)
    (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (FiveSectionData.axes 37 i)) < -expectation (weight U) exceptional) :
    0 < (projected spectral both).value x := by
  have hc' : let m := ordinaryCost (weight U)
      x 0*m 0+x 1*m 3+x 2*m 4+x 3*m 9+x 4*m 10 < -expectation (weight U) exceptional := by
    rw [Fin.sum_univ_five] at hc
    exact hc
  have h := SixTwoSingletonCosts.shifted_dff_pos U both both (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) hc'
  cases spectral <;> cases both
  · simpa [projected, Expr.value, add_assoc] using h.1
  · simpa [projected, Expr.value, add_assoc] using h.1
  · simpa [projected, Expr.value, pow_two, add_assoc] using h.2
  · simpa [projected, Expr.value, pow_two, add_assoc] using h.2

def factor : List (Term 5) := [⟨1, ![0,0,0,0,0]⟩, ⟨1, ![0,0,0,0,1]⟩, ⟨2, ![0,0,0,1,0]⟩, ⟨2, ![0,0,0,1,1]⟩, ⟨1, ![0,0,0,2,0]⟩, ⟨1, ![0,0,0,2,1]⟩, ⟨2, ![0,0,1,0,0]⟩, ⟨2, ![0,0,1,0,1]⟩, ⟨2, ![0,0,1,1,0]⟩, ⟨2, ![0,0,1,1,1]⟩, ⟨1, ![0,0,2,0,0]⟩, ⟨1, ![0,0,2,0,1]⟩, ⟨2, ![0,1,0,0,0]⟩, ⟨2, ![0,1,0,0,1]⟩, ⟨2, ![0,1,0,1,0]⟩, ⟨2, ![0,1,0,1,1]⟩, ⟨4, ![0,1,1,0,0]⟩, ⟨4, ![0,1,1,0,1]⟩, ⟨1, ![0,1,1,1,0]⟩, ⟨1, ![0,1,1,1,1]⟩, ⟨-1, ![0,1,1,2,0]⟩, ⟨-1, ![0,1,1,2,1]⟩, ⟨2, ![0,1,2,0,0]⟩, ⟨2, ![0,1,2,0,1]⟩, ⟨-1, ![0,1,2,1,0]⟩, ⟨-1, ![0,1,2,1,1]⟩, ⟨1, ![0,2,0,0,0]⟩, ⟨1, ![0,2,0,0,1]⟩, ⟨2, ![0,2,1,0,0]⟩, ⟨2, ![0,2,1,0,1]⟩, ⟨-1, ![0,2,1,1,0]⟩, ⟨-1, ![0,2,1,1,1]⟩, ⟨1, ![0,2,2,0,0]⟩, ⟨1, ![0,2,2,0,1]⟩, ⟨-1, ![0,2,2,1,0]⟩, ⟨-1, ![0,2,2,1,1]⟩, ⟨1, ![1,0,0,0,0]⟩, ⟨1, ![1,0,0,0,1]⟩, ⟨2, ![1,0,0,1,0]⟩, ⟨2, ![1,0,0,1,1]⟩, ⟨1, ![1,0,0,2,0]⟩, ⟨1, ![1,0,0,2,1]⟩, ⟨2, ![1,0,1,0,0]⟩, ⟨2, ![1,0,1,0,1]⟩, ⟨1, ![1,0,1,1,0]⟩, ⟨1, ![1,0,1,1,1]⟩, ⟨-1, ![1,0,1,2,0]⟩, ⟨-1, ![1,0,1,2,1]⟩, ⟨1, ![1,0,2,0,0]⟩, ⟨1, ![1,0,2,0,1]⟩, ⟨-1, ![1,0,2,1,0]⟩, ⟨-1, ![1,0,2,1,1]⟩, ⟨2, ![1,1,0,0,0]⟩, ⟨2, ![1,1,0,0,1]⟩, ⟨1, ![1,1,0,1,0]⟩, ⟨1, ![1,1,0,1,1]⟩, ⟨-1, ![1,1,0,2,0]⟩, ⟨-1, ![1,1,0,2,1]⟩, ⟨3, ![1,1,1,0,0]⟩, ⟨3, ![1,1,1,0,1]⟩, ⟨1, ![1,1,1,2,0]⟩, ⟨1, ![1,1,1,2,1]⟩, ⟨1, ![1,1,2,0,0]⟩, ⟨1, ![1,1,2,0,1]⟩, ⟨-1, ![1,1,2,1,0]⟩, ⟨-1, ![1,1,2,1,1]⟩, ⟨1, ![1,2,0,0,0]⟩, ⟨1, ![1,2,0,0,1]⟩, ⟨-1, ![1,2,0,1,0]⟩, ⟨-1, ![1,2,0,1,1]⟩, ⟨1, ![1,2,1,0,0]⟩, ⟨1, ![1,2,1,0,1]⟩, ⟨-1, ![1,2,1,1,0]⟩, ⟨-1, ![1,2,1,1,1]⟩, ⟨1, ![2,0,0,0,1]⟩, ⟨1, ![2,0,0,1,0]⟩, ⟨-1, ![2,0,0,1,1]⟩, ⟨1, ![2,0,0,2,0]⟩, ⟨-2, ![2,0,0,2,1]⟩, ⟨1, ![2,0,1,0,1]⟩, ⟨1, ![2,0,1,1,0]⟩, ⟨-1, ![2,0,1,1,1]⟩, ⟨1, ![2,0,1,2,1]⟩, ⟨1, ![2,1,0,0,1]⟩, ⟨1, ![2,1,0,1,0]⟩, ⟨-1, ![2,1,0,1,1]⟩, ⟨1, ![2,1,0,2,1]⟩, ⟨1, ![2,1,1,0,1]⟩, ⟨1, ![2,1,1,1,0]⟩, ⟨-1, ![2,1,1,1,1]⟩, ⟨-1, ![2,1,1,2,0]⟩]

private def atom0 : Expr 5 := differenceSquare 1 2 1 1
private def atom1 : Expr 5 := differenceSquare 1 4 1 1
private def atom2 : Expr 5 := differenceSquare 2 4 1 1
private def atom3 : Expr 5 := differenceSquare 3 4 1 1
private def projection37_4 : Fin 3 ↪ Fin 5 := ⟨![0,1,3], by decide +kernel⟩
private def atom4 : Expr 5 := dcf projection37_4
private def projection37_5 : Fin 3 ↪ Fin 5 := ⟨![0,2,3], by decide +kernel⟩
private def atom5 : Expr 5 := dcf projection37_5
private def projection37_6 : Fin 3 ↪ Fin 5 := ⟨![0,3,4], by decide +kernel⟩
private def atom6 : Expr 5 := crossed projection37_6
private def projection37_7 : Fin 3 ↪ Fin 5 := ⟨![3,1,2], by decide +kernel⟩
private def atom7 : Expr 5 := crossed projection37_7
private def projection37_8 : Fin 4 ↪ Fin 5 := ⟨![0,1,2,3], by decide +kernel⟩
private def atom8 : Expr 5 := SixChamberMergedCosts.merged projection37_8
private def projection37_9 : Fin 4 ↪ Fin 5 := ⟨![0,1,2,3], by decide +kernel⟩
private def atom9 : Expr 5 := SixChamberMergedCosts.shifted false projection37_9
private def projection37_10 : Fin 4 ↪ Fin 5 := ⟨![0,1,2,3], by decide +kernel⟩
private def atom10 : Expr 5 := SixChamberMergedCosts.shifted true projection37_10
private def atom11 : Expr 5 := projected true false
private def atom12 : Expr 5 := projected true true
private def atom13 : Expr 5 := projected false true

private def generators : Fin 22 → Expr 5 := ![atom0,atom1,atom2,atom3,atom4,atom5,atom6,atom7,atom8,atom9,atom10,atom11,atom12,.mul atom4 atom6,.mul atom5 atom6,.mul atom6 atom8,.mul atom6 atom9,.mul atom6 atom10,.mul atom7 atom13,.mul atom8 atom13,.mul atom9 atom11,.mul atom10 atom11]
private def strict : Fin 22 → Bool := ![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false]
private def certificate : Certificate 5 22 :=
  ⟨factor, [⟨120, ![0,0,0,0,0]⟩, ⟨40, ![0,0,0,0,1]⟩, ⟨60, ![0,0,1,0,0]⟩, ⟨20, ![0,0,1,0,1]⟩, ⟨60, ![0,1,0,0,0]⟩, ⟨20, ![0,1,0,0,1]⟩, ⟨120, ![1,0,0,0,0]⟩, ⟨52, ![1,0,0,0,1]⟩, ⟨32, ![1,0,1,0,0]⟩, ⟨32, ![1,1,0,0,0]⟩],
   ![[⟨16, ![3,0,0,2,0]⟩],
    [⟨32, ![3,0,1,1,0]⟩],
    [⟨7, ![3,1,0,1,0]⟩],
    [⟨14, ![1,1,2,0,0]⟩, ⟨14, ![1,2,1,0,0]⟩, ⟨12, ![2,0,0,0,0]⟩, ⟨12, ![3,0,0,0,0]⟩],
    [⟨6, ![1,1,0,1,0]⟩],
    [⟨6, ![1,0,1,1,0]⟩],
    [⟨20, ![1,0,1,1,1]⟩, ⟨20, ![1,1,0,1,1]⟩, ⟨48, ![2,0,0,1,1]⟩],
    [⟨60, ![0,0,1,0,0]⟩, ⟨112, ![0,0,1,0,1]⟩, ⟨40, ![0,0,1,0,2]⟩, ⟨60, ![0,1,0,0,0]⟩, ⟨112, ![0,1,0,0,1]⟩, ⟨40, ![0,1,0,0,2]⟩, ⟨126, ![1,0,1,0,0]⟩, ⟨12, ![1,0,1,0,1]⟩, ⟨114, ![1,1,0,0,0]⟩, ⟨196, ![1,1,0,0,1]⟩, ⟨4, ![2,0,1,0,2]⟩, ⟨4, ![2,1,0,0,2]⟩, ⟨64, ![2,1,1,0,0]⟩],
    [⟨34, ![1,1,1,0,1]⟩, ⟨6, ![1,1,1,0,2]⟩, ⟨16, ![2,0,1,1,0]⟩, ⟨16, ![2,1,0,1,0]⟩, ⟨32, ![2,1,1,1,0]⟩],
    [⟨60, ![0,1,0,0,0]⟩, ⟨48, ![0,1,0,0,1]⟩, ⟨126, ![0,1,1,0,0]⟩, ⟨68, ![0,1,1,0,1]⟩, ⟨40, ![0,1,1,0,2]⟩, ⟨60, ![0,2,0,0,0]⟩, ⟨80, ![0,2,0,0,1]⟩, ⟨20, ![0,2,0,0,2]⟩, ⟨60, ![0,2,1,0,0]⟩, ⟨80, ![0,2,1,0,1]⟩, ⟨20, ![0,2,1,0,2]⟩, ⟨40, ![1,1,0,0,1]⟩, ⟨52, ![1,1,0,0,2]⟩, ⟨152, ![1,1,1,0,0]⟩, ⟨198, ![1,1,1,0,1]⟩, ⟨46, ![1,1,1,0,2]⟩, ⟨32, ![1,2,0,0,0]⟩, ⟨32, ![1,2,0,0,1]⟩, ⟨32, ![1,2,1,0,0]⟩, ⟨32, ![1,2,1,0,1]⟩, ⟨16, ![2,0,1,0,2]⟩, ⟨28, ![2,0,1,1,0]⟩, ⟨32, ![2,1,1,0,1]⟩],
    [⟨60, ![0,0,1,0,0]⟩, ⟨48, ![0,0,1,0,1]⟩, ⟨60, ![0,0,2,0,0]⟩, ⟨80, ![0,0,2,0,1]⟩, ⟨20, ![0,0,2,0,2]⟩, ⟨114, ![0,1,1,0,0]⟩, ⟨252, ![0,1,1,0,1]⟩, ⟨40, ![0,1,1,0,2]⟩, ⟨60, ![0,1,2,0,0]⟩, ⟨80, ![0,1,2,0,1]⟩, ⟨20, ![0,1,2,0,2]⟩, ⟨40, ![1,0,1,0,1]⟩, ⟨52, ![1,0,1,0,2]⟩, ⟨32, ![1,0,2,0,0]⟩, ⟨32, ![1,0,2,0,1]⟩, ⟨152, ![1,1,1,0,0]⟩, ⟨198, ![1,1,1,0,1]⟩, ⟨46, ![1,1,1,0,2]⟩, ⟨32, ![1,1,2,0,0]⟩, ⟨32, ![1,1,2,0,1]⟩, ⟨16, ![2,1,0,0,2]⟩, ⟨28, ![2,1,0,1,0]⟩, ⟨32, ![2,1,1,0,1]⟩],
    [⟨108, ![1,0,0,1,0]⟩, ⟨10, ![1,1,1,0,1]⟩],
    [⟨28, ![1,0,0,1,1]⟩, ⟨16, ![1,0,1,0,1]⟩, ⟨16, ![1,1,0,0,1]⟩],
    [⟨26, ![1,1,0,0,0]⟩],
    [⟨26, ![1,0,1,0,0]⟩],
    [⟨12, ![1,0,0,0,0]⟩, ⟨6, ![1,0,0,0,1]⟩],
    [⟨60, ![0,1,0,0,0]⟩, ⟨20, ![0,1,0,0,1]⟩],
    [⟨60, ![0,0,1,0,0]⟩, ⟨20, ![0,0,1,0,1]⟩],
    [⟨12, ![1,0,0,0,1]⟩],
    [⟨6, ![1,0,0,0,1]⟩],
    [⟨60, ![0,0,0,0,0]⟩, ⟨20, ![0,0,0,0,1]⟩],
    [⟨60, ![0,0,0,0,0]⟩, ⟨20, ![0,0,0,0,1]⟩]], [], 0, ![3,3,3,3,2], 28⟩

private theorem checked : check generators strict certificate = true := by decide +kernel

/-- The degree-two factor is strictly positive under the actual five-coordinate unitary budget. -/
theorem factor_pos : PositiveOnBudget (FiveSectionData.axes 37) factor := by
  intro U x hx hc
  have h0 : 0 ≤ atom0.value x :=
    differenceSquare_nonneg x 1 2 1 1
  have h1 : 0 ≤ atom1.value x :=
    differenceSquare_nonneg x 1 4 1 1
  have h2 : 0 ≤ atom2.value x :=
    differenceSquare_nonneg x 2 4 1 1
  have h3 : 0 ≤ atom3.value x :=
    differenceSquare_nonneg x 3 4 1 1
  have h4 : 0 ≤ atom4.value x :=
    dcf_nonneg U (FiveSectionData.axes 37) 0 projection37_4 (by decide +kernel) x hx hc
  have h5 : 0 ≤ atom5.value x :=
    dcf_nonneg U (FiveSectionData.axes 37) 6 projection37_5 (by decide +kernel) x hx hc
  have h6 : 0 < atom6.value x :=
    dff_pos U (FiveSectionData.axes 37) 0 projection37_6 (by decide +kernel) x hx hc
  have h7 : 0 < atom7.value x :=
    ccf_pos U (FiveSectionData.axes 37) 0 projection37_7 (by decide +kernel) x hx hc
  have h8 : 0 ≤ atom8.value x :=
    SixChamberMergedCosts.merged_nonneg U (FiveSectionData.axes 37) 0 projection37_8 (by decide +kernel) x hx hc
  have h9 : 0 < atom9.value x :=
    SixChamberMergedCosts.shifted_pos U false (FiveSectionData.axes 37) 0 projection37_9 (by decide +kernel) x hx hc
  have h10 : 0 < atom10.value x :=
    SixChamberMergedCosts.shifted_pos U true (FiveSectionData.axes 37) 0 projection37_10 (by decide +kernel) x hx hc
  have h11 : 0 < atom11.value x :=
    projected_pos true false U x hx hc
  have h12 : 0 < atom12.value x :=
    projected_pos true true U x hx hc
  have h13 : 0 < atom13.value x :=
    projected_pos false true U x hx hc
  have hg (i : Fin 22) : 0 ≤ (generators i).value x := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6.le
    · exact h7.le
    · exact h8
    · exact h9.le
    · exact h10.le
    · exact h11.le
    · exact h12.le
    · exact mul_nonneg h4 h6.le
    · exact mul_nonneg h5 h6.le
    · exact mul_nonneg h6.le h8
    · exact mul_nonneg h6.le h9.le
    · exact mul_nonneg h6.le h10.le
    · exact mul_nonneg h7.le h13.le
    · exact mul_nonneg h8 h13.le
    · exact mul_nonneg h9.le h11.le
    · exact mul_nonneg h10.le h11.le
  have hs (i : Fin 22) (hi : strict i = true) : 0 < (generators i).value x := by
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
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · exact mul_pos h9 h11
    · change false = true at hi
      cases hi
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact section_pos _ _ _ checked x hx hg hs

end OMA.MDO4.OnePrincipalFractionalFactor37
