import MDO4.CompactFiveFractional
import MDO4.SixTwoSingletonCosts
import MDO4.SixTwoSingletonData
import MDO4.SixChamberMergedCosts
import MDO4.FivePrincipalBernstein
import MDO4.FiveCompleteSigns
import MDO4.NineMaximizers

/-! Positivity of the generators for the two-singleton Bernstein rows. -/

namespace OMA.MDO4.SparseSpecialSingletonGenerators

open scoped BigOperators
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open SectionPolynomial (Term value)
open SectionExpression (Expr)
open SectionFactorBudget (PositiveOnBudget positive_factor)
open SectionEmbedding (liftTable restrict_budget value_lift)
open FiveChamberCertificate (constant coordinate sub scale)
open FiveChamberCoordinates (power)
open FiveChamberGenerators (differenceSquare differenceSquare_nonneg lift_pos)
open BudgetSymmetry (stabilizerUnitary)
open SixTwoSingletonCosts (shifted_dff_pos)
open SixTwoSingletonData

/-- The five axes that survive the principal compression, in coefficient order. -/
abbrev normalizedAxes : Fin 5 ↪ Fin 13 := FiveSectionData.axes 37

theorem normalized_axes : ∀ i, normalizedAxes i = (![0,3,4,9,10] : Fin 5 → Fin 13) i := by
  decide +kernel

private def mergedMap : Fin 4 ↪ Fin 5 := ⟨![0,1,2,3], by decide +kernel⟩
private def tripleMap : Fin 3 ↪ Fin 5 := ⟨![0,1,3], by decide +kernel⟩
private def lowerMap : Fin 4 ↪ Fin 5 := ⟨![0,1,3,4], by decide +kernel⟩
private def otherMap : Fin 4 ↪ Fin 5 := ⟨![0,2,3,4], by decide +kernel⟩

private def shifted (first second : Bool) : Expr 5 :=
  .add (.add (coordinate 4) (if first then coordinate 1 else constant 0))
    (if second then coordinate 2 else constant 0)

private def delta (first second : Bool) : Expr 5 :=
  let H := shifted first second
  let a := coordinate 0
  let f := coordinate 3
  let one := constant 1
  .add (.mul (.add one f) (.add one H)) (.mul a (sub one (.mul f H)))

private def psi (first second : Bool) : Expr 5 :=
  let H := shifted first second
  let a := coordinate 0
  let f := coordinate 3
  let one := constant 1
  let a2 := power a 2
  .add (.add (.mul (.add (.add a2 a) one) (.add f H)) (.add one a))
    (.mul (.mul (sub (.add one a) (scale 2 a2)) f) H)

private theorem shifted_pos (U : Unitary4) (first second : Bool) (x : Fin 5 → ℝ)
    (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (normalizedAxes i)) <
      -expectation (weight U) exceptional) :
    0 < (delta first second).value x ∧ 0 < (psi first second).value x := by
  have hcost : let m := ordinaryCost (weight U)
      x 0*m 0+x 1*m 3+x 2*m 4+x 3*m 9+x 4*m 10 < -expectation (weight U) exceptional := by
    rw [Fin.sum_univ_five] at hc
    exact hc
  have h := shifted_dff_pos U first second (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) hcost
  cases first <;> cases second <;> simpa [delta, psi, shifted, Expr.value, add_assoc] using h

private theorem face13 : PositiveOnBudget (TripleSectionData.axes 8) divisor13 :=
  positive_factor _ (TripleSectionData.terms 8) _ cofactor13
    (fun U x hx hc => ThreeAxisBudget.evaluate_pos U 8 x hx hc) (by decide +kernel) (by decide +kernel)

private theorem face14 : PositiveOnBudget (FourSectionData.axes 28) divisor14 :=
  positive_factor _ (FourSectionData.terms 28) _ cofactor14
    (fun U x hx hc => NineMaximizers.evaluate_pos_table U 28 x hx hc) (by decide +kernel) (by decide +kernel)

private theorem face16 : PositiveOnBudget (FourSectionData.axes 14) divisor16 :=
  positive_factor _ (FourSectionData.terms 14) _ cofactor16
    (fun U x hx hc => NineMaximizers.evaluate_pos_table U 14 x hx hc) (by decide +kernel) (by decide +kernel)

theorem face17 : PositiveOnBudget normalizedAxes divisor17 :=
  positive_factor _ (FiveSectionData.terms 37) _ cofactor17 CompactFiveFractional.evaluate_pos
    (by decide +kernel) (by decide +kernel)

private def donors : Fin 3 → List (Term 4) := ![donor2,donor3,donor4]

private theorem donor_identity (j : Fin 3) (v : Fin 4 → ℝ) :
    (FivePrincipalBernstein.bernsteinDonor j).value v = 12*value v (donors j) := by
  have h : ∀ i : Fin 3, SectionExpression.check 3 (FivePrincipalBernstein.bernsteinDonor i)
      (scale 12 (.table (donors i))) = true := by decide +kernel
  simpa [Expr.value] using SectionExpression.value_eq_of_check 3 _ _ (h j) v

private theorem donor_nonneg (U : Unitary4) (r : Fin 24) (f : Fin 4 ↪ Fin 5)
    (haxes : ∀ i, ContactOrbitData.axis r (FourSectionData.axes 28 i) = normalizedAxes (f i))
    (j : Fin 3) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (normalizedAxes i)) <
      -expectation (weight U) exceptional) :
    0 ≤ (Expr.table (liftTable f (donors j))).value x := by
  let V := stabilizerUnitary r U
  let v : Fin 4 → ℝ := x ∘ f
  have hpart := restrict_budget U r (FourSectionData.axes 28) normalizedAxes f haxes x hx hc
  rw [Fin.sum_univ_four] at hpart
  have hp := FivePrincipalBernstein.bernsteinRow_nonneg V ⟨j.val+2, by omega⟩
    (hx (f 0)) (hx (f 1)) (hx (f 2)) (hx (f 3)) hpart
  have hv : (![v 0,v 1,v 2,v 3] : Fin 4 → ℝ) = v := by
    funext i
    fin_cases i <;> rfl
  have hid := FivePrincipalBernstein.bernsteinDonor_value j (v 0) (v 1) (v 2) (v 3)
  rw [hv, donor_identity] at hid
  change 0 ≤ FivePrincipalBernstein.bernsteinRow ⟨j.val+2, by omega⟩ (v 0) (v 1) (v 2) (v 3) at hp
  rw [← hid] at hp
  simp only [Expr.value, value_lift f f.injective]
  linarith only [hp]

/-- The indexed generators of the six middle Bernstein coefficient certificates. -/
def generator (j : Fin 24) : Expr 5 := .table (generatorTerms j)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem generator_nonneg (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (normalizedAxes i)) <
      -expectation (weight U) exceptional) (j : Fin 24) : 0 ≤ (generator j).value x := by
  have hgen (i : Fin 24) (e : Expr 5) (he : SectionExpression.check 3 (generator i) e = true)
      (h : 0 ≤ e.value x) : 0 ≤ (generator i).value x :=
    (SectionExpression.value_eq_of_check 3 _ _ he x).symm ▸ h
  have hlabels : ∀ i, ContactOrbitData.axis 0 (SixChamberMergedCosts.labels i) =
      normalizedAxes (mergedMap i) := by decide +kernel
  have hface14 (r : Fin 24) (f : Fin 4 ↪ Fin 5)
      (haxes : ∀ i, ContactOrbitData.axis r (FourSectionData.axes 28 i) = normalizedAxes (f i)) :=
    (lift_pos U r (FourSectionData.axes 28) normalizedAxes f f.injective haxes _ face14 x hx hc).le
  have hdonor (r : Fin 24) (f : Fin 4 ↪ Fin 5)
      (haxes : ∀ i, ContactOrbitData.axis r (FourSectionData.axes 28 i) = normalizedAxes (f i))
      (i : Fin 3) := donor_nonneg U r f haxes i x hx hc
  have hmap : ∀ i, ContactOrbitData.axis 0 (FourSectionData.axes 28 i) = normalizedAxes (lowerMap i) :=
    by decide +kernel
  have hother : ∀ i, ContactOrbitData.axis 7 (FourSectionData.axes 28 i) = normalizedAxes (otherMap i) :=
    by decide +kernel
  fin_cases j
  · exact hgen 0 _ (by decide +kernel)
      (SixChamberMergedCosts.merged_nonneg U normalizedAxes 0 mergedMap hlabels x hx hc)
  · exact hgen 1 _ (by decide +kernel)
      (SixChamberMergedCosts.shifted_pos U true normalizedAxes 0 mergedMap hlabels x hx hc).le
  · exact hgen 2 _ (by decide +kernel)
      (SixChamberMergedCosts.shifted_pos U false normalizedAxes 0 mergedMap hlabels x hx hc).le
  · refine hgen 3 (power (sub (constant 1) (coordinate 0)) 2) (by decide +kernel) ?_
    simp only [FiveChamberCoordinates.power_value, FiveChamberCertificate.sub_value,
      FiveChamberCertificate.constant_value, FiveChamberCertificate.coordinate_value, Int.cast_one]
    exact sq_nonneg _
  · exact hgen 4 _ (by decide +kernel) (differenceSquare_nonneg x 0 2 1 1)
  · exact hgen 5 _ (by decide +kernel) (differenceSquare_nonneg x 1 2 1 1)
  · exact hgen 6 _ (by decide +kernel) (shifted_pos U false false x hx hc).1.le
  · exact hgen 7 _ (by decide +kernel) (shifted_pos U true false x hx hc).1.le
  · exact hgen 8 _ (by decide +kernel) (shifted_pos U false true x hx hc).1.le
  · exact hgen 9 _ (by decide +kernel) (shifted_pos U true true x hx hc).1.le
  · exact hgen 10 _ (by decide +kernel) (shifted_pos U false false x hx hc).2.le
  · exact hgen 11 _ (by decide +kernel) (shifted_pos U false true x hx hc).2.le
  · exact hgen 12 _ (by decide +kernel) (shifted_pos U true true x hx hc).2.le
  · exact hgen 13 _ (by decide +kernel)
      (lift_pos U 0 (TripleSectionData.axes 8) normalizedAxes tripleMap tripleMap.injective
        (by decide +kernel) _ face13 x hx hc).le
  · exact hgen 14 _ (by decide +kernel) (hface14 0 lowerMap hmap)
  · exact hgen 15 _ (by decide +kernel) (hface14 7 otherMap hother)
  · exact hgen 16 _ (by decide +kernel)
      (lift_pos U 0 (FourSectionData.axes 14) normalizedAxes mergedMap mergedMap.injective
        (by decide +kernel) _ face16 x hx hc).le
  · exact hgen 17 (.table divisor17) (by decide +kernel)
      (by simpa only [Expr.value, SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
        using (face17 U x hx hc).le)
  · exact hgen 18 _ (by decide +kernel) (hdonor 0 lowerMap hmap 0)
  · exact hgen 19 _ (by decide +kernel) (hdonor 0 lowerMap hmap 1)
  · exact hgen 20 _ (by decide +kernel) (hdonor 0 lowerMap hmap 2)
  · exact hgen 21 _ (by decide +kernel) (hdonor 7 otherMap hother 0)
  · exact hgen 22 _ (by decide +kernel) (hdonor 7 otherMap hother 1)
  · exact hgen 23 _ (by decide +kernel) (hdonor 7 otherMap hother 2)

end OMA.MDO4.SparseSpecialSingletonGenerators
