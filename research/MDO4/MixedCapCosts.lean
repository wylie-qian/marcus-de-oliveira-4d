import MDO4.SixChamberMergedCosts
import MDO4.SixCrossedCosts
import MDO4.FiveCompleteSigns

/-! The two physically projected budgets for six-axis matching section 22. -/
namespace OMA.MDO4.MixedCapCosts

open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open SectionPolynomial (Term value)
open SectionEmbedding (liftTable)
open FiveChamberCosts (crossed joint)
open FiveFractionalBudget (spectralDff)

def first : Fin 5 ↪ Fin 13 := ⟨![0,3,4,9,11],by decide +kernel⟩
def second : Fin 5 ↪ Fin 13 := ⟨![1,3,4,9,11],by decide +kernel⟩

abbrev Budget {n : ℕ} (U : Unitary4) (axes : Fin n ↪ Fin 13) (x : Fin n → ℝ) : Prop :=
  (∑ i, x i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional

private def ace : Fin 3 ↪ Fin 5 := ⟨![0,1,3],by decide +kernel⟩
private def ade : Fin 3 ↪ Fin 5 := ⟨![0,2,3],by decide +kernel⟩
private def ecd : Fin 3 ↪ Fin 5 := ⟨![3,1,2],by decide +kernel⟩
private def cef : Fin 3 ↪ Fin 5 := ⟨![1,3,4],by decide +kernel⟩
private def acde : Fin 4 ↪ Fin 5 := ⟨![0,1,2,3],by decide +kernel⟩
private def acef : Fin 4 ↪ Fin 5 := ⟨![0,1,3,4],by decide +kernel⟩
private def acfe : Fin 4 ↪ Fin 5 := ⟨![0,1,4,3],by decide +kernel⟩
private def acf : Fin 3 ↪ Fin 5 := ⟨![0,1,4],by decide +kernel⟩
private def cde : Fin 3 ↪ Fin 5 := ⟨![1,2,3],by decide +kernel⟩

def faceDCF := liftTable ace (TripleSectionData.terms 8)
def faceCCF := liftTable cde (TripleSectionData.terms 15)
def faceMerged := liftTable acde (FourSectionData.terms 14)

structure FirstSigns (x : Fin 5 → ℝ) : Prop where
  dcfC : 0 ≤ joint (x 0) (x 1) (x 3)
  dcfD : 0 ≤ joint (x 0) (x 2) (x 3)
  merged : 0 ≤ joint (x 0) (x 1+x 2) (x 3)
  ccf : 0 < crossed (x 3) (x 1) (x 2)
  cff : 0 < crossed (x 1) (x 3) (x 4)
  ccfCD : 0 < crossed (x 3) (x 1) (x 2+x 0)
  ccfDC : 0 < crossed (x 3) (x 2) (x 1+x 0)
  cffA : 0 < crossed (x 1) (x 3) (x 4+x 0)
  faceDcf : 0 < value x faceDCF
  faceCcf : 0 < value x faceCCF
  faceFull : 0 < value x faceMerged

structure SecondSigns (x : Fin 5 → ℝ) : Prop where
  dcf : 0 ≤ joint (x 0) (x 1) (x 4)
  cff : 0 < crossed (x 1) (x 4) (x 3+x 0)

theorem first_signs (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : Budget U first x) : FirstSigns x := by
  constructor
  · simpa [FiveChamberGenerators.dcf_value,ace,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four] using
      FiveChamberGenerators.dcf_nonneg U first 0 ace (by decide +kernel) x hx hc
  · simpa [FiveChamberGenerators.dcf_value,ade,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four] using
      FiveChamberGenerators.dcf_nonneg U first 6 ade (by decide +kernel) x hx hc
  · simpa [SixChamberMergedCosts.merged,SectionExpression.Expr.value,joint,acde,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four] using
      SixChamberMergedCosts.merged_nonneg U first 0 acde (by decide +kernel) x hx hc
  · simpa [FiveChamberGenerators.crossed_value,ecd,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four] using
      FiveChamberGenerators.ccf_pos U first 0 ecd (by decide +kernel) x hx hc
  · exact SixCrossedCosts.cff_pos U false first 0 cef (by decide +kernel) x hx hc
  · simpa [SixChamberMergedCosts.shifted,SectionExpression.Expr.value,crossed,acde,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four] using
      SixChamberMergedCosts.shifted_pos U false first 0 acde (by decide +kernel) x hx hc
  · simpa [SixChamberMergedCosts.shifted,SectionExpression.Expr.value,crossed,acde,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four] using
      SixChamberMergedCosts.shifted_pos U true first 0 acde (by decide +kernel) x hx hc
  · exact SixCrossedCosts.shifted_pos U false first 0 acef (by decide +kernel) x hx hc
  · exact FiveChamberGenerators.lift_pos U 0 (TripleSectionData.axes 8) first ace ace.injective
      (by decide +kernel) _ (fun V => ThreeAxisBudget.evaluate_pos V 8) x hx hc
  · exact FiveChamberGenerators.lift_pos U 0 (TripleSectionData.axes 15) first cde cde.injective
      (by decide +kernel) _ (fun V => ThreeAxisBudget.evaluate_pos V 15) x hx hc
  · exact FiveChamberGenerators.lift_pos U 0 (FourSectionData.axes 14) first acde acde.injective
      (by decide +kernel) _ (fun V => NineMaximizers.evaluate_pos_table V 14) x hx hc

theorem second_signs (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : Budget U second x) : SecondSigns x := by
  constructor
  · simpa [FiveChamberGenerators.dcf_value,acf,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four] using
      FiveChamberGenerators.dcf_nonneg U second 2 acf (by decide +kernel) x hx hc
  · exact SixCrossedCosts.shifted_pos U false second 2 acfe (by decide +kernel) x hx hc

theorem spectral_nonneg {a f g : ℝ} (ha : 0 ≤ a) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : 0 < crossed a f g) : 0 ≤ spectralDff a f g :=
  (SixDisjointCosts.spectral_pos_of_crossed ha hf hg h).le

theorem weighted_spectral_nonneg {a f g : ℝ} (ha : 0 ≤ a) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : 0 < crossed a f g) : 0 ≤ (1+f)*(1+g)*spectralDff a f g :=
  mul_nonneg (mul_nonneg (add_nonneg zero_le_one hf) (add_nonneg zero_le_one hg))
    (spectral_nonneg ha hf hg h)

end OMA.MDO4.MixedCapCosts
