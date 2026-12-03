import MDO4.MixedCapParameters
import MDO4.CompactCoefficientExpressions

/-! Compute the generators from the actual three-term budget functions. -/
namespace OMA.MDO4.CompactMixedCapGenerators

open SectionExpression (Expr)
open SectionPolynomial (Term value)
open MixedCapCosts (FirstSigns SecondSigns spectral_nonneg weighted_spectral_nonneg)
open MixedCapParameters (firstPoint secondPoint keepFirst)
open FiveChamberCertificate (constant coordinate sub constant_value coordinate_value sub_value)
open FiveChamberCoordinates (power power_value)
open FiveChamberCosts (crossed joint)
open FiveFractionalBudget (spectralDff)

variable {s : ℕ}

private def jointExpr (a f g : Expr s) := sub (.add f g) (.mul (.mul a f) g)

private def crossedExpr (a f g : Expr s) : Expr s :=
  .add (.mul (.add (constant 1) f) (.add (constant 1) g)) (.mul a (sub (constant 1) (.mul f g)))

private def spectralExpr (a f g : Expr s) : Expr s :=
  .add (.add (.mul (.add (.add (.mul a a) a) (constant 1)) (.add f g)) (.add a (constant 1)))
    (.mul (.mul (sub (.add (constant 1) a) (.mul (.mul (constant 2) a) a)) f) g)

private def weightedSpectral (a f g : Expr s) : Expr s :=
  .mul (.mul (.add (constant 1) f) (.add (constant 1) g)) (spectralExpr a f g)

private def liftedCrossed (a f g u t : Expr s) : Expr s :=
  .add (.mul (.add (constant 1) f) (.add (.mul u (.add (constant 1) g)) t))
    (.mul a (sub (.mul u (sub (constant 1) (.mul f g))) (.mul t f)))

private def liftedSpectral (a f g u t : Expr s) : Expr s :=
  .add (.add (.mul (.add (.add (.mul a a) a) (constant 1)) (.add (.mul u (.add f g)) t))
    (.mul (.add a (constant 1)) u))
    (.mul (.mul (sub (.add (constant 1) a) (.mul (.mul (constant 2) a) a)) f) (.add (.mul u g) t))

private theorem joint_value (p : Fin s → ℝ) (a f g : Expr s) :
    (jointExpr a f g).value p = joint (a.value p) (f.value p) (g.value p) := by
  simp [jointExpr, joint, Expr.value]

private theorem crossed_value (p : Fin s → ℝ) (a f g : Expr s) :
    (crossedExpr a f g).value p = crossed (a.value p) (f.value p) (g.value p) := by
  simp [crossedExpr, crossed, sub_value, Expr.value]

private theorem spectral_value (p : Fin s → ℝ) (a f g : Expr s) :
    (spectralExpr a f g).value p = spectralDff (a.value p) (f.value p) (g.value p) := by
  simp [spectralExpr, spectralDff, sub_value, Expr.value]
  ring

private theorem weighted_value (p : Fin s → ℝ) (a f g : Expr s) :
    (weightedSpectral a f g).value p =
      (1+f.value p)*(1+g.value p)*spectralDff (a.value p) (f.value p) (g.value p) := by
  simp [weightedSpectral, spectral_value, Expr.value]

private theorem lifted_crossed_value (p : Fin s → ℝ) (a f g u t : Expr s) (b : ℝ)
    (h : u.value p*b=t.value p) :
    (liftedCrossed a f g u t).value p = u.value p * crossed (a.value p) (f.value p) (g.value p+b) := by
  simp [liftedCrossed, crossed, Expr.value, sub_value, ← h]
  ring

private theorem lifted_spectral_value (p : Fin s → ℝ) (a f g u t : Expr s) (b : ℝ)
    (h : u.value p*b=t.value p) :
    (liftedSpectral a f g u t).value p = u.value p * spectralDff (a.value p) (f.value p) (g.value p+b) := by
  simp [liftedSpectral, spectralDff, Expr.value, sub_value, ← h]
  ring


private def lowExpr : Fin 19 → Expr 5 :=
  ![(crossedExpr (coordinate 4) (coordinate 2) (Expr.add (coordinate 3) (coordinate 0))),
    (spectralExpr (coordinate 4) (coordinate 2) (Expr.add (coordinate 3) (coordinate 0))),
    (crossedExpr (coordinate 4) (coordinate 3) (Expr.add (coordinate 2) (coordinate 0))),
    (spectralExpr (coordinate 4) (coordinate 3) (Expr.add (coordinate 2) (coordinate 0))),
    (crossedExpr (coordinate 4) (coordinate 2) (coordinate 3)),
    (spectralExpr (coordinate 2) (coordinate 4) (Expr.add (constant 0) (coordinate 0))),
    (weightedSpectral (coordinate 2) (coordinate 4) (Expr.add (constant 0) (coordinate 0))),
    (jointExpr (coordinate 0) (coordinate 2) (coordinate 4)),
    (jointExpr (coordinate 0) (coordinate 3) (coordinate 4)),
    (jointExpr (coordinate 0) (Expr.add (coordinate 2) (coordinate 3)) (coordinate 4)),
    (sub (Expr.add (constant 1) (Expr.mul (coordinate 0) (coordinate 1))) (Expr.mul (coordinate 1) (coordinate 2))),
    (power (sub (coordinate 0) (coordinate 2)) 2),
    (power (sub (coordinate 0) (constant 1)) 2),
    (power (sub (coordinate 2) (coordinate 4)) 2),
    (power (sub (coordinate 2) (constant 1)) 2),
    (power (sub (coordinate 3) (coordinate 4)) 2),
    (power (sub (coordinate 1) (Expr.mul (Expr.add (constant 1) (Expr.mul (coordinate 0) (coordinate 1))) (coordinate 2))) 2),
    (power (sub (coordinate 1) (Expr.mul (Expr.add (constant 1) (Expr.mul (coordinate 0) (coordinate 1))) (coordinate 4))) 2),
    (power (sub (coordinate 1) (Expr.mul (Expr.add (constant 1) (Expr.mul (coordinate 0) (coordinate 1))) (constant 1))) 2)]

def low (j : Fin 19) : List (Term 5) := CompactCoefficientExpressions.terms (lowExpr j)

theorem low_nonneg (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : FirstSigns ![x 0,x 2,x 3,x 4,0]) (hcap : 0 ≤ 1+x 0*x 1-x 1*x 2)
    (j : Fin 19) : 0 ≤ value x (low j) := by
  rw [low,CompactCoefficientExpressions.value_terms]
  fin_cases j <;> simp only [lowExpr,Matrix.cons_val_zero',Matrix.cons_val_succ',
    joint_value,crossed_value,spectral_value,weighted_value,Expr.value,
    power_value,coordinate_value,sub_value,constant_value,Int.cast_one,Int.cast_zero]
  · exact h.ccfCD.le
  · exact spectral_nonneg (hx 4) (hx 2) (add_nonneg (hx 3) (hx 0)) h.ccfCD
  · exact h.ccfDC.le
  · exact spectral_nonneg (hx 4) (hx 3) (add_nonneg (hx 2) (hx 0)) h.ccfDC
  · exact h.ccf.le
  · exact spectral_nonneg (hx 2) (hx 4) (add_nonneg (le_refl 0) (hx 0)) h.cffA
  · exact weighted_spectral_nonneg (hx 2) (hx 4) (add_nonneg (le_refl 0) (hx 0)) h.cffA
  · exact h.dcfC
  · exact h.dcfD
  · exact h.merged
  · exact hcap
  · exact sq_nonneg ((x 0)-(x 2))
  · exact sq_nonneg ((x 0)-1)
  · exact sq_nonneg ((x 2)-(x 4))
  · exact sq_nonneg ((x 2)-1)
  · exact sq_nonneg ((x 3)-(x 4))
  · exact sq_nonneg ((x 1)-(1+(x 0)*(x 1))*(x 2))
  · exact sq_nonneg ((x 1)-(1+(x 0)*(x 1))*(x 4))
  · exact sq_nonneg ((x 1)-(1+(x 0)*(x 1))*1)

private def highExpr : Fin 19 → Expr 6 :=
  ![(crossedExpr (coordinate 4) (coordinate 2) (Expr.add (coordinate 3) (coordinate 0))),
    (spectralExpr (coordinate 4) (coordinate 2) (Expr.add (coordinate 3) (coordinate 0))),
    (weightedSpectral (coordinate 4) (coordinate 2) (Expr.add (coordinate 3) (coordinate 0))),
    (crossedExpr (coordinate 4) (coordinate 3) (Expr.add (coordinate 2) (coordinate 0))),
    (spectralExpr (coordinate 4) (coordinate 3) (Expr.add (coordinate 2) (coordinate 0))),
    (weightedSpectral (coordinate 4) (coordinate 3) (Expr.add (coordinate 2) (coordinate 0))),
    (crossedExpr (coordinate 4) (coordinate 2) (coordinate 3)),
    (spectralExpr (coordinate 4) (coordinate 2) (coordinate 3)),
    (weightedSpectral (coordinate 4) (coordinate 2) (coordinate 3)),
    (crossedExpr (coordinate 2) (coordinate 4) (Expr.add (coordinate 5) (coordinate 0))),
    (spectralExpr (coordinate 2) (coordinate 4) (Expr.add (coordinate 5) (coordinate 0))),
    (liftedCrossed (coordinate 2) (coordinate 5) (coordinate 4) (Expr.add (constant 1) (Expr.mul (coordinate 0) (coordinate 1))) (coordinate 1)),
    (liftedSpectral (coordinate 2) (coordinate 5) (coordinate 4) (Expr.add (constant 1) (Expr.mul (coordinate 0) (coordinate 1))) (coordinate 1)),
    (crossedExpr (coordinate 2) (coordinate 4) (coordinate 5)),
    (spectralExpr (coordinate 2) (coordinate 4) (coordinate 5)),
    (weightedSpectral (coordinate 2) (coordinate 4) (coordinate 5)),
    (Expr.table (SectionEmbedding.liftTable keepFirst MixedCapCosts.faceMerged)),
    (Expr.table (SectionEmbedding.liftTable keepFirst MixedCapCosts.faceDCF)),
    (Expr.table (SectionEmbedding.liftTable keepFirst MixedCapCosts.faceCCF))]

def high (j : Fin 19) : List (Term 6) := CompactCoefficientExpressions.terms (highExpr j)

theorem high_nonneg (p : Fin 6 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : FirstSigns (firstPoint p))
    (hs2 : SecondSigns (secondPoint (p 1/(1+p 0*p 1)) p))
    (j : Fin 19) : 0 ≤ value p (high j) := by
  have hd : 0 < 1+p 0*p 1 := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hp 0) (hp 1))
  have hb : (1+p 0*p 1)*(p 1/(1+p 0*p 1)) = p 1 := by
    rw [mul_comm,div_mul_cancel₀ _ hd.ne']
  have he : p ∘ keepFirst = firstPoint p := by
    funext i
    fin_cases i <;> rfl
  rw [high,CompactCoefficientExpressions.value_terms]
  fin_cases j <;> simp only [highExpr,Matrix.cons_val_zero',Matrix.cons_val_succ',
    crossed_value,spectral_value,weighted_value,Expr.value,coordinate_value]
  · exact hs.ccfCD.le
  · exact spectral_nonneg (hp 4) (hp 2) (add_nonneg (hp 3) (hp 0)) hs.ccfCD
  · exact weighted_spectral_nonneg (hp 4) (hp 2) (add_nonneg (hp 3) (hp 0)) hs.ccfCD
  · exact hs.ccfDC.le
  · exact spectral_nonneg (hp 4) (hp 3) (add_nonneg (hp 2) (hp 0)) hs.ccfDC
  · exact weighted_spectral_nonneg (hp 4) (hp 3) (add_nonneg (hp 2) (hp 0)) hs.ccfDC
  · exact hs.ccf.le
  · exact spectral_nonneg (hp 4) (hp 2) (hp 3) hs.ccf
  · exact weighted_spectral_nonneg (hp 4) (hp 2) (hp 3) hs.ccf
  · exact hs.cffA.le
  · exact spectral_nonneg (hp 2) (hp 4) (add_nonneg (hp 5) (hp 0)) hs.cffA
  · rw [lifted_crossed_value _ _ _ _ _ _ (p 1/(1+p 0*p 1))
      (by simpa only [coordinate_value,Expr.value,constant_value,Int.cast_one] using hb)]
    simpa only [coordinate_value,Expr.value,constant_value,Int.cast_one] using! mul_nonneg hd.le (hs2.cff.le)
  · rw [lifted_spectral_value _ _ _ _ _ _ (p 1/(1+p 0*p 1))
      (by simpa only [coordinate_value,Expr.value,constant_value,Int.cast_one] using hb)]
    simpa only [coordinate_value,Expr.value,constant_value,Int.cast_one] using! mul_nonneg hd.le (spectral_nonneg (hp 2) (hp 5) (add_nonneg (hp 4) (div_nonneg (hp 1) hd.le)) hs2.cff)
  · exact hs.cff.le
  · exact spectral_nonneg (hp 2) (hp 4) (hp 5) hs.cff
  · exact weighted_spectral_nonneg (hp 2) (hp 4) (hp 5) hs.cff
  · rw [SectionEmbedding.value_lift keepFirst keepFirst.injective,he]
    exact hs.faceFull.le
  · rw [SectionEmbedding.value_lift keepFirst keepFirst.injective,he]
    exact hs.faceDcf.le
  · rw [SectionEmbedding.value_lift keepFirst keepFirst.injective,he]
    exact hs.faceCcf.le

end OMA.MDO4.CompactMixedCapGenerators
