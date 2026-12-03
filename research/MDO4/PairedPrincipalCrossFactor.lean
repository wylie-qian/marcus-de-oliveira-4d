import MDO4.PairedPrincipalCrossCycles
import MDO4.FiveChamberCertificate
import MDO4.SixSectionData

/-! Identify the paired section-88 factor with the common six-axis table. -/
namespace OMA.MDO4.PairedPrincipalCrossFactor

open scoped BigOperators
open BlockGapCoordinates (ordinary exceptional)
open BlockGapRelabel (Mat)
open FiveChamberCertificate (constant coordinate sub constant_value coordinate_value sub_value)
open MixedCycleThirdValues (heightPart cubicPart signedPart factor)
open SectionExpression (Expr)
open SixSectionData (axes terms)
open SpectralCubic (products)

local infixl:65 " +ₑ " => Expr.add
local infixl:65 " -ₑ " => sub
local infixl:70 " *ₑ " => Expr.mul

private def factorExpr : Expr 6 :=
  let one := constant 1
  let a := coordinate 0
  let b := coordinate 1
  let c := coordinate 2
  let d := coordinate 3
  let e := coordinate 4
  let f := coordinate 5
  let height := (one +ₑ b) *ₑ (one +ₑ c) *ₑ (one +ₑ e +ₑ f) +ₑ (one +ₑ b +ₑ c) *ₑ e *ₑ f
  let cubic := height +ₑ d *ₑ (one +ₑ b +ₑ f) *ₑ (one +ₑ c +ₑ e)
  cubic *ₑ ((one +ₑ a) *ₑ (cubic -ₑ constant 4 *ₑ b *ₑ c *ₑ d *ₑ e *ₑ f) +ₑ a *ₑ a *ₑ d *ₑ height)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem checked : SectionExpression.check 2 (.table (terms 88)) factorExpr = true := by
  decide +kernel

/-- The explicit paired factor has exactly the coefficients in the original section table. -/
theorem value_eq_factor (x : Fin 6 → ℝ) : SectionPolynomial.value x (terms 88) = factor x := by
  have he := SectionExpression.value_eq_of_check 2 _ _ checked x
  simpa only [factorExpr, Expr.value, constant_value, coordinate_value, sub_value, Int.cast_one,
    Int.cast_ofNat, factor, signedPart, cubicPart, heightPart, pow_two] using he

private theorem axes_eq : ((axes 88 : Fin 6 ↪ Fin 13) : Fin 6 → Fin 13) = MixedCycleThirdValues.axes :=
  by decide +kernel

/-- Positivity on axes zero and three suffices. The other four coordinates may vanish. -/
theorem no_matching_of_zero (A : Mat) (hA : A.rank ≤ 2) (m : ℝ) (x : Fin 6 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (ha : 0 < x 0) (hd : 0 < x 3)
    (h : ∀ p, (products A p).re = m-(exceptional p+∑ i, x i*ordinary (axes 88 i) p))
    (hz : SectionPolynomial.value x (terms 88) = 0) : False := by
  have hv : (![x 0,x 1,x 2,x 3,x 4,x 5] : Fin 6 → ℝ) = x := by funext i; fin_cases i <;> rfl
  have hp := PairedPrincipalCrossCycles.factor_pos_of_matching A hA m (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    ha (hx 1) (hx 2) hd (hx 4) (hx 5) (by
      intro p
      change (products A p).re = m-(exceptional p+∑ i, (![x 0,x 1,x 2,x 3,x 4,x 5] : Fin 6 → ℝ) i*
        ordinary (MixedCycleThirdValues.axes i) p)
      rw [hv, ← axes_eq]
      exact h p)
  rw [hv] at hp
  exact hp.ne' ((value_eq_factor x).symm.trans hz)

end OMA.MDO4.PairedPrincipalCrossFactor
