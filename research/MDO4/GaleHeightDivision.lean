import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Division by the selected linear matching coordinate as a polynomial operation. -/
namespace OMA.MDO4.GaleHeightDivision

open Polynomial
open scoped Polynomial

variable {R : Type*} [CommRing R]

/-- Polynomial division by X is exact if evaluation at zero vanishes. -/
theorem X_mul_divX_of_eval_zero (p : R[X]) (hp : p.eval 0 = 0) :
    X * p.divX = p := by
  have hc : p.coeff 0 = 0 := p.coeff_zero_eq_eval_zero.trans hp
  simpa only [hc, C_0, add_zero] using X_mul_divX_add p

/-- When the two remainders vanish at the selected matching hyperplane, the
full height expression splits into a coordinate multiple and a cubic multiple.
Here the selected matching is minus twice X. -/
theorem factor_height
    (A B k h s v u t : R[X])
    (ha : A.eval 0 = (h*u).eval 0)
    (hb : B.eval 0 = (-(k*u+24*h*k*s)).eval 0) :
    A + t*B + t^2*(24*k^2*s+96*X*k*v) + t^3*(48*X*k^2) =
      X*((A-h*u).divX+t*(B+k*u+24*h*k*s).divX+96*t^2*k*v+48*t^3*k^2) +
      (k*t-h)*(-u+24*t*k*s) := by
  have ha' : X * (A-h*u).divX = A-h*u :=
    X_mul_divX_of_eval_zero _ (by rw [eval_sub, ha, sub_self])
  have hb' : X * (B+k*u+24*h*k*s).divX = B+k*u+24*h*k*s :=
    X_mul_divX_of_eval_zero _ (by rw [add_assoc, eval_add, hb, eval_neg, neg_add_cancel])
  linear_combination -ha' - t*hb'

end OMA.MDO4.GaleHeightDivision
