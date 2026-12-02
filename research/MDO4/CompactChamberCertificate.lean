import MDO4.FiveChamberCertificate

/-! A chamber sign can check its computed remainder without storing an expanded table. -/

namespace OMA.MDO4.CompactChamberCertificate

open scoped BigOperators
open SectionExpression (Expr)
open FiveChamberCertificate (constant constant_value sub sub_value)

variable {s n : ℕ}

private def sumExpr (l : List (Expr s)) : Expr s := l.foldr Expr.add (constant 0)

private theorem sumExpr_value {R : Type*} [CommRing R] (l : List (Expr s)) (x : Fin s → R) :
    (sumExpr l).value x = (l.map (fun f => f.value x)).sum := by
  induction l with
  | nil => simp [sumExpr]
  | cons f l ih =>
    change f.value x + (sumExpr l).value x = _
    simp only [ih, List.map_cons, List.sum_cons]

/-- Group all the weights of each generator into one expression. -/
def weightedSum (coeff generator : Fin n → Expr s) : Expr s :=
  sumExpr (List.ofFn (fun i => Expr.mul (coeff i) (generator i)))

theorem weightedSum_value {R : Type*} [CommRing R] (coeff generator : Fin n → Expr s) (x : Fin s → R) :
    (weightedSum coeff generator).value x = ∑ i, (coeff i).value x * (generator i).value x := by
  simp only [weightedSum, sumExpr_value, List.map_ofFn, Function.comp_def, Expr.value, List.sum_ofFn]

/-- Compute the residual from the existing section and generator expressions. -/
def remainder (factor multiplier : Expr s) (coeff generator : Fin n → Expr s) (anchor : ℤ) : Expr s :=
  sub (.mul multiplier factor) (.add (constant anchor) (weightedSum coeff generator))

theorem remainder_value {R : Type*} [CommRing R] (factor multiplier : Expr s)
    (coeff generator : Fin n → Expr s) (anchor : ℤ) (x : Fin s → R) :
    (remainder factor multiplier coeff generator anchor).value x =
      multiplier.value x * factor.value x -
        ((anchor : R) + ∑ i, (coeff i).value x * (generator i).value x) := by
  simp only [remainder, sub_value, Expr.value, constant_value, weightedSum_value]

/-- A nonnegative residual and either kind of strict anchor certify the factor. -/
theorem factor_pos_of_remainder (factor multiplier : Expr s) (coeff generator : Fin n → Expr s)
    (anchor : ℤ) (x : Fin s → ℝ) (hm : 0 < multiplier.value x)
    (hc : ∀ i, 0 ≤ (coeff i).value x) (hg : ∀ i, 0 ≤ (generator i).value x)
    (ha : 0 ≤ anchor) (hs : 0 < anchor ∨ ∃ i, 0 < (coeff i).value x ∧ 0 < (generator i).value x)
    (hr : 0 ≤ (remainder factor multiplier coeff generator anchor).value x) :
    0 < factor.value x := by
  have hnonneg (i : Fin n) : 0 ≤ (coeff i).value x * (generator i).value x :=
    mul_nonneg (hc i) (hg i)
  have ha' : 0 ≤ (anchor : ℝ) := by exact_mod_cast ha
  have hp : 0 < (anchor : ℝ) + ∑ i, (coeff i).value x * (generator i).value x := by
    rcases hs with hs | ⟨i,hi,hsi⟩
    · exact add_pos_of_pos_of_nonneg (by exact_mod_cast hs) (Finset.sum_nonneg (fun i _ => hnonneg i))
    · exact add_pos_of_nonneg_of_pos ha' (Finset.sum_pos' (fun i _ => hnonneg i)
        ⟨i, Finset.mem_univ i, mul_pos hi hsi⟩)
  rw [remainder_value] at hr
  exact (mul_pos_iff_of_pos_left hm).mp (hp.trans_le (sub_nonneg.mp hr))

/-- One bounded integer sign check suffices even when the remainder is never expanded. -/
theorem factor_pos (degree : Fin s → ℕ) (bits : ℕ) (factor multiplier : Expr s)
    (coeff generator : Fin n → Expr s) (anchor : ℤ)
    (hcheck : SectionExpression.checkNonnegativeAt degree bits
      (remainder factor multiplier coeff generator anchor) = true)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) (hm : 0 < multiplier.value x)
    (hc : ∀ i, 0 ≤ (coeff i).value x) (hg : ∀ i, 0 ≤ (generator i).value x)
    (ha : 0 ≤ anchor) (hs : 0 < anchor ∨ ∃ i, 0 < (coeff i).value x ∧ 0 < (generator i).value x) :
    0 < factor.value x :=
  factor_pos_of_remainder factor multiplier coeff generator anchor x hm hc hg ha hs
    (SectionExpression.nonneg_of_checkNonnegativeAt degree bits _ hcheck x hx)

end OMA.MDO4.CompactChamberCertificate
