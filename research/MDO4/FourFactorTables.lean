import MDO4.FourAxisFactors
import MDO4.FourSectionData
import MDO4.SectionBudget

/-! Match the fourteen factored four-axis polynomials with their sparse sections. -/

namespace OMA.MDO4.FourFactorTables

open scoped BigOperators Matrix
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open SpectralOrbit (Unitary4)
open SectionPolynomial (polynomial value)

/-- Corresponding rows of the forty residual four-axis sections. -/
def factorIndex : Fin 14 → Fin 40 := ![0,1,6,10,14,17,18,21,25,28,31,36,37,38]

private theorem axis_values : ∀ t i, FourSectionData.axes (factorIndex t) i = FourAxisFactors.axes t i := by
  decide +kernel

/-- The ordered ordinary directions agree with the directions in the factored proof. -/
theorem axes_eq (t : Fin 14) : FourSectionData.axes (factorIndex t) = FourAxisFactors.axes t :=
  Function.Embedding.ext (axis_values t)

private theorem powers_at_literal (a b c d : ℕ) :
    let p : Fin 4 → ℕ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.elim0 : Fin 0 → ℕ))))
    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem value_eq_factoredPolynomial {R : Type*} [CommRing R] (t : Fin 14) (x : Fin 4 → R) :
    value x (FourSectionData.terms (factorIndex t)) =
      FourAxisFactors.factoredPolynomial t (x 0) (x 1) (x 2) (x 3) := by
  fin_cases t <;> unfold_four_axis_factors
  all_goals
    conv_lhs =>
      arg 2
      cbv
    norm_num [value, Fin.prod_univ_four, powers_at_literal]
    ring

/-- The integer polynomial represented by a factored row is its symbolic factor product. -/
theorem polynomial_eq_factoredPolynomial (t : Fin 14) : polynomial (FourSectionData.terms (factorIndex t)) =
    FourAxisFactors.factoredPolynomial t (MvPolynomial.X 0) (MvPolynomial.X 1)
      (MvPolynomial.X 2) (MvPolynomial.X 3) := by
  have h := SectionPolynomial.eval₂_polynomial (R := MvPolynomial (Fin 4) ℤ) MvPolynomial.X
    (FourSectionData.terms (factorIndex t))
  change MvPolynomial.aeval MvPolynomial.X (polynomial (FourSectionData.terms (factorIndex t))) = _ at h
  rw [MvPolynomial.aeval_X_left_apply] at h
  exact h.trans (value_eq_factoredPolynomial t MvPolynomial.X)

/-- The sparse value of each factored row is strictly positive under its original unitary budget. -/
theorem value_pos (U : Unitary4) (t : Fin 14) (u : Fin 4 → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hc : (∑ i, u i * ordinaryCost (weight U) (FourSectionData.axes (factorIndex t) i)) <
      -expectation (weight U) exceptional) : 0 < value u (FourSectionData.terms (factorIndex t)) := by
  rw [value_eq_factoredPolynomial]
  exact FourAxisFactors.factoredPolynomial_pos U t u hu (axes_eq t ▸ hc)

/-- Positivity in the form used by the integer section-square budget theorem. -/
theorem evaluate_pos (U : Unitary4) (t : Fin 14) (u : Fin 4 → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hc : (∑ i, u i * ordinaryCost (weight U) (FourSectionData.axes (factorIndex t) i)) <
      -expectation (weight U) exceptional) :
    0 < SectionBudget.evaluate u (polynomial (FourSectionData.terms (factorIndex t))) := by
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact value_pos U t u hu hc

end OMA.MDO4.FourFactorTables
