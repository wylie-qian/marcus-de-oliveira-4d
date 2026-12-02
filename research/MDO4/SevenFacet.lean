import MDO4.FacetBound

/-!
# A facet beyond the separate seven-gap inequality

The proposed purely spectral replacement takes the sum of seven scores
minus the identity score and divides by six. At the nodes below it exceeds
the support height. A positive certificate with integer coefficients gives
the support bound for the signed weights of every unitary at the same facet.
-/

namespace OMA.MDO4.SevenFacet

open scoped BigOperators
open FacetBound (Perm Linear Term coeffSum liftedScore)

private def nodeNumerators : Fin 4 → ℤ × ℤ := ![(-1, 6), (6, -4), (-1, 5), (-6, 6)]

noncomputable def nodes (j : Fin 4) : ℂ :=
  ⟨((nodeNumerators j).1 : ℝ) / 6, ((nodeNumerators j).2 : ℝ) / 6⟩

noncomputable def score : (ℂ × ℂ) →ₗ[ℝ] ℝ :=
  Complex.reLm.comp (LinearMap.fst ℝ ℂ ℂ) -
  5 • (Complex.imLm.comp (LinearMap.fst ℝ ℂ ℂ)) -
  2 • (Complex.reLm.comp (LinearMap.snd ℝ ℂ ℂ)) -
  2 • (Complex.imLm.comp (LinearMap.snd ℝ ℂ ℂ))

def height (σ : Perm) : ℤ :=
  let b := nodeNumerators (σ 1)
  let p := _root_.MDO4.Certificate.multiply (nodeNumerators (σ 0)) (6 + b.1, b.2)
  let q := _root_.MDO4.Certificate.multiply p (nodeNumerators (σ 2))
  6 * (p.1 - 5 * p.2) - 2 * q.1 - 2 * q.2

theorem score_eq_height (σ : Perm) : liftedScore 0 1 2 nodes score σ = (height σ : ℝ) / 216 := by
  simp [liftedScore, score, nodes, height, _root_.MDO4.Certificate.multiply, nsmul_eq_mul,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  ring

theorem height_bound : ∀ σ : Perm, height σ ≤ 240 := by decide

def contact : Perm := ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩

theorem height_at_contact : height contact = 240 := by decide

theorem seven_term_excess :
    (∑ σ : Perm, if _root_.MDO4.Certificate.code σ ∈
      ([2143, 3412, 4321, 1423, 3241, 4132, 2314] : List ℕ) then height σ else 0) -
      height 1 = 1488 := by decide

private def gap : Linear := fun σ => 240 - height σ

private def terms : List (ℤ × Term) :=
  [(12, .pair 0 1 0 1), (474, .pair 0 1 0 2), (288, .pair 0 3 0 3), (898, .pair 2 3 0 2),
   (12, .cross 0 0 2 1), (36, .cross 0 0 2 2), (36, .cross 0 0 2 3), (20, .cross 0 0 3 1),
   (14, .cross 0 1 2 0), (38, .cross 0 1 2 2), (586, .cross 0 1 3 3), (20, .cross 0 2 3 1),
   (72, .cross 0 3 2 1), (576, .cross 1 1 1 1), (110, .cross 1 1 2 0), (110, .cross 1 1 2 2),
   (396, .cross 1 1 3 1), (610, .cross 1 1 3 3), (4, .cross 1 3 3 1), (786, .cross 2 1 3 3),
   (70, .cross 2 3 3 1), (370, .cross 3 1 3 3), (496, .cross 0 1 1 1), (506, .cross 1 1 2 1),
   (16, .cross 1 1 1 3), (12, .rows 0 2 ![0, 0, 1, 1]), (6, .rows 0 2 ![0, 1, 2, 2]),
   (20, .cols 0 1 ![0, 2, -1, -1]), (20, .cols 1 2 ![0, 2, -1, -1]),
   (38, .cols 1 3 ![0, 0, 1, -2]), (16, .cols 1 3 ![0, 2, 1, -2])]

private theorem terms_valid : ∀ e ∈ terms, 0 ≤ e.1 ∧ e.2.Valid := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem coefficient_identity : ∀ s t : Perm,
    1 * (gap s + gap t) = coeffSum terms s t + coeffSum terms t s := by
  decide

private theorem signed_height_le (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) :
    (∑ σ : Perm, weight U σ * (height σ : ℝ)) ≤ 240 := by
  have h := FacetBound.signed_gap_nonnegative_of_certificate U gap 1 (by decide) terms terms_valid
    coefficient_identity
  have hmass : (∑ σ : Perm, weight U σ) = 1 :=
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U
  simpa only [gap, Int.cast_sub, Int.cast_ofNat, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hmass, one_mul, sub_nonneg] using h

/-- The real score of any unitary barycenter is bounded by the same facet. -/
theorem unitary_support (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) :
    (∑ σ : Perm, weight U σ * liftedScore 0 1 2 nodes score σ) ≤
      liftedScore 0 1 2 nodes score contact := by
  simp only [score_eq_height, height_at_contact, ← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (signed_height_le U) (by norm_num)

end OMA.MDO4.SevenFacet
