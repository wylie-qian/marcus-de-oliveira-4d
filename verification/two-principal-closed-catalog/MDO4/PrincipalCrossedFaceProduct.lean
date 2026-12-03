import MDO4.CanonicalCrossedBudget
import MDO4.FiveSectionData
import MDO4.SectionDominance
import MDO4.SectionEmbedding

/-! Closed products of positive face factors and a specialization of the CCF divisor. -/
namespace OMA.MDO4.PrincipalCrossedFaceProduct

open scoped BigOperators Matrix
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open BudgetSymmetry (stabilizerUnitary ordinaryCost_stabilizer exceptional_stabilizer)
open CanonicalMatrixBudget (canonicalObstruction)
open ContactOrbitData (axis)
open SectionFactorBudget (PositiveOnBudget)
open SectionPolynomial (Term value)
open SpectralOrbit (Unitary4)

variable {m n : ℕ}

private theorem value_append (x : Fin n → ℝ) (a b : List (Term n)) :
    value x (a ++ b) = value x a + value x b := by
  induction a with
  | nil => simp [value]
  | cons t a ih => simp [value, ih, add_assoc]

theorem lifted_product (r : Fin 24) (small : Fin m ↪ Fin 13) (large : Fin n ↪ Fin 13)
    (f : Fin m → Fin n) (hf : Function.Injective f) (haxis : ∀ i, axis r (small i) = large (f i))
    (p : List (Term m)) (remainder q : List (Term n)) (extra : List (List (Term n)))
    (hfactor : SectionFactorization.check 3 q ((SectionEmbedding.liftTable f p ++ remainder) :: extra) = true)
    (hp : PositiveOnBudget small p) (hr : ∀ t ∈ remainder, 0 ≤ t.coefficient)
    (he : ∀ a ∈ extra, PositiveOnBudget large a) : PositiveOnBudget large q := by
  apply SectionFactorBudget.positive_product _ _ _ hfactor
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · intro U x hx hc
    have h := SectionEmbedding.positive_lift r small large f hf haxis p hp U x hx hc
    rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] at h ⊢
    exact (value_append x _ _).symm ▸ add_pos_of_pos_of_nonneg h (SectionPolynomial.value_nonneg x hx _ hr)
  · exact he a ha

private theorem ccf (U : Unitary4) (b c d : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcost : d * ordinaryCost (weight U) 9 + b * ordinaryCost (weight U) 3 +
      c * ordinaryCost (weight U) 4 < -expectation (weight U) exceptional) :
    0 < (1 + b) * (1 + c) + d * (1 - b * c) := by
  let m := ordinaryCost (weight U)
  have hm (i : Fin 13) : 0 ≤ m i := ordinaryCost_nonneg U i
  have hmatrix := CanonicalCrossedBudget.unitary_ccf U
  dsimp only at hmatrix
  apply SpectralOrbit.crossed_pair_cost_pos (A := Real.sqrt (m 9))
    (F := Real.sqrt (m 3)) (G := Real.sqrt (m 4)) hd hb hc
    (τ := canonicalObstruction (weight U))
  · rw [Real.sq_sqrt (hm 9), add_right_comm]
    exact hmatrix
  · rw [Real.sq_sqrt (hm 9), Real.sq_sqrt (hm 3), Real.sq_sqrt (hm 4)]
    unfold canonicalObstruction
    linarith only [hcost]

private def lowerAxes : Fin 4 ↪ Fin 13 := ⟨![0,3,5,11], by decide +kernel⟩

private def lowerTerms : List (Term 4) :=
  [⟨1, ![0,0,0,0]⟩, ⟨1, ![0,0,0,1]⟩, ⟨1, ![0,0,1,0]⟩, ⟨1, ![0,1,0,0]⟩,
   ⟨1, ![0,1,1,0]⟩, ⟨-1, ![0,1,1,1]⟩, ⟨1, ![1,0,0,0]⟩, ⟨1, ![1,0,0,1]⟩,
   ⟨1, ![1,0,1,0]⟩, ⟨1, ![1,1,0,0]⟩, ⟨1, ![1,1,1,0]⟩]

private theorem powers_at_literal (a b c d : ℕ) :
    let p : Fin 4 → ℕ := ![a,b,c,d]
    p 2 = c ∧ p 3 = d := ⟨rfl,rfl⟩

private theorem lowerValue (x : Fin 4 → ℝ) :
    value x lowerTerms =
      (1 + x 1) * (1 + x 2) + x 3 * (1 - x 1 * x 2) +
        x 0 * ((1 + x 1) * (1 + x 2) + x 3) := by
  norm_num [lowerTerms, value, Fin.prod_univ_four, powers_at_literal, Matrix.cons_val_succ', Matrix.cons_val_zero']
  ring

private theorem lower_pos : PositiveOnBudget lowerAxes lowerTerms := by
  intro U x hx hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, lowerValue]
  let V := stabilizerUnitary 2 U
  have h₃ : axis 2 3 = 3 := by decide +kernel
  have h₄ : axis 2 4 = 5 := by decide +kernel
  have h₉ : axis 2 9 = 11 := by decide +kernel
  rw [Fin.sum_univ_four] at hc
  change x 0 * ordinaryCost (weight U) 0 + x 1 * ordinaryCost (weight U) 3 +
    x 2 * ordinaryCost (weight U) 5 + x 3 * ordinaryCost (weight U) 11 <
      -expectation (weight U) exceptional at hc
  have hv : x 3 * ordinaryCost (weight V) 9 + x 1 * ordinaryCost (weight V) 3 +
      x 2 * ordinaryCost (weight V) 4 < -expectation (weight V) exceptional := by
    simp only [V, ordinaryCost_stabilizer, exceptional_stabilizer, h₃, h₄, h₉]
    linarith only [hc, mul_nonneg (hx 0) (ordinaryCost_nonneg U 0)]
  exact add_pos_of_pos_of_nonneg (ccf V _ _ _ (hx 1) (hx 2) (hx 3) hv)
    (mul_nonneg (hx 0) (add_nonneg (mul_nonneg (add_nonneg zero_le_one (hx 1))
      (add_nonneg zero_le_one (hx 2))) (hx 3)))

theorem five10 (p : List (Term 5))
    (h : SectionDominance.check 0 (Equiv.refl (Fin 4)) 1 [] p lowerTerms = true) :
    PositiveOnBudget (FiveSectionData.axes 10) p :=
  fun U => SectionDominance.evaluate_pos_of_check U 0 (Equiv.refl (Fin 4)) 3
    (FiveSectionData.axes 10) lowerAxes (by decide +kernel) 1 (by decide) [] p lowerTerms h lower_pos

end OMA.MDO4.PrincipalCrossedFaceProduct
