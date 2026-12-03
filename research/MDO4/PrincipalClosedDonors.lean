import MDO4.CanonicalCrossedBudget
import MDO4.FiveSectionData
import MDO4.FourSectionData
import MDO4.SectionFactorBudget
import MDO4.SectionSupportTable
import MDO4.TripleSectionData

/-! The two lower-dimensional sections used by the closed support rows 98 and 99. -/
namespace OMA.MDO4.PrincipalClosedDonors

open scoped BigOperators
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open CanonicalMatrixBudget (canonicalObstruction)
open SectionFactorBudget (PositiveOnBudget)
open SectionPolynomial (Term value eval₂_polynomial)
open SpectralOrbit (Unitary4 crossed_pair_cost_pos)

/-- Strict cost on the two singleton blocks and their crossed block gives the CCF factor. -/
theorem crossed_cost (U : Unitary4) {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hc : a * ordinaryCost (weight U) 3 + b * ordinaryCost (weight U) 4 +
      d * ordinaryCost (weight U) 9 < -expectation (weight U) exceptional) :
    0 < (1 + a) * (1 + b) + d - a * b * d := by
  let m := ordinaryCost (weight U)
  let τ := canonicalObstruction (weight U)
  have hm (i : Fin 13) : 0 ≤ m i := ordinaryCost_nonneg U i
  have hcost : d * m 9 + a * m 3 + b * m 4 < 2 * τ := by
    dsimp only [τ, m, canonicalObstruction]
    linarith only [hc]
  have h := crossed_pair_cost_pos (τ := τ)
    (A := Real.sqrt (m 9)) (F := Real.sqrt (m 3)) (G := Real.sqrt (m 4))
    hd ha hb
    (by
      rw [Real.sq_sqrt (hm 9)]
      have h := CanonicalCrossedBudget.unitary_ccf U
      change 2 * τ ≤ m 9 + 2 * Real.sqrt (m 3) * Real.sqrt (m 4) +
        2 * Real.sqrt (m 9) * (Real.sqrt (m 3) + Real.sqrt (m 4)) at h
      linarith only [h])
    (by simpa only [Real.sq_sqrt (hm 9), Real.sq_sqrt (hm 3), Real.sq_sqrt (hm 4)] using hcost)
  nlinarith only [h]

private theorem tripleAxes : ∀ i, TripleSectionData.axes 15 i = (![3, 4, 9] : Fin 3 → Fin 13) i := by
  decide +kernel

private theorem triplePowers (a b d : ℕ) :
    let p : Fin 3 → ℕ := Fin.cons a (Fin.cons b (Fin.cons d (Fin.elim0 : Fin 0 → ℕ)))
    p 0 = a ∧ p 1 = b ∧ p 2 = d := ⟨rfl,rfl,rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem triple15 : PositiveOnBudget (TripleSectionData.axes 15) (TripleSectionData.terms 15) := by
  intro U x hx hc
  let a := x 0
  let b := x 1
  let d := x 2
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have hd : 0 ≤ d := hx 2
  simp only [Fin.sum_univ_three, tripleAxes] at hc
  change a * ordinaryCost (weight U) 3 + b * ordinaryCost (weight U) 4 +
    d * ordinaryCost (weight U) 9 < -expectation (weight U) exceptional at hc
  have h := crossed_cost U ha hb hd hc
  have hv : value x (TripleSectionData.terms 15) =
      (1 + a) * (1 + b) * (a * b + a + b + d + 1) * ((1 + a) * (1 + b) + d - a * b * d) := by
    conv_lhs =>
      arg 2
      cbv
    norm_num [value, Fin.prod_univ_three, triplePowers, a, b, d]
    ring
  rw [SectionBudget.evaluate, eval₂_polynomial, hv]
  positivity

private def signedFactor :=
  ([⟨1, ![0,0,0,0]⟩, ⟨1, ![0,0,0,1]⟩, ⟨1, ![0,0,1,0]⟩, ⟨1, ![0,0,1,1]⟩,
   ⟨1, ![0,1,0,0]⟩, ⟨1, ![0,1,1,0]⟩, ⟨2, ![1,0,0,0]⟩, ⟨1, ![1,0,0,1]⟩,
   ⟨1, ![1,0,1,0]⟩, ⟨1, ![1,0,1,1]⟩, ⟨2, ![1,1,0,0]⟩, ⟨-1, ![1,1,0,1]⟩,
   ⟨1, ![1,1,1,0]⟩, ⟨-1, ![1,1,1,1]⟩, ⟨1, ![2,0,0,0]⟩, ⟨1, ![2,0,1,1]⟩,
   ⟨1, ![2,1,0,0]⟩, ⟨-1, ![2,1,0,1]⟩] : List (Term 4))

private def positiveFactor : List (Term 4) :=
  [⟨1, ![0,0,0,0]⟩, ⟨1, ![0,0,0,1]⟩, ⟨1, ![0,0,1,0]⟩, ⟨1, ![0,0,1,1]⟩,
   ⟨2, ![0,1,0,0]⟩, ⟨1, ![0,1,0,1]⟩, ⟨2, ![0,1,1,0]⟩, ⟨1, ![0,1,1,1]⟩,
   ⟨1, ![0,2,0,0]⟩, ⟨1, ![0,2,1,0]⟩, ⟨1, ![1,0,0,0]⟩, ⟨2, ![1,1,0,0]⟩,
   ⟨1, ![1,2,0,0]⟩]

private theorem fourAxes : ∀ i, FourSectionData.axes 37 i = (![3, 4, 7, 9] : Fin 4 → Fin 13) i := by
  decide +kernel

private theorem fourPowers (a b c d : ℕ) :
    let p : Fin 4 → ℕ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.elim0 : Fin 0 → ℕ))))
    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d := ⟨rfl,rfl,rfl,rfl⟩

private theorem signedPositive : PositiveOnBudget (FourSectionData.axes 37) signedFactor := by
  intro U x hx hc
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have hcc : 0 ≤ c := hx 2
  have hd : 0 ≤ d := hx 3
  simp only [Fin.sum_univ_four, fourAxes] at hc
  change a * ordinaryCost (weight U) 3 + b * ordinaryCost (weight U) 4 +
    c * ordinaryCost (weight U) 7 + d * ordinaryCost (weight U) 9 <
      -expectation (weight U) exceptional at hc
  have h := crossed_cost U ha hb hd (by linarith only [hc, mul_nonneg hcc (ordinaryCost_nonneg U 7)])
  have hv : value x signedFactor =
      (1 + a + c) * ((1 + a) * (1 + b) + d - a * b * d) + a * (1 + a) * c * d := by
    conv_lhs =>
      arg 2
      cbv
    norm_num [value, Fin.prod_univ_four, fourPowers, a, b, c, d]
    ring
  rw [SectionBudget.evaluate, eval₂_polynomial, hv]
  positivity

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem four37 : PositiveOnBudget (FourSectionData.axes 37) (FourSectionData.terms 37) := by
  apply SectionFactorBudget.positive_product _ _ [signedFactor, positiveFactor] (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact signedPositive
  · intro _ x hx _
    exact SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fivePositiveFactor :=
  ([⟨1, ![0,0,0,0,0]⟩, ⟨1, ![0,0,0,0,1]⟩, ⟨1, ![0,0,0,1,0]⟩, ⟨1, ![0,0,0,1,1]⟩,
    ⟨1, ![0,0,1,0,0]⟩, ⟨1, ![0,0,1,0,1]⟩, ⟨1, ![0,0,1,1,0]⟩, ⟨1, ![0,1,0,0,0]⟩,
    ⟨1, ![0,1,1,0,0]⟩, ⟨1, ![1,0,0,0,0]⟩, ⟨1, ![1,0,0,0,1]⟩, ⟨1, ![1,1,0,0,0]⟩] : List (Term 5))

private def fiveSignedFactor :=
  ([⟨1, ![0,0,0,0,0]⟩, ⟨1, ![0,0,0,0,1]⟩, ⟨1, ![0,0,0,1,0]⟩, ⟨1, ![0,0,0,1,1]⟩,
    ⟨1, ![0,0,1,0,0]⟩, ⟨1, ![0,0,1,0,1]⟩, ⟨1, ![0,0,1,1,0]⟩, ⟨2, ![0,1,0,0,0]⟩,
    ⟨1, ![0,1,0,0,1]⟩, ⟨1, ![0,1,0,1,0]⟩, ⟨1, ![0,1,0,1,1]⟩, ⟨2, ![0,1,1,0,0]⟩,
    ⟨1, ![0,1,1,0,1]⟩, ⟨1, ![0,1,1,1,0]⟩, ⟨1, ![0,2,0,0,0]⟩, ⟨1, ![0,2,0,1,1]⟩,
    ⟨1, ![0,2,1,0,0]⟩, ⟨1, ![0,2,1,1,1]⟩, ⟨2, ![1,0,0,0,0]⟩, ⟨2, ![1,0,0,0,1]⟩,
    ⟨1, ![1,0,0,1,0]⟩, ⟨1, ![1,0,0,1,1]⟩, ⟨1, ![1,0,1,0,0]⟩, ⟨1, ![1,0,1,0,1]⟩,
    ⟨1, ![1,0,1,1,0]⟩, ⟨4, ![1,1,0,0,0]⟩, ⟨2, ![1,1,0,0,1]⟩, ⟨2, ![1,1,1,0,0]⟩,
    ⟨1, ![1,1,1,0,1]⟩, ⟨-2, ![1,1,1,1,1]⟩, ⟨2, ![1,2,0,0,0]⟩, ⟨-1, ![1,2,0,1,0]⟩,
    ⟨1, ![1,2,0,1,1]⟩, ⟨1, ![1,2,1,0,0]⟩, ⟨-1, ![1,2,1,1,0]⟩, ⟨1, ![2,0,0,0,0]⟩,
    ⟨1, ![2,0,0,0,1]⟩, ⟨1, ![2,0,1,1,0]⟩, ⟨1, ![2,0,1,1,1]⟩, ⟨2, ![2,1,0,0,0]⟩,
    ⟨1, ![2,1,0,0,1]⟩, ⟨-1, ![2,1,0,1,0]⟩, ⟨-1, ![2,1,0,1,1]⟩, ⟨1, ![2,1,1,1,0]⟩,
    ⟨1, ![2,2,0,0,0]⟩, ⟨-1, ![2,2,0,1,0]⟩] : List (Term 5))

private theorem fiveAxes : ∀ i, FiveSectionData.axes 71 i = (![3, 4, 7, 9, 12] : Fin 5 → Fin 13) i := by
  decide +kernel

private theorem fivePowers (a b c d f : ℕ) :
    let p : Fin 5 → ℕ :=
      Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons f (Fin.elim0 : Fin 0 → ℕ)))))
    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d ∧ p 4 = f := ⟨rfl,rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem fiveSignedPositive : PositiveOnBudget (FiveSectionData.axes 71) fiveSignedFactor := by
  intro U x hx hc
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let f := x 4
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have hcc : 0 ≤ c := hx 2
  have hd : 0 ≤ d := hx 3
  have hf : 0 ≤ f := hx 4
  simp only [Fin.sum_univ_five, fiveAxes] at hc
  change a * ordinaryCost (weight U) 3 + b * ordinaryCost (weight U) 4 +
    c * ordinaryCost (weight U) 7 + d * ordinaryCost (weight U) 9 +
    f * ordinaryCost (weight U) 12 < -expectation (weight U) exceptional at hc
  have ht := crossed_cost U ha hb hd (by
    linarith only [hc, mul_nonneg hcc (ordinaryCost_nonneg U 7), mul_nonneg hf (ordinaryCost_nonneg U 12)])
  let K := (1 + a) * (1 + b)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hv : value x fiveSignedFactor =
      (K + (1 + b) * c + (1 + a) * f) * ((1 + a) * (1 + b) + d - a * b * d) +
      K * (d * (a * c + b * f) + c * f) + c * d * f * (a - b)^2 := by
    conv_lhs =>
      arg 2
      cbv
    norm_num [value, Fin.prod_univ_five, fivePowers, K, a, b, c, d, f]
    ring
  rw [SectionBudget.evaluate, eval₂_polynomial, hv]
  positivity

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem five71 : PositiveOnBudget (FiveSectionData.axes 71) (FiveSectionData.terms 71) := by
  apply SectionFactorBudget.positive_product _ _ [fivePositiveFactor, fiveSignedFactor] (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · intro _ x hx _
    exact SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx
  · exact fiveSignedPositive

end OMA.MDO4.PrincipalClosedDonors
