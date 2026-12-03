import MDO4.FourAxisFactors
import MDO4.FourSectionData
import MDO4.PrincipalSectionPositivity
import MDO4.FiveChamberCosts
import MDO4.SectionFactorBudget
import MDO4.TripleSectionData

/-! Direct instances of the low-dimensional signs used by the four sparse sections. -/
namespace OMA.MDO4.SparseSpecialFour

open scoped BigOperators Matrix
open SpectralOrbit (Unitary4 principal_star_budget)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open CanonicalMatrixBudget (canonicalObstruction unitary_principal_product)
open FourAxisFactors (axes signedFactor factoredPolynomial)
open SectionFactorBudget (PositiveOnBudget)
open SectionPolynomial (value)

private noncomputable abbrev cost (U : Unitary4) := ordinaryCost (weight U)
private noncomputable abbrev threshold (U : Unitary4) := -expectation (weight U) exceptional

section Formulas
variable {R : Type*} [CommRing R]

private def principalSingletonPair (a b c : R) : R := a^2*c+(1+a)*(1+b+c)-a*b*c

private def principalTwoPairs (a c d : R) : R :=
  (a^2+a+1)*(c+d)+1+a+(1+a-2*a^2)*c*d

private def twoSingletonsPair (b c d : R) : R := (1+b)*(1+c)+d-b*c*d

private def shiftedSingletons (a b c d : R) : R :=
  let T := twoSingletonsPair b c d
  ((1+b)*(1+c)+d)*twoSingletonsPair b (c+a) d +
    a*(c*T+d*(c*(b-c)+b+1+d*(1+(b-1)*c))+a*d*T)

private def singletonTwoPairs (a b c d : R) : R :=
  let u := 1+a-a*c
  let T := (a^2+a+1)*c+a+1
  let L := a*(a-1)*c*(c-1)+2*c+a^2+2*a+2
  (1+c)*principalTwoPairs a c d + b*((1+c)*u+T+d*L) + b^2*(1+d)*u

end Formulas

private theorem triple_principal_budget (U : Unitary4) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (h : a*cost U 0+b*cost U 1+c*cost U 2 < threshold U) :
    a*(b+c) < 1 ∧ b*(a+c) < 1 ∧ c*(a+b) < 1 := by
  let τ := canonicalObstruction (weight U)
  have hcost : a*cost U 0+b*cost U 1+c*cost U 2 < 2*τ := by
    dsimp only [τ, canonicalObstruction]
    linarith only [h]
  have hm (i : Fin 13) : 0 ≤ cost U i := ordinaryCost_nonneg U i
  have hτ : 0 < τ := by
    linarith only [hcost, mul_nonneg ha (hm 0), mul_nonneg hb (hm 1), mul_nonneg hc (hm 2)]
  have h01 : τ^2 ≤ cost U 0*cost U 1 := unitary_principal_product U 1 2 (by decide) (by decide) (by decide) hτ.le
  have h02 : τ^2 ≤ cost U 0*cost U 2 := unitary_principal_product U 1 3 (by decide) (by decide) (by decide) hτ.le
  have h12 : τ^2 ≤ cost U 1*cost U 2 := unitary_principal_product U 2 3 (by decide) (by decide) (by decide) hτ.le
  refine ⟨principal_star_budget hτ (hm 0) ha hb hc h01 h02 hcost, ?_, ?_⟩
  · exact principal_star_budget hτ (hm 1) hb ha hc (by simpa only [mul_comm] using h01) h12 (by linarith only [hcost])
  · exact principal_star_budget hτ (hm 2) hc ha hb (by simpa only [mul_comm] using h02)
      (by simpa only [mul_comm] using h12) (by linarith only [hcost])

private theorem pair_principal_budget (U : Unitary4) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a*cost U 0+b*cost U 1 < threshold U) : a*b < 1 := by
  have h' : a*cost U 0+b*cost U 1+0*cost U 2 < threshold U := by simpa using h
  simpa using (triple_principal_budget U ha hb (le_refl (0 : ℝ)) h').1

private theorem principalSingletonPair_pos (U : Unitary4) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a*cost U 0+b*cost U 3+c*cost U 9 < threshold U) : 0 < principalSingletonPair a b c := by
  have hp := FiveChamberCosts.dcf_nonneg U ha hb hc h
  change 0 ≤ b+c-a*b*c at hp
  unfold principalSingletonPair
  nlinarith only [hp, ha, mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg (sq_nonneg a) hc]

private theorem principalTwoPairs_pos (U : Unitary4) {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a*cost U 0+c*cost U 9+d*cost U 10 < threshold U) : 0 < principalTwoPairs a c d := by
  have hp := ThreeAxisPositivity.dff_factor_pos ha hc hd (FiveChamberCosts.dff_pos U ha hc hd h)
  unfold principalTwoPairs
  nlinarith only [hp]

private theorem twoSingletonsPair_pos (U : Unitary4) (r : Fin 24) {b c d : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : b*cost U (ContactOrbitData.axis r 3)+c*cost U (ContactOrbitData.axis r 4)+
      d*cost U (ContactOrbitData.axis r 9) < threshold U) : 0 < twoSingletonsPair b c d := by
  let V := BudgetSymmetry.stabilizerUnitary r U
  have hV : b*cost V 3+c*cost V 4+d*cost V 9 < threshold V := by
    simpa only [V, cost, threshold, BudgetSymmetry.ordinaryCost_stabilizer,
      BudgetSymmetry.exceptional_stabilizer] using h
  have hp := FiveChamberCosts.ccf_pos V hd hb hc (by linarith only [hV])
  unfold FiveChamberCosts.crossed at hp
  unfold twoSingletonsPair
  nlinarith only [hp]

private theorem singletonTwoPairs_pos {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hB : 0 < principalSingletonPair a b c)
    (hC : 0 < principalTwoPairs a c d) : 0 < singletonTwoPairs a b c d := by
  let T := (a^2+a+1)*c+a+1
  have hT : 0 < T := by dsimp only [T]; positivity
  have h : T*singletonTwoPairs a b c d =
      principalSingletonPair a b c*((1+c)*principalTwoPairs a c d+b*T*(1+d)) +
        b*a^2*c*d*(a*c-a-c-1)^2 := by
    simp only [T, singletonTwoPairs, principalSingletonPair, principalTwoPairs]
    ring
  have hp : 0 < T*singletonTwoPairs a b c d := by rw [h]; positivity
  exact (mul_pos_iff_of_pos_left hT).1 hp

private theorem shiftedSingletons_ordered_pos {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcb : c ≤ b) (hT : 0 < twoSingletonsPair b c d)
    (hT' : 0 < twoSingletonsPair b (c+a) d) : 0 < shiftedSingletons a b c d := by
  have hdiff := sub_nonneg.mpr hcb
  have hsmall : 0 ≤ 1+(b-1)*c := by
    by_cases h : 1 ≤ b
    · have hp : 0 ≤ b-1 := sub_nonneg.mpr h
      positivity
    · have hle : c ≤ 1 := hcb.trans (le_of_lt (lt_of_not_ge h))
      nlinarith only [hle, mul_nonneg hb hc]
  unfold shiftedSingletons
  positivity

private theorem shiftedSingletons_pos (U : Unitary4) {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcost : a*cost U 0+b*cost U 3+c*cost U 4+d*cost U 9 < threshold U) :
    0 < shiftedSingletons a b c d := by
  have h0 : b*cost U 3+c*cost U 4+d*cost U 9 < threshold U := by
    linarith only [hcost, mul_nonneg ha (ordinaryCost_nonneg U 0)]
  have hT := twoSingletonsPair_pos U 0 hb hc hd h0
  have hcost' : a*cost U 0+b*cost U 3+c*cost U 4+d*cost U 9 < 2*canonicalObstruction (weight U) := by
    dsimp only [canonicalObstruction]
    linarith only [hcost]
  obtain ⟨hleft, hright⟩ := CanonicalCrossedBudget.unitary_shifted_ccf U a b c d ha hb hc hd hcost'
  have hL : 0 < twoSingletonsPair b (c+a) d := by
    unfold twoSingletonsPair
    nlinarith only [hleft]
  have hR : 0 < twoSingletonsPair c (b+a) d := by
    unfold twoSingletonsPair
    nlinarith only [hright]
  rcases le_total c b with hcb | hbc
  · exact shiftedSingletons_ordered_pos ha hb hc hd hcb hT hL
  · rw [show shiftedSingletons a b c d = shiftedSingletons a c b d by simp only [shiftedSingletons, twoSingletonsPair]; ring]
    refine shiftedSingletons_ordered_pos ha hc hb hd hbc ?_ hR
    simpa only [twoSingletonsPair, mul_comm c b, mul_comm (1+c) (1+b)] using hT

private theorem signed6 (U : Unitary4) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i*cost U (axes 2 i)) < threshold U) :
    0 < signedFactor 2 (x 0) (x 1) (x 2) (x 3) := by
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have hc : 0 ≤ c := hx 2
  have hd : 0 ≤ d := hx 3
  have hm (i : Fin 13) : 0 ≤ cost U i := ordinaryCost_nonneg U i
  rw [Fin.sum_univ_four] at hcost
  change a*cost U (axes 2 0)+b*cost U (axes 2 1)+c*cost U (axes 2 2)+d*cost U (axes 2 3) < threshold U at hcost
  change 0 < signedFactor 2 a b c d
  change a*cost U 0+b*cost U 1+c*cost U 3+d*cost U 9 < threshold U at hcost
  have hab : 0 < 1-a*b := sub_pos.mpr (pair_principal_budget U ha hb
    (by linarith only [hcost, mul_nonneg hc (hm 3), mul_nonneg hd (hm 9)]))
  have hB := principalSingletonPair_pos U ha hc hd (by linarith only [hcost, mul_nonneg hb (hm 1)])
  have hv : 0 < 1+c-a*b := by linarith only [hab, hc]
  change 0 < b*(a^2*d+a*d+(1+a+d)*(1-a*b)) +
    (1+c-a*b)*(principalSingletonPair a c d+b*c*(1+a)) + b*(a^2*d*(1+a)+a*c+c*(1+d))
  positivity

theorem factored6 (U : Unitary4) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i*cost U (axes 2 i)) < threshold U) :
    0 < factoredPolynomial 2 (x 0) (x 1) (x 2) (x 3) :=
  mul_pos (FourAxisFactors.positiveFactor_pos 2 (hx 0) (hx 1) (hx 2) (hx 3))
    (signed6 U x hx hcost)

private theorem signed14 (U : Unitary4) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i*cost U (axes 4 i)) < threshold U) :
    0 < signedFactor 4 (x 0) (x 1) (x 2) (x 3) := by
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have hc : 0 ≤ c := hx 2
  have hd : 0 ≤ d := hx 3
  have hm (i : Fin 13) : 0 ≤ cost U i := ordinaryCost_nonneg U i
  rw [Fin.sum_univ_four] at hcost
  change a*cost U (axes 4 0)+b*cost U (axes 4 1)+c*cost U (axes 4 2)+d*cost U (axes 4 3) < threshold U at hcost
  change 0 < signedFactor 4 a b c d
  exact shiftedSingletons_pos U ha hb hc hd hcost

theorem factored14 (U : Unitary4) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i*cost U (axes 4 i)) < threshold U) :
    0 < factoredPolynomial 4 (x 0) (x 1) (x 2) (x 3) :=
  mul_pos (FourAxisFactors.positiveFactor_pos 4 (hx 0) (hx 1) (hx 2) (hx 3))
    (signed14 U x hx hcost)

private theorem signed28 (U : Unitary4) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i*cost U (axes 9 i)) < threshold U) :
    0 < signedFactor 9 (x 0) (x 1) (x 2) (x 3) := by
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have hc : 0 ≤ c := hx 2
  have hd : 0 ≤ d := hx 3
  have hm (i : Fin 13) : 0 ≤ cost U i := ordinaryCost_nonneg U i
  rw [Fin.sum_univ_four] at hcost
  change a*cost U (axes 9 0)+b*cost U (axes 9 1)+c*cost U (axes 9 2)+d*cost U (axes 9 3) < threshold U at hcost
  change 0 < signedFactor 9 a b c d
  change a*cost U 0+b*cost U 3+c*cost U 9+d*cost U 10 < threshold U at hcost
  exact singletonTwoPairs_pos ha hb hc hd
    (principalSingletonPair_pos U ha hb hc (by linarith only [hcost, mul_nonneg hd (hm 10)]))
    (principalTwoPairs_pos U ha hc hd (by linarith only [hcost, mul_nonneg hb (hm 3)]))

theorem factored28 (U : Unitary4) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i*cost U (axes 9 i)) < threshold U) :
    0 < factoredPolynomial 9 (x 0) (x 1) (x 2) (x 3) :=
  mul_pos (FourAxisFactors.positiveFactor_pos 9 (hx 0) (hx 1) (hx 2) (hx 3))
    (signed28 U x hx hcost)

private theorem signed37 (U : Unitary4) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i*cost U (axes 12 i)) < threshold U) :
    0 < signedFactor 12 (x 0) (x 1) (x 2) (x 3) := by
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have hc : 0 ≤ c := hx 2
  have hd : 0 ≤ d := hx 3
  have hm (i : Fin 13) : 0 ≤ cost U i := ordinaryCost_nonneg U i
  rw [Fin.sum_univ_four] at hcost
  change a*cost U (axes 12 0)+b*cost U (axes 12 1)+c*cost U (axes 12 2)+d*cost U (axes 12 3) < threshold U at hcost
  change 0 < signedFactor 12 a b c d
  change a*cost U 3+b*cost U 4+c*cost U 7+d*cost U 9 < threshold U at hcost
  have h : a*cost U 3+b*cost U 4+d*cost U 9 < threshold U := by linarith only [hcost, mul_nonneg hc (hm 7)]
  have hp := twoSingletonsPair_pos U 0 ha hb hd h
  change 0 < (1+a+c)*twoSingletonsPair a b d+a*(1+a)*c*d
  positivity

theorem factored37 (U : Unitary4) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i*cost U (axes 12 i)) < threshold U) :
    0 < factoredPolynomial 12 (x 0) (x 1) (x 2) (x 3) :=
  mul_pos (FourAxisFactors.positiveFactor_pos 12 (hx 0) (hx 1) (hx 2) (hx 3))
    (signed37 U x hx hcost)

private theorem powers_at_literal (a b c d : ℕ) :
    let p : Fin 4 → ℕ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.elim0 : Fin 0 → ℕ))))
    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row2 : PositiveOnBudget (FourSectionData.axes 2) (FourSectionData.terms 2) := by
  intro U x hx hc
  exact PrincipalSectionPositivity.evaluate_pos_of_check U (FourSectionData.axes 2) 0 [1] 2 _
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) x hx hc

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem rowValue6 (x : Fin 4 → ℝ) : value x (FourSectionData.terms 6) =
    factoredPolynomial 2 (x 0) (x 1) (x 2) (x 3) := by
  unfold_four_axis_factors
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_four, powers_at_literal]
  ring

theorem row6 : PositiveOnBudget (FourSectionData.axes 6) (FourSectionData.terms 6) := by
  intro U x hx hc
  have hAxes : FourSectionData.axes 6 = axes 2 := by
    apply Function.Embedding.ext
    decide +kernel
  rw [hAxes] at hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, rowValue6]
  exact factored6 U x hx hc

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem rowValue14 (x : Fin 4 → ℝ) : value x (FourSectionData.terms 14) =
    factoredPolynomial 4 (x 0) (x 1) (x 2) (x 3) := by
  unfold_four_axis_factors
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_four, powers_at_literal]
  ring

theorem row14 : PositiveOnBudget (FourSectionData.axes 14) (FourSectionData.terms 14) := by
  intro U x hx hc
  have hAxes : FourSectionData.axes 14 = axes 4 := by
    apply Function.Embedding.ext
    decide +kernel
  rw [hAxes] at hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, rowValue14]
  exact factored14 U x hx hc

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem rowValue28 (x : Fin 4 → ℝ) : value x (FourSectionData.terms 28) =
    factoredPolynomial 9 (x 0) (x 1) (x 2) (x 3) := by
  unfold_four_axis_factors
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_four, powers_at_literal]
  ring

theorem row28 : PositiveOnBudget (FourSectionData.axes 28) (FourSectionData.terms 28) := by
  intro U x hx hc
  have hAxes : FourSectionData.axes 28 = axes 9 := by
    apply Function.Embedding.ext
    decide +kernel
  rw [hAxes] at hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, rowValue28]
  exact factored28 U x hx hc

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem rowValue37 (x : Fin 4 → ℝ) : value x (FourSectionData.terms 37) =
    factoredPolynomial 12 (x 0) (x 1) (x 2) (x 3) := by
  unfold_four_axis_factors
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_four, powers_at_literal]
  ring

theorem row37 : PositiveOnBudget (FourSectionData.axes 37) (FourSectionData.terms 37) := by
  intro U x hx hc
  have hAxes : FourSectionData.axes 37 = axes 12 := by
    apply Function.Embedding.ext
    decide +kernel
  rw [hAxes] at hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, rowValue37]
  exact factored37 U x hx hc

private theorem powers_at_three (a b c : ℕ) :
    let p : Fin 3 → ℕ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.elim0 : Fin 0 → ℕ)))
    p 0 = a ∧ p 1 = b ∧ p 2 = c := ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
private theorem tripleValue3 (x : Fin 3 → ℝ) : value x (TripleSectionData.terms 3) = (1+(x 1))*(1+(x 2))*((x 0)*((x 0)+1)*(x 2)+((x 0)+(x 2)+1)*(1-(x 0)*(x 1))) := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_three, powers_at_three,
    principalSingletonPair, principalTwoPairs, twoSingletonsPair]
  ring

theorem triple3 : PositiveOnBudget (TripleSectionData.axes 3) (TripleSectionData.terms 3) := by
  intro U x hx hcost
  let a := x 0
  let b := x 1
  let c := x 2
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have hc : 0 ≤ c := hx 2
  rw [Fin.sum_univ_three] at hcost
  change a*cost U 0+b*cost U 1+c*cost U 9 < threshold U at hcost
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, tripleValue3]
  change 0 < (1+b)*(1+c)*(a*(a+1)*c+(a+c+1)*(1-a*b))
  have h := pair_principal_budget U ha hb (by
    linarith only [hcost, mul_nonneg hc (ordinaryCost_nonneg U 9)])
  have hu : 0 < 1-a*b := sub_pos.mpr h
  positivity

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
private theorem tripleValue8 (x : Fin 3 → ℝ) : value x (TripleSectionData.terms 8) = (1+(x 1))*(1+(x 1)+(x 2))*principalSingletonPair (x 0) (x 1) (x 2) := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_three, powers_at_three,
    principalSingletonPair, principalTwoPairs, twoSingletonsPair]
  ring

theorem triple8 : PositiveOnBudget (TripleSectionData.axes 8) (TripleSectionData.terms 8) := by
  intro U x hx hcost
  let a := x 0
  let b := x 1
  let c := x 2
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have hc : 0 ≤ c := hx 2
  rw [Fin.sum_univ_three] at hcost
  change a*cost U 0+b*cost U 3+c*cost U 9 < threshold U at hcost
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, tripleValue8]
  change 0 < (1+b)*(1+b+c)*principalSingletonPair a b c
  have h := principalSingletonPair_pos U ha hb hc hcost
  positivity

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
private theorem tripleValue13 (x : Fin 3 → ℝ) : value x (TripleSectionData.terms 13) = (1+(x 1))*(1+(x 2))*principalTwoPairs (x 0) (x 1) (x 2) := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_three, powers_at_three,
    principalSingletonPair, principalTwoPairs, twoSingletonsPair]
  ring

theorem triple13 : PositiveOnBudget (TripleSectionData.axes 13) (TripleSectionData.terms 13) := by
  intro U x hx hcost
  let a := x 0
  let b := x 1
  let c := x 2
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have hc : 0 ≤ c := hx 2
  rw [Fin.sum_univ_three] at hcost
  change a*cost U 0+b*cost U 9+c*cost U 10 < threshold U at hcost
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, tripleValue13]
  change 0 < (1+b)*(1+c)*principalTwoPairs a b c
  have h := principalTwoPairs_pos U ha hb hc hcost
  positivity

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
private theorem tripleValue15 (x : Fin 3 → ℝ) : value x (TripleSectionData.terms 15) = (1+(x 0))*(1+(x 1))*((x 0)*(x 1)+(x 0)+(x 1)+(x 2)+1)*twoSingletonsPair (x 0) (x 1) (x 2) := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_three, powers_at_three,
    principalSingletonPair, principalTwoPairs, twoSingletonsPair]
  ring

theorem triple15 : PositiveOnBudget (TripleSectionData.axes 15) (TripleSectionData.terms 15) := by
  intro U x hx hcost
  let a := x 0
  let b := x 1
  let c := x 2
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have hc : 0 ≤ c := hx 2
  rw [Fin.sum_univ_three] at hcost
  change a*cost U 3+b*cost U 4+c*cost U 9 < threshold U at hcost
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, tripleValue15]
  change 0 < (1+a)*(1+b)*(a*b+a+b+c+1)*twoSingletonsPair a b c
  have h := twoSingletonsPair_pos U 0 ha hb hc hcost
  positivity

end OMA.MDO4.SparseSpecialFour
