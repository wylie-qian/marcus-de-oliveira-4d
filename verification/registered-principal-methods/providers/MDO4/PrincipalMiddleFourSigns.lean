import MDO4.PrincipalMiddleOrder44
import MDO4.FourSectionData
import MDO4.SectionBudget
import MDO4.BudgetSymmetry
import MDO4.ThreeAxisPositivity

/-! The fourteen factored four-axis sections are positive on the strict unitary budget. -/

namespace OMA.MDO4.PrincipalMiddleFourSigns

open scoped BigOperators Matrix
open SpectralOrbit (Unitary4 principal_star_budget)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open CanonicalMatrixBudget (canonicalObstruction unitary_principal_product)
open ThreeAxisPositivity (mixedFactor mixedFactor_pos)

private def axisList : Fin 14 → Fin 4 → Fin 13 :=
  ![![0,1,2,3], ![0,1,2,7], ![0,1,3,9], ![0,1,9,10], ![0,3,4,9], ![0,3,5,9],
    ![0,3,5,11], ![0,3,7,9], ![0,3,8,9], ![0,3,9,10], ![0,7,9,10], ![3,4,5,8],
    ![3,4,7,9], ![3,4,9,10]]

private theorem axisList_injective : ∀ t, Function.Injective (axisList t) := by decide +kernel

/-- Four-axis cases in the order used by `HoldenFourAxes.py`. -/
def axes (t : Fin 14) : Fin 4 ↪ Fin 13 := ⟨axisList t, axisList_injective t⟩

section Formulas

variable {R : Type*} [CommRing R]

private def principalTriple (a b c : R) : R := 1-a*b-a*c-b*c+2*a*b*c

private def principalSingletonPair (a b c : R) : R := a^2*c+(1+a)*(1+b+c)-a*b*c

private def principalTwoPairs (a c d : R) : R :=
  (a^2+a+1)*(c+d)+1+a+(1+a-2*a^2)*c*d

private def twoSingletonsPair (b c d : R) : R := (1+b)*(1+c)+d-b*c*d

private def threePrincipalsSingleton (a b c d : R) : R :=
  let s := a+b+c
  let t := a*b+a*c+b*c
  let u := a*b*c
  (1+a)*(1+b)*(1+c)*(principalTriple a b c+d*(3-2*t+3*u)) +
    d^2*(s*(3-t+u)+3+2*t-t^2+3*u)+d^3*(1+s+t)

private def twoPrincipalsTwoPairs (a b c d : R) : R :=
  (1-a*b)*principalTwoPairs a c d + a*b*a*((1+a)*(c+d)-2*(a-1)*c*d)

private def shiftedSingletons (a b c d : R) : R :=
  let T := twoSingletonsPair b c d
  ((1+b)*(1+c)+d)*twoSingletonsPair b (c+a) d +
    a*(c*T+d*(c*(b-c)+b+1+d*(1+(b-1)*c))+a*d*T)

private def singletonTwoPairs (a b c d : R) : R :=
  let u := 1+a-a*c
  let T := (a^2+a+1)*c+a+1
  let L := a*(a-1)*c*(c-1)+2*c+a^2+2*a+2
  (1+c)*principalTwoPairs a c d + b*((1+c)*u+T+d*L) + b^2*(1+d)*u

/-- The sign-determining factor of each section. -/
def signedFactor (t : Fin 14) (a b c d : R) : R :=
  ![threePrincipalsSingleton a b c d,
    (1+c+d)*principalTriple a b c + c*d*(1+c)*(1-a*b),
    b*(a^2*d+a*d+(1+a+d)*(1-a*b)) +
      (1+c-a*b)*(principalSingletonPair a c d+b*c*(1+a)) +
      b*(a^2*d*(1+a)+a*c+c*(1+d)),
    twoPrincipalsTwoPairs a b c d,
    shiftedSingletons a b c d,
    principalSingletonPair a b d+c*(1+a)*(1+b+d),
    twoSingletonsPair b c d+a*((1+b)*(1+c)+d),
    (1+b)*principalSingletonPair a b d+c*((1+a+b)*(1+d)+a*b+d*((a-b)^2+a*b)),
    principalSingletonPair a b d,
    singletonTwoPairs a b c d,
    (let p := (1+c)*(1+d)
     p*((1+2*b)*principalTwoPairs a c d+b*a*c*d*(a+2)) +
       b^2*(p*((1+a)*p+2*a*c*d)+a^2*(c^2+c*d+d^2+c+d))),
    twoSingletonsPair b c d+a*((1+b)*(1+c)+d),
    (1+a+c)*twoSingletonsPair a b d+a*(1+a)*c*d,
    twoSingletonsPair a b c] t

/-- The other factor, positive on the nonnegative orthant. -/
def positiveFactor (t : Fin 14) (a b c d : R) : R :=
  ![1, (1+a)*(1+b)*(1+d), 1+c+d, (1+b)*(1+c)*(1+d), (1+b)*(1+c),
    (1+b)*(1+c)^2*(1+b+d), (1+b)*(1+c)*((1+b)*(1+c)+d), b+(1+c)*(1+d),
    (1+b)*(1+c)^2*(1+b+d), (1+b)*(1+d), 1, (1+a)^2*(1+b)*(1+c)*((1+b)*(1+c)+d),
    (1+b)*((1+a)*(1+b)+c*(1+b+d)+d), (1+a)*(1+b)*(1+d)^2*((1+a)*(1+b)+c)] t

/-- The checker writes its matching polynomial as four times this product. -/
def factoredPolynomial (t : Fin 14) (a b c d : R) : R :=
  positiveFactor t a b c d * signedFactor t a b c d

end Formulas

noncomputable section

private abbrev cost (U : Unitary4) := ordinaryCost (weight U)

private abbrev threshold (U : Unitary4) := -expectation (weight U) exceptional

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

private theorem principalTriple_pos (U : Unitary4) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a*cost U 0+b*cost U 1+c*cost U 2 < threshold U) : 0 < principalTriple a b c := by
  have hp : 0 < mixedFactor 0 a b c := mixedFactor_pos U 0 a b c ha hb hc h
  change 0 < 2*a*b*c-a*b-a*c-b*c+1 at hp
  unfold principalTriple
  linarith only [hp]

private theorem principalSingletonPair_pos (U : Unitary4) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a*cost U 0+b*cost U 3+c*cost U 9 < threshold U) : 0 < principalSingletonPair a b c := by
  have hp : 0 < mixedFactor 5 a b c := mixedFactor_pos U 5 a b c ha hb hc h
  change 0 < a*a*c-a*b*c+a*b+a*c+a+b+c+1 at hp
  unfold principalSingletonPair
  nlinarith only [hp]

private theorem principalTwoPairs_pos (U : Unitary4) {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a*cost U 0+c*cost U 9+d*cost U 10 < threshold U) : 0 < principalTwoPairs a c d := by
  have hp : 0 < mixedFactor 6 a c d := mixedFactor_pos U 6 a c d ha hc hd h
  change 0 < (a*a+a+1)*(c+d)+a+1-(2*a*a-a-1)*c*d at hp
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
  have hp : 0 < mixedFactor 4 b c d := mixedFactor_pos V 4 b c d hb hc hd hV
  change 0 < b*c+b+c+d+1-b*c*d at hp
  unfold twoSingletonsPair
  nlinarith only [hp]

private theorem threePrincipalsSingleton_pos {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hA : 0 < principalTriple a b c)
    (hstar₁ : a*(b+c) < 1) (hstar₂ : b*(a+c) < 1) (hstar₃ : c*(a+b) < 1) :
    0 < threePrincipalsSingleton a b c d := by
  let s := a+b+c
  let t := a*b+a*c+b*c
  let u := a*b*c
  have ht : t < 3/2 := by dsimp only [t]; nlinarith only [hstar₁, hstar₂, hstar₃]
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have ht₀ : 0 ≤ t := by dsimp only [t]; positivity
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have h₁ : 0 < 3-2*t+3*u := by linarith only [ht, hu]
  have h₂ : 0 ≤ s*(3-t+u)+3+2*t-t^2+3*u := by
    have h₀ : 0 ≤ 3-t := by linarith only [ht]
    nlinarith only [mul_nonneg hs (add_nonneg h₀ hu), mul_nonneg h₀ (show 0 ≤ 1+t by positivity), hu]
  change 0 < (1+a)*(1+b)*(1+c)*(principalTriple a b c+d*(3-2*t+3*u)) +
    d^2*(s*(3-t+u)+3+2*t-t^2+3*u)+d^3*(1+s+t)
  positivity

private theorem twoPrincipalsTwoPairs_pos {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hab : a*b < 1) (hC : 0 < principalTwoPairs a c d) :
    0 < twoPrincipalsTwoPairs a b c d := by
  let s := c+d
  let L := (1+a)*s-2*(a-1)*c*d
  have hs : 0 ≤ s := add_nonneg hc hd
  have hL : 0 ≤ L := by
    by_cases h₁ : a ≤ 1
    · dsimp only [L]
      have h₂ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) (mul_nonneg hc hd)
      nlinarith only [mul_nonneg (show 0 ≤ 1+a by positivity) hs, h₂]
    · have h₁' : 0 < a-1 := sub_pos.mpr (lt_of_not_ge h₁)
      by_contra! hneg
      have hsmall : 2*(1+a)-(a-1)*s < 0 := by
        by_contra! hnonneg
        dsimp only [s, L] at hnonneg hneg
        nlinarith only [hneg, mul_nonneg (add_nonneg hc hd) hnonneg, mul_nonneg h₁'.le (sq_nonneg (c-d))]
      have hprod := mul_neg_of_pos_of_neg (show 0 < 2*a+1 by positivity) hneg
      dsimp only [s, L] at hprod hsmall
      unfold principalTwoPairs at hC
      nlinarith only [hprod, hsmall, hC]
  have hab' := sub_pos.mpr hab
  change 0 < (1-a*b)*principalTwoPairs a c d + a*b*a*L
  positivity

/-- The quadratic singleton coefficient is controlled by a denominator-free identity with the
two three-axis factors. It also covers zero linear coefficient of the endpoint. -/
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

theorem positiveFactor_pos (t : Fin 14) {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : 0 < positiveFactor t a b c d := by
  fin_cases t <;> simp [positiveFactor] <;> positivity

open SectionPolynomial (value)
open SectionFactorBudget (PositiveOnBudget)

private theorem powers_literal (a b c d : ℕ) :
    let p : Fin 4 → ℕ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.elim0 : Fin 0 → ℕ))))
    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d := ⟨rfl,rfl,rfl,rfl⟩

private theorem signed14_pos (U : Unitary4) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ j, x j*cost U (axes 4 j)) < threshold U) :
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

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem value14 (x : Fin 4 → ℝ) :
    value x (FourSectionData.terms 14) = factoredPolynomial 4 (x 0) (x 1) (x 2) (x 3) := by
  simp [factoredPolynomial, positiveFactor, signedFactor,
    threePrincipalsSingleton, twoPrincipalsTwoPairs, shiftedSingletons, singletonTwoPairs,
    principalTriple, principalSingletonPair, principalTwoPairs, twoSingletonsPair]
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_four, powers_literal]
  ring

theorem row14_pos : PositiveOnBudget (FourSectionData.axes 14) (FourSectionData.terms 14) := by
  intro U x hx hc
  have h : (∑ j, x j*cost U (axes 4 j)) < threshold U := hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, value14]
  exact mul_pos (positiveFactor_pos 4 (hx 0) (hx 1) (hx 2) (hx 3)) (signed14_pos U x hx h)

theorem row17_pos : PositiveOnBudget (FourSectionData.axes 17) (FourSectionData.terms 17) :=
  PrincipalMiddleFactorSigns.row17_pos

private theorem signed18_pos (U : Unitary4) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ j, x j*cost U (axes 6 j)) < threshold U) :
    0 < signedFactor 6 (x 0) (x 1) (x 2) (x 3) := by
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
  change a*cost U (axes 6 0)+b*cost U (axes 6 1)+c*cost U (axes 6 2)+d*cost U (axes 6 3) < threshold U at hcost
  change 0 < signedFactor 6 a b c d
  change a*cost U 0+b*cost U 3+c*cost U 5+d*cost U 11 < threshold U at hcost
  have h : b*cost U 3+c*cost U 5+d*cost U 11 < threshold U := by linarith only [hcost, mul_nonneg ha (hm 0)]
  have hp := twoSingletonsPair_pos U 2 hb hc hd h
  change 0 < twoSingletonsPair b c d+a*((1+b)*(1+c)+d)
  positivity

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem value18 (x : Fin 4 → ℝ) :
    value x (FourSectionData.terms 18) = factoredPolynomial 6 (x 0) (x 1) (x 2) (x 3) := by
  simp [factoredPolynomial, positiveFactor, signedFactor,
    threePrincipalsSingleton, twoPrincipalsTwoPairs, shiftedSingletons, singletonTwoPairs,
    principalTriple, principalSingletonPair, principalTwoPairs, twoSingletonsPair]
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_four, powers_literal]
  ring

theorem row18_pos : PositiveOnBudget (FourSectionData.axes 18) (FourSectionData.terms 18) := by
  intro U x hx hc
  have h : (∑ j, x j*cost U (axes 6 j)) < threshold U := hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, value18]
  exact mul_pos (positiveFactor_pos 6 (hx 0) (hx 1) (hx 2) (hx 3)) (signed18_pos U x hx h)

private theorem signed21_pos (U : Unitary4) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ j, x j*cost U (axes 7 j)) < threshold U) :
    0 < signedFactor 7 (x 0) (x 1) (x 2) (x 3) := by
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
  change a*cost U (axes 7 0)+b*cost U (axes 7 1)+c*cost U (axes 7 2)+d*cost U (axes 7 3) < threshold U at hcost
  change 0 < signedFactor 7 a b c d
  change a*cost U 0+b*cost U 3+c*cost U 7+d*cost U 9 < threshold U at hcost
  have hp := principalSingletonPair_pos U ha hb hd (by linarith only [hcost, mul_nonneg hc (hm 7)])
  change 0 < (1+b)*principalSingletonPair a b d+c*((1+a+b)*(1+d)+a*b+d*((a-b)^2+a*b))
  positivity

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem value21 (x : Fin 4 → ℝ) :
    value x (FourSectionData.terms 21) = factoredPolynomial 7 (x 0) (x 1) (x 2) (x 3) := by
  simp [factoredPolynomial, positiveFactor, signedFactor,
    threePrincipalsSingleton, twoPrincipalsTwoPairs, shiftedSingletons, singletonTwoPairs,
    principalTriple, principalSingletonPair, principalTwoPairs, twoSingletonsPair]
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_four, powers_literal]
  ring

theorem row21_pos : PositiveOnBudget (FourSectionData.axes 21) (FourSectionData.terms 21) := by
  intro U x hx hc
  have h : (∑ j, x j*cost U (axes 7 j)) < threshold U := hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, value21]
  exact mul_pos (positiveFactor_pos 7 (hx 0) (hx 1) (hx 2) (hx 3)) (signed21_pos U x hx h)

private theorem signed25_pos (U : Unitary4) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ j, x j*cost U (axes 8 j)) < threshold U) :
    0 < signedFactor 8 (x 0) (x 1) (x 2) (x 3) := by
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
  change a*cost U (axes 8 0)+b*cost U (axes 8 1)+c*cost U (axes 8 2)+d*cost U (axes 8 3) < threshold U at hcost
  change 0 < signedFactor 8 a b c d
  change a*cost U 0+b*cost U 3+c*cost U 8+d*cost U 9 < threshold U at hcost
  exact principalSingletonPair_pos U ha hb hd (by linarith only [hcost, mul_nonneg hc (hm 8)])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem value25 (x : Fin 4 → ℝ) :
    value x (FourSectionData.terms 25) = factoredPolynomial 8 (x 0) (x 1) (x 2) (x 3) := by
  simp [factoredPolynomial, positiveFactor, signedFactor,
    threePrincipalsSingleton, twoPrincipalsTwoPairs, shiftedSingletons, singletonTwoPairs,
    principalTriple, principalSingletonPair, principalTwoPairs, twoSingletonsPair]
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_four, powers_literal]
  ring

theorem row25_pos : PositiveOnBudget (FourSectionData.axes 25) (FourSectionData.terms 25) := by
  intro U x hx hc
  have h : (∑ j, x j*cost U (axes 8 j)) < threshold U := hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, value25]
  exact mul_pos (positiveFactor_pos 8 (hx 0) (hx 1) (hx 2) (hx 3)) (signed25_pos U x hx h)

private theorem signed28_pos (U : Unitary4) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ j, x j*cost U (axes 9 j)) < threshold U) :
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

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem value28 (x : Fin 4 → ℝ) :
    value x (FourSectionData.terms 28) = factoredPolynomial 9 (x 0) (x 1) (x 2) (x 3) := by
  simp [factoredPolynomial, positiveFactor, signedFactor,
    threePrincipalsSingleton, twoPrincipalsTwoPairs, shiftedSingletons, singletonTwoPairs,
    principalTriple, principalSingletonPair, principalTwoPairs, twoSingletonsPair]
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_four, powers_literal]
  ring

theorem row28_pos : PositiveOnBudget (FourSectionData.axes 28) (FourSectionData.terms 28) := by
  intro U x hx hc
  have h : (∑ j, x j*cost U (axes 9 j)) < threshold U := hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, value28]
  exact mul_pos (positiveFactor_pos 9 (hx 0) (hx 1) (hx 2) (hx 3)) (signed28_pos U x hx h)

private theorem signed36_pos (U : Unitary4) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ j, x j*cost U (axes 11 j)) < threshold U) :
    0 < signedFactor 11 (x 0) (x 1) (x 2) (x 3) := by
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
  change a*cost U (axes 11 0)+b*cost U (axes 11 1)+c*cost U (axes 11 2)+d*cost U (axes 11 3) < threshold U at hcost
  change 0 < signedFactor 11 a b c d
  change a*cost U 3+b*cost U 4+c*cost U 5+d*cost U 8 < threshold U at hcost
  have h : b*cost U 4+c*cost U 5+d*cost U 8 < threshold U := by linarith only [hcost, mul_nonneg ha (hm 3)]
  have hp := twoSingletonsPair_pos U 8 hb hc hd h
  change 0 < twoSingletonsPair b c d+a*((1+b)*(1+c)+d)
  positivity

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem value36 (x : Fin 4 → ℝ) :
    value x (FourSectionData.terms 36) = factoredPolynomial 11 (x 0) (x 1) (x 2) (x 3) := by
  simp [factoredPolynomial, positiveFactor, signedFactor,
    threePrincipalsSingleton, twoPrincipalsTwoPairs, shiftedSingletons, singletonTwoPairs,
    principalTriple, principalSingletonPair, principalTwoPairs, twoSingletonsPair]
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_four, powers_literal]
  ring

theorem row36_pos : PositiveOnBudget (FourSectionData.axes 36) (FourSectionData.terms 36) := by
  intro U x hx hc
  have h : (∑ j, x j*cost U (axes 11 j)) < threshold U := hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, value36]
  exact mul_pos (positiveFactor_pos 11 (hx 0) (hx 1) (hx 2) (hx 3)) (signed36_pos U x hx h)

theorem row37_pos : PositiveOnBudget (FourSectionData.axes 37) (FourSectionData.terms 37) :=
  PrincipalMiddleFactorSigns.row37_pos

end

end OMA.MDO4.PrincipalMiddleFourSigns
