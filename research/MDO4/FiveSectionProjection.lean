import MDO4.FiveSectionData
import MDO4.FourAxisFactors
import MDO4.SectionBudget
import MDO4.ThreeAxisPositivity

/-! Exact five-axis polynomial positivity from projected unitary budgets. -/

namespace OMA.MDO4.FiveSectionProjection

open scoped BigOperators
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open SectionPolynomial (value polynomial)
open FiveSectionData (axes terms)

private def ccf {R : Type*} [CommRing R] (a b d : R) : R :=
  (1+a)*(1+b)+d*(1-a*b)

private theorem ccf_pos (U : Unitary4) {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hcost : a*ordinaryCost (weight U) 3 + b*ordinaryCost (weight U) 4 +
      d*ordinaryCost (weight U) 9 < -expectation (weight U) exceptional) :
    0 < ccf a b d := by
  have ht := ThreeAxisPositivity.mixedFactor_pos U 4 a b d ha hb hd hcost
  change 0 < a*b+a+b+d+1-a*b*d at ht
  unfold ccf
  nlinarith only [ht]

private theorem powers_at_literal (a b c d f : ℕ) :
    let p : Fin 5 → ℕ :=
      Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons f (Fin.elim0 : Fin 0 → ℕ)))))
    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d ∧ p 4 = f :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private def twoSingletons {R : Type*} [CommRing R] (a b c d f : R) : R :=
  let K := (1+a)*(1+b)
  let P := K+c*(1+b+d+f)+d*(1+f)+f*(1+a)
  let F := (K+(1+b)*c+(1+a)*f)*ccf a b d +
    K*(d*(a*c+b*f)+c*f)+c*d*f*(a-b)^2
  P * F

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 24000 in
private theorem value_row71 {R : Type*} [CommRing R] (x : Fin 5 → R) :
    value x (terms 71) = twoSingletons (x 0) (x 1) (x 2) (x 3) (x 4) := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal]
  simp only [twoSingletons, ccf]
  ring

private theorem twoSingletons_pos {a b c d f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hT : 0 < ccf a b d) : 0 < twoSingletons a b c d f := by
  dsimp only [twoSingletons]
  positivity

private theorem axes_row71 : ∀ i : Fin 5, axes 71 i = (![3, 4, 7, 9, 12] : Fin 5 → Fin 13) i := by
  decide +kernel

/-- The two-singleton and three-crossed-pair section is strictly positive
on the actual unitary budget. -/
theorem evaluate_pos_two_singletons (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i * ordinaryCost (weight U) (axes 71 i)) <
      -expectation (weight U) exceptional) :
    0 < SectionBudget.evaluate x (polynomial (terms 71)) := by
  let m := ordinaryCost (weight U)
  simp only [Fin.sum_univ_five, axes_row71] at hcost
  change x 0*m 3+x 1*m 4+x 2*m 7+x 3*m 9+x 4*m 12 <
    -expectation (weight U) exceptional at hcost
  have hcf : x 0*m 3+x 1*m 4+x 3*m 9 < -expectation (weight U) exceptional := by
    linarith only [hcost, mul_nonneg (hx 2) (ordinaryCost_nonneg U 7),
      mul_nonneg (hx 4) (ordinaryCost_nonneg U 12)]
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, value_row71]
  exact twoSingletons_pos (hx 0) (hx 1) (hx 2) (hx 3) (hx 4)
    (ccf_pos U (hx 0) (hx 1) (hx 3) hcf)

private def principalCoefficient {R : Type*} [CommRing R] (u v p f : R) : R :=
  (p+2-u-v)*f^2 + (p*(4-2*u-v)+v*(2-u-v)+2)*f + (u+v)*(1+v+p)

private def twoPrincipals {R : Type*} [CommRing R] (a b c d f : R) : R :=
  let r := a*b
  let u := 1-r
  let v := c+d
  let p := c*d
  let K := 1+v+p
  let W := K+f
  let T := ccf c d f
  K*(W*(T+r*(v-r))+a*principalCoefficient u v p f+a^2*f*T) + b*(p+v+u)*W^2

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 24000 in
private theorem value_row7 {R : Type*} [CommRing R] (x : Fin 5 → R) :
    value x (terms 7) = twoPrincipals (x 0) (x 1) (x 2) (x 3) (x 4) := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal]
  simp only [twoPrincipals, principalCoefficient, ccf]
  ring

private theorem twoPrincipals_face (a c d f : ℝ) :
    twoPrincipals a 0 c d f = FourAxisFactors.factoredPolynomial 4 a c d f := by
  unfold_four_axis_factors
  simp only [twoPrincipals, principalCoefficient, ccf]
  ring

private theorem twoPrincipals_pos {a b c d f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hu : 0 < 1-a*b) (hT : 0 < ccf c d f)
    (hscaled : 0 < ccf (c/(1-a*b)) (d/(1-a*b)) (f/(1-a*b)))
    (hface : 0 < twoPrincipals a 0 c d f) : 0 < twoPrincipals a b c d f := by
  let r := a*b
  let u := 1-r
  let v := c+d
  let p := c*d
  let K := 1+v+p
  let W := K+f
  let T := ccf c d f
  let L := T+r*(v-r)
  let Xi := f*(2*p+v+f)-K
  have hr : 0 ≤ r := mul_nonneg ha hb
  have hu' : 0 < u := hu
  have hrel : u+r=1 := by dsimp [u]; ring
  have hu1 : u ≤ 1 := by linarith only [hr, hrel]
  have hv : 0 ≤ v := add_nonneg hc hd
  have hp : 0 ≤ p := mul_nonneg hc hd
  have hK : 0 < K := by dsimp only [K]; positivity
  have hW : 0 < W := add_pos_of_pos_of_nonneg hK hf
  have hLid : L-u^3*ccf (c/u) (d/u) (f/u) =
      (1-u)*p+(2-u-u^2)*(v+u)+(1-u^2)*f := by
    dsimp only [L, T, ccf, p, v]
    rw [show r = 1-u by linarith only [hrel]]
    field_simp [hu'.ne']
    ring
  have hu2 : 0 ≤ 1-u^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu1) (show 0 ≤ 1+u by positivity)]
  have hrema : 0 ≤ (1-u)*p+(2-u-u^2)*(v+u)+(1-u^2)*f := by
    have hA : 0 ≤ 1-u := sub_nonneg.mpr hu1
    have hB : 0 ≤ 2-u-u^2 := by linarith only [hA,hu2]
    positivity
  have hL : 0 < L := by
    have h : 0 < ccf (c/u) (d/u) (f/u) := hscaled
    linarith only [hLid, hrema, mul_pos (pow_pos hu' 3) h]
  have hpos_of_G (hG : 0 ≤ principalCoefficient u v p f) : 0 < twoPrincipals a b c d f := by
    change 0 < K*(W*L+a*principalCoefficient u v p f+a^2*f*T) + b*(p+v+u)*W^2
    have hT' : 0 < T := hT
    positivity
  by_cases hXi : Xi ≤ 0
  · apply hpos_of_G
    have hid : principalCoefficient u v p f + v*Xi =
        (p+2-u)*f^2+(p*(4-2*u+v)+v*(2-u)+2)*f+u*K := by
      dsimp only [principalCoefficient, Xi, K]
      ring
    have hrhs : 0 ≤ (p+2-u)*f^2+(p*(4-2*u+v)+v*(2-u)+2)*f+u*K := by
      have hp1 : 0 ≤ p+2-u := by linarith only [hp,hu1]
      have hp2 : 0 ≤ 4-2*u+v := by linarith only [hv,hu1]
      have hp3 : 0 ≤ 2-u := by linarith only [hu1]
      positivity
    nlinarith only [hid, hrhs, mul_nonpos_of_nonneg_of_nonpos hv hXi]
  by_cases hvr : v ≤ r
  · apply hpos_of_G
    have hc1 : 0 ≤ 2-u-v := by linarith only [hrel,hvr]
    have hc2 : 0 ≤ p+2-u-v := by linarith only [hc1,hp]
    have hc3 : 0 ≤ 4-2*u-v := by linarith only [hc1,hu1]
    have hk' : 0 < 1+v+p := hK
    unfold principalCoefficient
    positivity
  have hdiff : twoPrincipals a b c d f - twoPrincipals a 0 c d f =
      K*(W*(r*(v-r))+a*(r*Xi))+b*(p+v+u)*W^2 := by
    dsimp only [twoPrincipals, principalCoefficient, ccf, Xi, K, W, r, u, v, p]
    ring
  have hdiff₀ : 0 ≤ twoPrincipals a b c d f - twoPrincipals a 0 c d f := by
    have hvr₀ : 0 ≤ v-r := sub_nonneg.mpr (lt_of_not_ge hvr).le
    have hXi₀ : 0 ≤ Xi := (lt_of_not_ge hXi).le
    rw [hdiff]
    positivity
  linarith only [hface, hdiff₀]

private theorem axes_row7 : ∀ i : Fin 5, axes 7 i = (![0, 1, 3, 4, 9] : Fin 5 → Fin 13) i := by
  decide +kernel

/-- Removing the second principal axis pays for uniform compression of the
remaining nonprincipal costs by the principal slack. -/
theorem compress_principal_pair (U : Unitary4) {a b E : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hE : 0 ≤ E)
    (hcost : a*ordinaryCost (weight U) 0+b*ordinaryCost (weight U) 1+E <
      -expectation (weight U) exceptional) :
    0 < 1-a*b ∧ a*ordinaryCost (weight U) 0+E/(1-a*b) <
      -expectation (weight U) exceptional := by
  let m := ordinaryCost (weight U)
  let τ := CanonicalMatrixBudget.canonicalObstruction (weight U)
  have hm (i : Fin 13) : 0 ≤ m i := ordinaryCost_nonneg U i
  have hsum : a*m 0+b*m 1+E < 2*τ := by
    dsimp only [τ, CanonicalMatrixBudget.canonicalObstruction]
    linarith only [hcost]
  have hτ : 0 < τ := by
    linarith only [hsum, mul_nonneg ha (hm 0), mul_nonneg hb (hm 1), hE]
  have hAB : τ^2 ≤ m 0*m 1 :=
    CanonicalMatrixBudget.unitary_principal_product U 1 2 (by decide) (by decide) (by decide) hτ.le
  have hA : 0 < m 0 := by
    rcases (hm 0).eq_or_lt with hz | hp
    · rw [← hz, zero_mul] at hAB
      nlinarith only [hAB, sq_pos_of_pos hτ]
    · exact hp
  have hcomp : 0 < 1-a*b ∧ a*m 0+E/(1-a*b) < 2*τ := by
    simpa using SpectralOrbit.compress_principal_budget (c := 0) hτ hA ha hb (le_refl 0) hE
      hAB hAB (by simpa using hsum)
  refine ⟨hcomp.1, ?_⟩
  have h := hcomp.2
  dsimp only [τ, CanonicalMatrixBudget.canonicalObstruction] at h
  linarith only [h]

/-- Paying for the second principal block keeps the first coefficient fixed
and permits a uniform increase of all three remaining coefficients. -/
theorem evaluate_pos_two_principals_ccf (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i * ordinaryCost (weight U) (axes 7 i)) <
      -expectation (weight U) exceptional) :
    0 < SectionBudget.evaluate x (polynomial (terms 7)) := by
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let f := x 4
  let m := ordinaryCost (weight U)
  let E := c*m 3+d*m 4+f*m 9
  have hm (i : Fin 13) : 0 ≤ m i := ordinaryCost_nonneg U i
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have hc : 0 ≤ c := hx 2
  have hd : 0 ≤ d := hx 3
  have hf : 0 ≤ f := hx 4
  have hE : 0 ≤ E := add_nonneg (add_nonneg (mul_nonneg hc (hm 3)) (mul_nonneg hd (hm 4)))
    (mul_nonneg hf (hm 9))
  simp only [Fin.sum_univ_five, axes_row7] at hcost
  change a*m 0+b*m 1+c*m 3+d*m 4+f*m 9 < -expectation (weight U) exceptional at hcost
  have hsum : a*m 0+b*m 1+E < -expectation (weight U) exceptional := by
    dsimp only [E]
    linarith only [hcost]
  have haCost := mul_nonneg ha (hm 0)
  have hbCost := mul_nonneg hb (hm 1)
  have hcomp := compress_principal_pair U ha hb hE hsum
  let u := 1-a*b
  have hu : 0 < u := hcomp.1
  have hT : 0 < ccf c d f := ccf_pos U hc hd hf (by linarith only [hcost, haCost, hbCost])
  have hScaled : 0 < ccf (c/u) (d/u) (f/u) := by
    apply ccf_pos U (div_nonneg hc hu.le) (div_nonneg hd hu.le) (div_nonneg hf hu.le)
    have hval : c/u*m 3+d/u*m 4+f/u*m 9 = E/u := by dsimp only [E]; ring
    rw [hval]
    linarith only [hcomp.2, haCost]
  have hface : 0 < twoPrincipals a 0 c d f := by
    rw [twoPrincipals_face]
    let y : Fin 4 → ℝ := ![a,c,d,f]
    have hy : ∀ i, 0 ≤ y i := by
      intro i
      fin_cases i
      · exact ha
      · exact hc
      · exact hd
      · exact hf
    apply FourAxisFactors.factoredPolynomial_pos U 4 y hy
    rw [Fin.sum_univ_four]
    change a*m 0+c*m 3+d*m 4+f*m 9 < -expectation (weight U) exceptional
    linarith only [hcost,hbCost]
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, value_row7]
  exact twoPrincipals_pos ha hb hc hd hf hu hT hScaled hface

/-- Five-axis rows covered by the two explicit projected budgets. -/
def cases : Finset (Fin 73) := {7, 71}

/-- Both projected factors are strictly positive on the genuine unitary budget. -/
theorem evaluate_pos (U : Unitary4) (j : Fin 73) (hj : j ∈ cases)
    (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i * ordinaryCost (weight U) (axes j i)) <
      -expectation (weight U) exceptional) :
    0 < SectionBudget.evaluate x (polynomial (terms j)) := by
  simp only [cases, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact evaluate_pos_two_principals_ccf U x hx hcost
  · exact evaluate_pos_two_singletons U x hx hcost

end OMA.MDO4.FiveSectionProjection
