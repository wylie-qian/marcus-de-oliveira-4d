import MDO4.FiveChamberCosts
import MDO4.FiveSectionData
import MDO4.FourAxisFactors
import MDO4.PrincipalSectionPositivity

/-! Five-axis positivity with three principal blocks and two crossed pairs. -/

namespace OMA.MDO4.FiveGraphPrincipal

open scoped BigOperators Matrix
open SpectralOrbit (Unitary4 threePrincipalCrossedFactor three_principal_crossed_pos)
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open BudgetSymmetry (stabilizerUnitary ordinaryCost_stabilizer exceptional_stabilizer)
open SectionPolynomial (value polynomial)
open FiveSectionData (terms axes)

private theorem powers_at_literal (a b c d e : ℕ) :
    let p : Fin 5 → ℕ :=
      Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons e (Fin.elim0 : Fin 0 → ℕ)))))
    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d ∧ p 4 = e :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 24000 in
private theorem value_row3 (x : Fin 5 → ℝ) :
    value x (terms 3) = (1+x 0)*(1+x 1)*(1+x 3)*(1+x 4) *
      threePrincipalCrossedFactor (x 0+x 1) (x 0*x 1) (x 2) (x 3) (x 4) := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal, threePrincipalCrossedFactor]
  ring

private theorem face_pos (U : Unitary4) {a c d e : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (hcost : c*ordinaryCost (weight U) 0+a*ordinaryCost (weight U) 1+
      d*ordinaryCost (weight U) 9+e*ordinaryCost (weight U) 10 <
      -expectation (weight U) exceptional) :
    0 < threePrincipalCrossedFactor a 0 c d e := by
  let x : Fin 4 → ℝ := ![c,a,d,e]
  have hx (i : Fin 4) : 0 ≤ x i := by
    fin_cases i
    · exact hc
    · exact ha
    · exact hd
    · exact he
  have hp := FourAxisFactors.factoredPolynomial_pos U 3 x hx (by
    rw [Fin.sum_univ_four]
    exact hcost)
  change 0 < FourAxisFactors.factoredPolynomial 3 c a d e at hp
  have hid : FourAxisFactors.factoredPolynomial 3 c a d e =
      (1+a)*(1+d)*(1+e)*threePrincipalCrossedFactor a 0 c d e := by
    unfold_four_axis_factors
    unfold threePrincipalCrossedFactor
    ring_nf
    simp
  rw [hid] at hp
  exact (mul_pos_iff_of_pos_left (show 0 < (1+a)*(1+d)*(1+e) by positivity)).1 hp

private theorem axes_row3 : ∀ i : Fin 5, axes 3 i = (![0, 1, 2, 7, 8] : Fin 5 → Fin 13) i := by
  decide +kernel

/-- The five-axis row with three principal and two crossed coefficients
is strictly positive under the actual unitary budget. -/
theorem evaluate_pos (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i * ordinaryCost (weight U) (axes 3 i)) <
      -expectation (weight U) exceptional) :
    0 < SectionBudget.evaluate x (polynomial (terms 3)) := by
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let e := x 4
  let m := ordinaryCost (weight U)
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have hc : 0 ≤ c := hx 2
  have hd : 0 ≤ d := hx 3
  have he : 0 ≤ e := hx 4
  have h₁ : a*(b+c) < 1 := sub_pos.mp (by
    simpa only [Finset.sum_pair (by decide : (1 : Fin 5) ≠ 2)] using
      PrincipalSectionPositivity.unitary_slack_pos U (axes 3) 0 {1,2}
        (by decide) (by decide) (by decide) x hx hcost)
  have h₂ : b*(a+c) < 1 := sub_pos.mp (by
    simpa only [Finset.sum_pair (by decide : (0 : Fin 5) ≠ 2)] using
      PrincipalSectionPositivity.unitary_slack_pos U (axes 3) 1 {0,2}
        (by decide) (by decide) (by decide) x hx hcost)
  have h₃ : c*(a+b) < 1 := sub_pos.mp (by
    simpa only [Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1)] using
      PrincipalSectionPositivity.unitary_slack_pos U (axes 3) 2 {0,1}
        (by decide) (by decide) (by decide) x hx hcost)
  simp only [Fin.sum_univ_five, axes_row3] at hcost
  change a*m 0+b*m 1+c*m 2+d*m 7+e*m 8 < -expectation (weight U) exceptional at hcost
  have hface : 0 < threePrincipalCrossedFactor (a+b) 0 c d e := by
    rcases le_total (m 0) (m 1) with hm | hm
    · apply face_pos (stabilizerUnitary 4 U) (add_nonneg ha hb) hc hd he
      simp only [ordinaryCost_stabilizer, exceptional_stabilizer]
      change c*m 2+(a+b)*m 0+d*m 7+e*m 8 < -expectation (weight U) exceptional
      nlinarith only [hcost, mul_le_mul_of_nonneg_left hm hb]
    · apply face_pos (stabilizerUnitary 5 U) (add_nonneg ha hb) hc hd he
      simp only [ordinaryCost_stabilizer, exceptional_stabilizer]
      change c*m 2+(a+b)*m 1+d*m 7+e*m 8 < -expectation (weight U) exceptional
      nlinarith only [hcost, mul_le_mul_of_nonneg_left hm ha]
  have hpair : 0 < FiveChamberCosts.crossed c d e := by
    apply FiveChamberCosts.dff_pos (stabilizerUnitary 4 U) hc hd he
    simp only [ordinaryCost_stabilizer, exceptional_stabilizer]
    change c*m 2+d*m 7+e*m 8 < -expectation (weight U) exceptional
    linarith only [hcost, mul_nonneg ha (BlockGapCoordinates.ordinaryCost_nonneg U 0),
      mul_nonneg hb (BlockGapCoordinates.ordinaryCost_nonneg U 1)]
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, value_row3]
  exact mul_pos (show 0 < (1+a)*(1+b)*(1+d)*(1+e) by positivity)
    (three_principal_crossed_pos ha hb hc hd he h₁ h₂ h₃ hface hpair)

end OMA.MDO4.FiveGraphPrincipal
