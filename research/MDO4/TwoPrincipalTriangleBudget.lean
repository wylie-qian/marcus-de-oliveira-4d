import MDO4.TwoPrincipalTriangleCertificate
import MDO4.PrincipalSectionPositivity

/-! Both compressed DCF inequalities follow from the actual two-principal unitary budget. -/

namespace OMA.MDO4.TwoPrincipalTriangleBudget

open TwoPrincipalTriangleCertificate (axes swap swap_injective)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open CanonicalMatrixBudget (canonicalObstruction unitary_principal_product unitary_dcf_reciprocal)
open SpectralOrbit (Unitary4)
open scoped BigOperators

abbrev Budget (U : Unitary4) (x : Fin 6 → ℝ) : Prop :=
  (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional

def slack (x : Fin 6 → ℝ) : ℝ := 1-x 0*x 1

/-- After reserving the other principal block, both DCF triples see the same slack. -/
structure Caps (x : Fin 6 → ℝ) : Prop where
  slack_pos : 0 < slack x
  first : x 0 < slack x / x 2 + slack x / x 4
  second : x 1 < slack x / x 2 + slack x / x 5

private theorem first_cap (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (hc : Budget U x) :
    0 < slack x ∧ x 0 < slack x / x 2 + slack x / x 4 := by
  let m := ordinaryCost (weight U)
  let τ := canonicalObstruction (weight U)
  have hm (i : Fin 13) : 0 ≤ m i := ordinaryCost_nonneg U i
  have hAll : x 0*m 0+x 1*m 1+x 2*m 3+x 3*m 8+x 4*m 9+x 5*m 11 < 2*τ := by
    unfold Budget at hc
    rw [Fin.sum_univ_six] at hc
    change x 0*m 0+x 1*m 1+x 2*m 3+x 3*m 8+x 4*m 9+x 5*m 11 < _ at hc
    dsimp only [τ,canonicalObstruction]
    linarith only [hc]
  have ht : 0 < τ := by
    linarith only [hAll,mul_nonneg (hx 0).le (hm 0),mul_nonneg (hx 1).le (hm 1),
      mul_nonneg (hx 2).le (hm 3),mul_nonneg (hx 3).le (hm 8),mul_nonneg (hx 4).le (hm 9),mul_nonneg (hx 5).le (hm 11)]
  have hab : τ^2 ≤ m 0*m 1 := unitary_principal_product U 1 2 (by decide) (by decide) (by decide) ht.le
  have hmp : 0 < m 0 := pos_of_mul_pos_left ((sq_pos_of_pos ht).trans_le hab) (hm 1)
  have hCost : x 0*m 0+x 1*m 1+0*m 1+(x 2*m 3+x 4*m 9) < 2*τ := by
    linarith only [hAll,mul_nonneg (hx 3).le (hm 8),mul_nonneg (hx 5).le (hm 11)]
  obtain ⟨hu,hRest⟩ := SpectralOrbit.compress_principal_budget ht hmp (hx 0).le (hx 1).le (le_refl 0)
    (add_nonneg (mul_nonneg (hx 2).le (hm 3)) (mul_nonneg (hx 4).le (hm 9))) hab hab hCost
  have hslack : 0 < slack x := by simpa only [slack,add_zero] using hu
  have hRest' : x 0*m 0+(x 2/slack x)*m 3+(x 4/slack x)*m 9 < 2*τ := by
    simpa only [slack,add_zero,add_div,div_mul_eq_mul_div,add_assoc] using hRest
  have h := unitary_dcf_reciprocal U (x 0) (x 2/slack x) (x 4/slack x) (hx 0).le
    (div_pos (hx 2) hslack) (div_pos (hx 4) hslack) hRest'
  refine ⟨hslack,?_⟩
  simpa only [one_div,inv_div] using h

private theorem swap_axes : ∀ i : Fin 6, ContactOrbitData.axis 2 (axes i) = axes (swap i) := by decide +kernel

theorem swap_budget (U : Unitary4) (x : Fin 6 → ℝ) (hc : Budget U x) :
    Budget (BudgetSymmetry.stabilizerUnitary 2 U) (x ∘ swap) := by
  let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective swap
    ⟨swap_injective,Finite.surjective_of_injective swap_injective⟩
  unfold Budget at hc ⊢
  simp only [Function.comp_apply, BudgetSymmetry.ordinaryCost_stabilizer, BudgetSymmetry.exceptional_stabilizer, swap_axes]
  exact (Equiv.sum_comp e (fun i => x i * ordinaryCost (weight U) (axes i))).trans_lt hc

theorem caps (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (hc : Budget U x) : Caps x := by
  obtain ⟨hu,h₁⟩ := first_cap U x hx hc
  have h₂ := (first_cap (BudgetSymmetry.stabilizerUnitary 2 U) (x ∘ swap)
    (fun i => hx (swap i)) (swap_budget U x hc)).2
  have he : slack (x ∘ swap) = slack x := by
    change 1-x 1*x 0 = 1-x 0*x 1
    rw [mul_comm (x 1)]
  rw [he] at h₂
  exact ⟨hu,h₁,h₂⟩

end OMA.MDO4.TwoPrincipalTriangleBudget
