import MDO4.Row5Positivity
import MDO4.HarmonicPrincipalBudget
import MDO4.SectionEmbedding
import MDO4.SixKroneckerValue

/-! Apply the shared-singleton cubic decomposition to the actual unitary budget. -/
namespace OMA.MDO4.Row5Budget

open BlockGapCoordinates (ordinaryCost expectation exceptional)
open scoped BigOperators
open SpectralOrbit (Unitary4)
open Row5Positivity (PrincipalBounds)

private abbrev axes := SixSectionData.axes 5
private def leftStar : Fin 5 ↪ Fin 6 := ⟨![1,2,0,3,5],by decide +kernel⟩
private def rightStar : Fin 5 ↪ Fin 6 := ⟨![0,1,2,3,4],by decide +kernel⟩

private theorem harmonic_cost {a b c d f : ℝ} (hd : 0 < d) (hf : 0 < f)
    (h : a*(b+c+d*f/(d+f)) < 1) : 0 ≤ Row5Polynomial.cost a b c d f := by
  have hden := add_pos hd hf
  have heq : (b+c+d*f/(d+f))*(d+f) = (b+c)*(d+f)+d*f := by
    field_simp [hden.ne']
  have hh := mul_lt_mul_of_pos_right h hden
  rw [mul_assoc,heq] at hh
  unfold Row5Polynomial.cost Row5Polynomial.slack
  nlinarith only [hh]

/-- The shared-singleton section is positive under the strict unitary cost. -/
theorem evaluate_pos (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (SixSectionData.terms 5)) := by
  have hn (i : Fin 6) := (hx i).le
  have hA := PrincipalSectionPositivity.unitary_slack_pos U axes 0 {1,2}
    (by decide +kernel) (by decide +kernel) (by decide) x hn hc
  have hB := PrincipalSectionPositivity.unitary_slack_pos U axes 1 {0,2}
    (by decide +kernel) (by decide +kernel) (by decide) x hn hc
  have hC := PrincipalSectionPositivity.unitary_slack_pos U axes 2 {0,1}
    (by decide +kernel) (by decide +kernel) (by decide) x hn hc
  have hstars : PrincipalBounds (x 0) (x 1) (x 2) := by
    refine ⟨hx 0,hx 1,hx 2,?_,?_,?_⟩
    · simpa only [Finset.sum_insert (by decide : (1 : Fin 6) ∉ ({2} : Finset (Fin 6))),
        Finset.sum_singleton] using sub_pos.mp hA
    · simpa only [Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({2} : Finset (Fin 6))),
        Finset.sum_singleton] using sub_pos.mp hB
    · simpa only [Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({1} : Finset (Fin 6))),
        Finset.sum_singleton] using sub_pos.mp hC
  have hleft := SectionEmbedding.restrict_budget U 3 HarmonicPrincipalBudget.axes axes leftStar
    (by decide +kernel) x hn hc
  have hright := SectionEmbedding.restrict_budget U 0 HarmonicPrincipalBudget.axes axes rightStar
    (by decide +kernel) x hn hc
  have left : x 0*(x 1+x 2+x 3*x 5/(x 3+x 5)) < 1 :=
    HarmonicPrincipalBudget.reserve (BudgetSymmetry.stabilizerUnitary 3 U) (x ∘ leftStar) (fun i => hx _) hleft
  have right : x 2*(x 1+x 0+x 3*x 4/(x 3+x 4)) < 1 := by
    have hh : x 2*(x 0+x 1+x 3*x 4/(x 3+x 4)) < 1 :=
      HarmonicPrincipalBudget.reserve (BudgetSymmetry.stabilizerUnitary 0 U) (x ∘ rightStar) (fun i => hx _) hright
    simpa only [add_comm (x 0) (x 1)] using hh
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, Row5Polynomial.value_eq]
  exact Row5Positivity.positive hstars (hx 3).le (hx 4).le (hx 5).le
    (harmonic_cost (hx 3) (hx 5) left) (harmonic_cost (hx 3) (hx 4) right)

/-- The canonical six-axis budget with a shared singleton. -/
theorem budgetOn : BudgetSymmetry.BudgetOn (SectionSupportTable.activeSet (SixSectionData.axes 5)) :=
  SectionBudget.budgetOn_of_interior_square axes _ (SixKroneckerValue.square 5) evaluate_pos

end OMA.MDO4.Row5Budget
