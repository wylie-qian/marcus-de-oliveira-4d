import MDO4.SharedPrincipal
import MDO4.SharedReciprocal
import MDO4.SixSectionData
import MDO4.FiveCompleteSigns

/-! Genuine scalar restrictions and the coefficient-order symmetry of six-axis row 5. -/
namespace OMA.MDO4.SharedSingletonBudget

open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open SectionPolynomial (value)
open BudgetSymmetry (stabilizerUnitary)

def axes := SixSectionData.axes 5
abbrev Budget (U : Unitary4) (x : Fin 6 → ℝ) :=
  (∑ i, x i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional

def main : Fin 3 ↪ Fin 6 := ⟨![0,1,2],by decide +kernel⟩
def head : Fin 4 ↪ Fin 6 := ⟨![0,1,2,3],by decide +kernel⟩
private def leftStar : Fin 5 ↪ Fin 6 := ⟨![1,2,0,3,5],by decide +kernel⟩
private def rightStar : Fin 5 ↪ Fin 6 := ⟨![0,1,2,3,4],by decide +kernel⟩

structure Bounds (x : Fin 6 → ℝ) : Prop where
  first : x 0*(x 1+x 2+x 3*x 5/(x 3+x 5)) < 1
  third : x 2*(x 0+x 1+x 3*x 4/(x 3+x 4)) < 1
  stars : ∀ j : Fin 3, x (main j)*(∑ i ∈ Finset.univ.erase j, x (main i)) < 1
  small : (∀ i : Fin 3, x (main i)<1) → x 0+x 1+x 2<2
  anchor : 0 < value (x ∘ head) (FourSectionData.terms 0)

theorem bounds (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (hc : Budget U x) : Bounds x := by
  have hn (i : Fin 6) := (hx i).le
  have h₀ := SectionEmbedding.restrict_budget U 3 HarmonicPrincipalBudget.axes axes leftStar
    (by decide +kernel) x hn hc
  have h₂ := SectionEmbedding.restrict_budget U 0 HarmonicPrincipalBudget.axes axes rightStar
    (by decide +kernel) x hn hc
  have h₃ := SectionEmbedding.restrict_budget U 0 PrincipalCharts.firstThree axes main
    (by decide +kernel) x hn hc
  have h₄ := SectionEmbedding.restrict_budget U 0 (FourSectionData.axes 0) axes head
    (by decide +kernel) x hn hc
  refine ⟨HarmonicPrincipalBudget.reserve (stabilizerUnitary 3 U) (x ∘ leftStar) (fun i => hx _) h₀,
    HarmonicPrincipalBudget.reserve (stabilizerUnitary 0 U) (x ∘ rightStar) (fun i => hx _) h₂,?_,?_,?_⟩
  · intro j
    exact sub_pos.mp (PrincipalSectionPositivity.unitary_slack_pos (stabilizerUnitary 0 U)
      PrincipalCharts.firstThree j (Finset.univ.erase j) (by fin_cases j <;> decide +kernel)
      (fun i _ => by fin_cases i <;> decide +kernel) (Finset.notMem_erase j _) (x ∘ main) (fun i => hn _) h₃)
  · intro h
    change (x (main 0)+x (main 1)+x (main 2) < 2)
    simpa only [Fin.sum_univ_three,Function.comp_apply] using
      PrincipalCharts.unitary_three_sum (stabilizerUnitary 0 U) (x ∘ main) (fun i => hn _) h₃ h
  · simpa only [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial] using
      NineMaximizers.evaluate_pos_table (stabilizerUnitary 0 U) 0 (x ∘ head) (fun i => hn _) h₄

def exchange : Equiv.Perm (Fin 6) where
  toFun := ![2,1,0,3,5,4]
  invFun := ![2,1,0,3,5,4]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem exchange_budget (U : Unitary4) (x : Fin 6 → ℝ) (hc : Budget U x) :
    Budget (stabilizerUnitary 5 U) (x ∘ exchange) := by
  have h : ∀ i, ContactOrbitData.axis 5 (axes i) = axes (exchange i) := by decide +kernel
  unfold Budget
  simp only [BudgetSymmetry.exceptional_stabilizer,BudgetSymmetry.ordinaryCost_stabilizer,h,Function.comp_apply]
  exact (Equiv.sum_comp exchange (fun i => x i*ordinaryCost (weight U) (axes i))).trans_lt hc

set_option maxRecDepth 22000 in
set_option maxHeartbeats 12000000 in
theorem exchange_value (x : Fin 6 → ℝ) :
    value x (SixSectionData.terms 5) = value (x ∘ exchange) (SixSectionData.terms 5) := by
  have he := SectionExpression.value_eq_of_checkSlices 3 (.table (SixSectionData.terms 5))
    (.table (SectionEmbedding.liftTable exchange (SixSectionData.terms 5))) (by decide +kernel) x
  simpa only [SectionExpression.Expr.value,SectionEmbedding.value_lift exchange exchange.injective] using he

/-- It suffices to consider the order in which the first constrained principal coefficient is larger. -/
theorem of_ordered (h : ∀ (U : Unitary4) (x : Fin 6 → ℝ), (∀ i, 0 < x i) → Budget U x →
    x 2 ≤ x 0 → 0 < value x (SixSectionData.terms 5)) (U : Unitary4) (x : Fin 6 → ℝ)
    (hx : ∀ i, 0 < x i) (hc : Budget U x) : 0 < value x (SixSectionData.terms 5) := by
  rcases le_total (x 2) (x 0) with ho | ho
  · exact h U x hx hc ho
  · rw [exchange_value x]
    exact h (stabilizerUnitary 5 U) (x ∘ exchange) (fun i => hx _) (exchange_budget U x hc) ho

end OMA.MDO4.SharedSingletonBudget
