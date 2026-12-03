import MDO4.CompactSupportCoverCertified
import MDO4.SixVerifiedBudgets
import MDO4.SpectralContact

/-! The signed mean bound for seven maximizing permutations using the certified
finite budgets. This argument starts at the given seven contacts. -/
namespace OMA.MDO4.SevenContactFiniteStep

open scoped BigOperators Matrix
open BlockGapCoordinates (expectation exceptionalCoefficient normalized zeroPermutations)
open BlockGapRelabel (Mat rankTwoGap contactsAt relabelUnitary)
open MvPolynomial (aeval)
open SpectralOrbit (Perm Unitary4)
open ContactGrowth (Params nodeIndex matching)

/-- The section budget bounds the mean of the real matching products of any
rank-at-most-two matrix with seven maximizers. -/
theorem matrix_bound (budget : SevenContactTarget.CanonicalBudgetSupport)
    (U : Unitary4) (A : Mat) (M : ℝ) (hA : A.rank ≤ 2)
    (hm : ∀ s : Perm, (∏ i, A i (s i)).re ≤ M) (hc : 7 ≤ (contactsAt A M).card) :
    (∑ s : Perm, weight U s * (∏ i, A i (s i)).re) ≤ M := by
  by_contra! fail
  have hn (q : Fin 24) : 0 ≤ rankTwoGap A M q := sub_nonneg.mpr (hm _)
  have neg : expectation (weight U) (rankTwoGap A M) < 0 := by
    rw [BlockGapRelabel.expectation_rankTwoGap]
    exact sub_neg.mpr fail
  have hc' : 7 ≤ (zeroPermutations (rankTwoGap A M)).card := by
    rwa [BlockGapRelabel.card_zeroPermutations_rankTwoGap]
  obtain ⟨row, col, hB, hneg, hμ, hx, hgap, hbudget, haxes⟩ :=
    BlockGapRelabel.exists_canonical_seven_contact_budget U A M hA hn neg hc'
  let V := relabelUnitary row col U
  let B := A.submatrix row col
  let g := rankTwoGap B M
  exact (not_lt_of_ge (budget V B M (exceptionalCoefficient g) (normalized g)
    hB hμ hx hgap haxes hneg)) hbudget

private theorem realize (c : Fin 4 → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) :
    ∃ A : Mat, A.rank ≤ 2 ∧ ∀ s : Perm, (∏ i, A i (s i)).re = f (DenseNodes.liftedVertex 0 1 2 c s) := by
  obtain ⟨α, β, hf⟩ := SpectralContact.exists_coefficients f
  let x : Params := ![c 0, c 1, c 2, c 3, α, β]
  have hnodes : x ∘ nodeIndex = c := by funext i; fin_cases i <;> rfl
  obtain ⟨A, hA, hs⟩ := ContactGrowth.matching_realization x
  refine ⟨A, hA, fun s => ?_⟩
  change (ProductCone.products A s).re = _
  obtain ⟨i, rfl⟩ := BlockGapRelabel.permutationEquiv.surjective s
  rw [hs, ContactGrowth.eval_matching, hnodes, show x 4 = α from rfl, show x 5 = β from rfl]
  exact (hf c i).symm

theorem bound (U : Unitary4) (p : Perm) (c : Fin 4 → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ)
    (hm : ∀ s, f (DenseNodes.liftedVertex 0 1 2 c s) ≤ f (DenseNodes.liftedVertex 0 1 2 c p))
    (hc : 7 ≤ (Finset.univ.filter (fun s =>
      f (DenseNodes.liftedVertex 0 1 2 c s) = f (DenseNodes.liftedVertex 0 1 2 c p))).card) :
    (∑ s, weight U s * f (DenseNodes.liftedVertex 0 1 2 c s)) ≤ f (DenseNodes.liftedVertex 0 1 2 c p) := by
  obtain ⟨A, hA, h⟩ := realize c f
  let M := f (DenseNodes.liftedVertex 0 1 2 c p)
  have hm' (s : Perm) : (∏ i, A i (s i)).re ≤ M := by rw [h]; exact hm s
  have hc' : 7 ≤ (contactsAt A M).card := by simpa only [contactsAt, h, M] using hc
  have hv := matrix_bound (CompactSupportCoverCertified.canonical_of_rows SixVerifiedBudgets.budgetOn_all)
    U A M hA hm' hc'
  simpa only [h, M] using hv

end OMA.MDO4.SevenContactFiniteStep
