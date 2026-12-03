import MDO4.BudgetSymmetry
import MDO4.SectionPolynomial
import MDO4.SpectralCubic

/-! Principal-order symmetry for normalized matching budgets. -/
namespace OMA.MDO4.GaleTwoPrincipalBudget

open BlockGapCoordinates (ordinary ordinaryCost exceptional expectation)
open BlockGapRelabel (Mat)
open ContactOrbitData (axis vertex)
open SpectralCubic (products)
open SpectralOrbit (Unitary4)
open scoped BigOperators

def gap (axes : Fin 6 ↪ Fin 13) (x : Fin 6 → ℝ) (p : Fin 24) : ℝ :=
  exceptional p + ∑ i, x i*ordinary (axes i) p

def score (axes : Fin 6 ↪ Fin 13) (m : ℝ) (x : Fin 6 → ℝ) (p : Fin 24) : ℝ := m-gap axes x p

/-- Permute the exponents in a sparse six-axis table. -/
def permutedTerms (r : Equiv.Perm (Fin 6)) (p : List (SectionPolynomial.Term 6)) :
    List (SectionPolynomial.Term 6) := p.map (fun t => ⟨t.coefficient,t.powers ∘ r.symm⟩)

theorem value_permuted (r : Equiv.Perm (Fin 6)) (x : Fin 6 → ℝ) (p : List (SectionPolynomial.Term 6)) :
    SectionPolynomial.value (x ∘ r) p = SectionPolynomial.value x (permutedTerms r p) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
      change (t.coefficient : ℝ)*(∏ i, x (r i)^t.powers i)+SectionPolynomial.value (x ∘ r) p =
        (t.coefficient : ℝ)*(∏ i, x i^t.powers (r.symm i))+SectionPolynomial.value x (permutedTerms r p)
      have hp : (∏ i, x (r i)^t.powers i) = ∏ i, x i^t.powers (r.symm i) := by
        simpa only [Equiv.symm_apply_apply] using Equiv.prod_comp r (fun i => x i^t.powers (r.symm i))
      rw [hp,ih]

/-- Extend an ordered exclusion to both orders in the normalized section coordinates. -/
theorem either_order (axes : Fin 6 ↪ Fin 13) (r : Equiv.Perm (Fin 6))
    (hzero : r 0 = 1) (hone : r 1 = 0) (haxis : ∀ i, axes (r i) = axis 2 (axes i))
    {q : (Fin 6 → ℝ) → ℝ} (hperm : ∀ y, q (y ∘ r) = q y)
    (hordered : ∀ (U : Unitary4) (A : Mat) (m : ℝ) (y : Fin 6 → ℝ), A.rank ≤ 2 →
      (∀ i, 0 < y i) → y 1 ≤ y 0 →
      (∑ i, y i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional →
      (∀ p, (products A p).re = score axes m y p) → q y = 0 → False)
    (U : Unitary4) (A : Mat) (m : ℝ) (y : Fin 6 → ℝ) (hA : A.rank ≤ 2) (hy : ∀ i, 0 < y i)
    (hc : (∑ i, y i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional)
    (hs : ∀ p, (products A p).re = score axes m y p) (hq : q y = 0) : False := by
  by_cases ho : y 1 ≤ y 0
  · exact hordered U A m y hA hy ho hc hs hq
  let z := y ∘ r
  let V := BudgetSymmetry.stabilizerUnitary 2 U
  let B := BudgetSymmetry.stabilizerMatrix 2 A
  have hB : B.rank ≤ 2 := (BudgetSymmetry.rank_stabilizerMatrix 2 A).trans_le hA
  have ho' : z 1 ≤ z 0 := by
    simpa only [z,Function.comp_apply,hzero,hone] using (lt_of_not_ge ho).le
  have hq' : q z = 0 := (hperm y).trans hq
  apply hordered V B m z hB (fun i => hy (r i)) ho' ?_ ?_ hq'
  · simp only [z,V,BudgetSymmetry.ordinaryCost_stabilizer,BudgetSymmetry.exceptional_stabilizer,
      Function.comp_apply,← haxis]
    exact (Equiv.sum_comp r (fun i => y i*ordinaryCost (weight U) (axes i))).trans_lt hc
  · intro p
    have he := BudgetSymmetry.gap_stabilizer 2 A m p
    change m-(products B p).re = m-(products A (vertex 2 p)).re at he
    have he' : (products B p).re = (products A (vertex 2 p)).re := by linarith only [he]
    rw [he',hs]
    simp only [score,gap,ContactOrbitData.exceptional_vertex]
    rw [← Equiv.sum_comp r (fun i => y i*ordinary (axes i) (vertex 2 p))]
    simp only [haxis,ContactOrbitData.ordinary_vertex,z,Function.comp_apply]

end OMA.MDO4.GaleTwoPrincipalBudget
