import MDO4.FiveSectionPositivity
import MDO4.NineMaximizers
import MDO4.SectionDominance

/-! Twelve five-axis positivity certificates by dominance over a four-axis section. -/

namespace OMA.MDO4.FiveSectionDeletion

open scoped BigOperators
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost expectation exceptional)

private structure Certificate where
  upper : Fin 73
  lower : Fin 40
  removed : Fin 5
  stabilizer : Fin 24
  order : Equiv.Perm (Fin 4)
  weights : List (ℕ × ℕ)

private def squareWeights : List (ℕ × ℕ) := [(1, 2), (2, 1)]

private def certificate : Fin 12 → Certificate := ![
  ⟨9, 6, 3, 2, Equiv.swap 0 1, squareWeights⟩,
  ⟨16, 6, 3, 0, Equiv.refl _, squareWeights⟩,
  ⟨29, 36, 0, 0, Equiv.refl _, []⟩,
  ⟨31, 17, 2, 16, Equiv.swap 1 2, squareWeights⟩,
  ⟨39, 21, 2, 0, Equiv.refl _, squareWeights⟩,
  ⟨41, 37, 0, 2, Equiv.refl _, []⟩,
  ⟨45, 17, 4, 0, Equiv.refl _, squareWeights⟩,
  ⟨46, 18, 4, 0, Equiv.refl _, squareWeights⟩,
  ⟨47, 21, 3, 0, Equiv.refl _, squareWeights⟩,
  ⟨57, 25, 4, 0, Equiv.refl _, squareWeights⟩,
  ⟨65, 37, 2, 0, Equiv.refl _, squareWeights⟩,
  ⟨69, 37, 4, 0, Equiv.refl _, squareWeights⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked (r : Fin 12) :
    let c := certificate r
    (∀ i, ContactOrbitData.axis c.stabilizer (FourSectionData.axes c.lower i) =
      FiveSectionData.axes c.upper (SectionDominance.keep c.removed c.order i)) ∧
    SectionDominance.check c.removed c.order 1 c.weights
      (FiveSectionData.terms c.upper) (FourSectionData.terms c.lower) = true := by
  fin_cases r <;> decide +kernel

/-- Five-axis table rows certified by deletion of one ordinary axis. -/
def cases : Finset (Fin 73) := Finset.univ.image fun r => (certificate r).upper

theorem cases_card : cases.card = 12 := by decide +kernel

theorem disjoint_direct : Disjoint cases FiveSectionPositivity.covered := by decide +kernel

theorem union_card : (cases ∪ FiveSectionPositivity.covered).card = 40 := by decide +kernel

/-- The twelve additional rows are strictly positive under the actual unitary
budget, with the lower factor evaluated after the recorded permutation. -/
theorem evaluate_pos (U : Unitary4) (j : Fin 73) (hj : j ∈ cases)
    (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i * ordinaryCost (weight U) (FiveSectionData.axes j i)) <
      -expectation (weight U) exceptional) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (FiveSectionData.terms j)) := by
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj
  let c := certificate r
  obtain ⟨haxes, hc⟩ := checked r
  exact SectionDominance.evaluate_pos_of_check U c.removed c.order c.stabilizer
    (FiveSectionData.axes c.upper) (FourSectionData.axes c.lower) haxes 1 (by decide)
    c.weights _ _ hc (fun V y hy hb => NineMaximizers.evaluate_pos_table V c.lower y hy hb)
    x hx hcost

end OMA.MDO4.FiveSectionDeletion
