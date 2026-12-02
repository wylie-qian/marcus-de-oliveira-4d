import MDO4.DisjointCone24Part1
import MDO4.DisjointCone24Part2
import MDO4.DisjointCone24Part3
import MDO4.DisjointCone24Part4
import MDO4.DisjointCone24Part5
import MDO4.DisjointConeHead
import MDO4.SixSectionData

/-! Apply the two principal intervals to the given unitary on the full six-axis support. -/
namespace OMA.MDO4.DisjointConeRow24

open SectionPolynomial (Term value)
open SixSectionData (axes terms)
open DisjointProjection (tail)
open DisjointConeHead (head)

set_option maxRecDepth 48000
set_option maxHeartbeats 48000000

private def rest : List (List (Term 5)) := [DisjointCone24Part1.p, DisjointCone24Part2.p, DisjointCone24Part3.p, DisjointCone24Part4.p, DisjointCone24Part5.p]

private theorem checked : DisjointProjection.check 10 8 2 6 true (terms 24) head rest = true := by
  decide +kernel

theorem evaluate_pos (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i)
    (hc : (∑ i, x i*BlockGapCoordinates.ordinaryCost (weight U) (axes 24 i)) <
      -BlockGapCoordinates.expectation (weight U) BlockGapCoordinates.exceptional) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (terms 24)) := by
  obtain ⟨z,hz,ha,rep,hcost⟩ := DisjointProjection.parameters U true 2 (axes 24)
    (by decide +kernel) (by decide +kernel) x hx hc
  let y := z ∘ tail
  have hy (i) : 0 ≤ y i := hz (tail i)
  have h0 := DisjointConeHead.positive _ y hy ha hcost
  have hg := DisjointConeGenerators.nonneg (BudgetSymmetry.stabilizerUnitary 2 U) y hy hcost
  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial]
  apply DisjointProjection.positive 10 8 2 6 true _ head rest checked x z hz ha rep h0
  intro p hp
  simp only [rest,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact DisjointCone24Part1.nonneg y hy hg
  · exact DisjointCone24Part2.nonneg y hy hg
  · exact DisjointCone24Part3.nonneg y hy hg
  · exact DisjointCone24Part4.nonneg y hy hg
  · exact DisjointCone24Part5.nonneg y hy hg

end OMA.MDO4.DisjointConeRow24
