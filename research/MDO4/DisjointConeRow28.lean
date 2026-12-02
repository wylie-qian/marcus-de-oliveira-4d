import MDO4.DisjointCone28Part1
import MDO4.DisjointCone28Part2
import MDO4.DisjointCone28Part3
import MDO4.DisjointCone28Part4
import MDO4.DisjointCone28Part5
import MDO4.DisjointCone28Part6
import MDO4.DisjointConeHead
import MDO4.SixSectionData

/-! Apply the two principal intervals to the given unitary on the full six-axis support. -/
namespace OMA.MDO4.DisjointConeRow28

open SectionPolynomial (Term value)
open SixSectionData (axes terms)
open DisjointProjection (tail)
open DisjointConeHead (head)

set_option maxRecDepth 48000
set_option maxHeartbeats 48000000

private def rest : List (List (Term 5)) := [DisjointCone28Part1.p, DisjointCone28Part2.p, DisjointCone28Part3.p, DisjointCone28Part4.p, DisjointCone28Part5.p, DisjointCone28Part6.p]

private theorem checked : DisjointProjection.check 11 9 2 7 false (terms 28) head rest = true := by
  decide +kernel

theorem evaluate_pos (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i)
    (hc : (∑ i, x i*BlockGapCoordinates.ordinaryCost (weight U) (axes 28 i)) <
      -BlockGapCoordinates.expectation (weight U) BlockGapCoordinates.exceptional) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (terms 28)) := by
  obtain ⟨z,hz,ha,rep,hcost⟩ := DisjointProjection.parameters U false 1 (axes 28)
    (by decide +kernel) (by decide +kernel) x hx hc
  let y := z ∘ tail
  have hy (i) : 0 ≤ y i := hz (tail i)
  have h0 := DisjointConeHead.positive _ y hy ha hcost
  have hg := DisjointConeGenerators.nonneg (BudgetSymmetry.stabilizerUnitary 1 U) y hy hcost
  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial]
  apply DisjointProjection.positive 11 9 2 7 false _ head rest checked x z hz ha rep h0
  intro p hp
  simp only [rest,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact DisjointCone28Part1.nonneg y hy hg
  · exact DisjointCone28Part2.nonneg y hy hg
  · exact DisjointCone28Part3.nonneg y hy hg
  · exact DisjointCone28Part4.nonneg y hy hg
  · exact DisjointCone28Part5.nonneg y hy hg
  · exact DisjointCone28Part6.nonneg y hy hg

end OMA.MDO4.DisjointConeRow28
