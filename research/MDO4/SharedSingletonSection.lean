import MDO4.SharedSingletonChart

/-! Recover the matching-section inequality from the eight signs on each of the 27 charts. -/
namespace OMA.MDO4.SharedSingletonSection

open SharedSingletonChart (Signs)
open SharedSingletonBudget (Budget bounds)
open SectionPolynomial (value)

theorem evaluate_pos_of_charts (charts : ∀ o sh b, Signs o sh b) (U : SpectralOrbit.Unitary4)
    (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (hc : Budget U x) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (SixSectionData.terms 5)) := by
  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial]
  apply SharedSingletonBudget.of_ordered _ U x hx hc
  intro V v hv hcost hord
  have h := bounds V v hv hcost
  obtain ⟨o,sh,b,y,z,hparam⟩ := SharedSingletonCoordinates.parameters hv h hord
  apply SharedSingletonTail.positive hparam hv h.anchor
  intro i j hij
  obtain ⟨k,hk⟩ := SharedSingletonChart.covers i j hij
  simpa only [hk] using charts o sh b hparam hv k

end OMA.MDO4.SharedSingletonSection
