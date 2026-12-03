import MDO4.PrincipalPairClosed
import MDO4.GaleNumeratorBudget
import MDO4.SixSectionData

/-! The original unitary budget on an exact positive coordinate support. -/
namespace OMA.MDO4.ThreePrincipalPairFullSupport

open scoped BigOperators Matrix
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open BlockGapRelabel (Mat)
open CanonicalContactNormalization (ray mean_ray)
open SpectralOrbit (Unitary4)
open SevenContactTarget (positiveSupport)
open PrincipalPairClosed (RawGap rawGap_iff)

def RawFull (T : Finset (Fin 13)) : Prop :=
  ∀ (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 → 0 < μ → (∀ i, 0 ≤ x i) → RawGap A M μ x →
    (∑ s, ray s * weight V s) < 0 → positiveSupport x = T →
    -(∑ s, ray s * weight V s) ≤ ∑ i, x i * ordinaryCost (weight V) i

theorem of_section (j : Fin 103)
    (hId : GaleNumeratorBudget.SectionIdentity (SixSectionData.axes j)
      (fun x => SectionPolynomial.value x (SixSectionData.terms j)))
    (hPos : ∀ (U : Unitary4) (x : Fin 6 → ℝ), (∀ i, 0 < x i) →
      (∑ a, x a * ordinaryCost (weight U) (SixSectionData.axes j a)) <
        -expectation (weight U) exceptional →
      0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (SixSectionData.terms j))) :
    RawFull (Finset.univ.map (SixSectionData.axes j)) := by
  have hBudget : BudgetSymmetry.BudgetOn (Finset.univ.map (SixSectionData.axes j)) := by
    apply GaleNumeratorBudget.budgetOn_of_nonzero (SixSectionData.axes j) (Finset.Subset.refl _) hId
    intro U x _ hx hc
    have hp := hPos U x (fun a => hx a (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)) hc
    simpa only [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] using hp.ne'
  intro V A M μ x hA hμ hx hg hn hs
  have h := hBudget V A M μ x hA hμ hx ((rawGap_iff ..).mp hg) hs ((mean_ray V).symm ▸ hn)
  rwa [mean_ray] at h

end OMA.MDO4.ThreePrincipalPairFullSupport
