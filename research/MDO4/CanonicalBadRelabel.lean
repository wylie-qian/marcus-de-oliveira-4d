import MDO4.PrincipalPairClosed

/-! A strict failure has a witness on every relabeling of its support. -/
namespace OMA.MDO4.CanonicalBadRelabel

open BudgetSymmetry (BudgetOn budgetOn_map_iff)
open PrincipalPairClosed (Bad rawGap_iff)
open CanonicalContactNormalization (mean_ray)
open SevenContactTarget (positiveSupport)

/-- Transport the existence of a failed intrinsic budget through any of the 24 stabilizer actions. -/
theorem exists_bad_on_image (x : Fin 13 → ℝ) (r : Fin 24) (hb : Bad x) :
    ∃ y, Bad y ∧ positiveSupport y = (positiveSupport x).map (ContactOrbitData.axis r).toEmbedding := by
  classical
  by_contra no
  have h : BudgetOn ((positiveSupport x).map (ContactOrbitData.axis r).toEmbedding) := by
    intro V A M μ y hA hμ hy hg hS hn
    rw [mean_ray] at hn ⊢
    apply le_of_not_gt
    intro hf
    exact no ⟨y, ⟨V,A,M,μ,hA,hμ,hy,(rawGap_iff ..).mpr hg,hn,hf⟩, hS⟩
  rcases hb with ⟨V,A,M,μ,hA,hμ,hx,hg,hn,fail⟩
  have bound := ((budgetOn_map_iff r _).mp h) V A M μ x hA hμ hx ((rawGap_iff ..).mp hg) rfl
    ((mean_ray V).symm ▸ hn)
  rw [mean_ray] at bound
  exact (not_lt_of_ge bound) fail

end OMA.MDO4.CanonicalBadRelabel
