import MDO4.PrincipalPairClosed
import MDO4.PrincipalSingletonCover
import MDO4.ContactRectangleBudget

/-! Canonical orbit representatives for a failed budget with three or four singletons. -/
namespace OMA.MDO4.ManySingletonNormalize

open BudgetSymmetry (BudgetOn budgetOn_map_iff)
open ContactOrbitData (axis)
open PrincipalSingletonCover (Witness coverBits targetBits singletonCount budget_of_cover)
open PrincipalPairClosed (Bad RawClosed rawGap_iff budget_of_rawClosed)
open CanonicalContactNormalization (mean_ray)
open SevenContactTarget (positiveSupport)

private def targets (j : Fin 8) : Finset (Fin 13) :=
  ![{3,4,5,6,7,8}, {3,4,5,6,7,9}, {3,4,5,7,8,9}, {3,4,5,7,8,10},
    {3,4,5,7,9,11}, {3,4,5,7,9,12}, {3,4,5,7,10,12}, {3,4,5,8,9,11}] j

private def witnesses : Fin 17 → Witness 8 :=
  ![⟨{3,4,5},0,0⟩, ⟨{3,4,5,6},0,0⟩, ⟨{3,4,5,6,7},0,0⟩,
    ⟨{3,4,5,6,7,8},0,0⟩, ⟨{3,4,5,6,7,9},0,1⟩, ⟨{3,4,5,7},0,0⟩,
    ⟨{3,4,5,7,8},0,0⟩, ⟨{3,4,5,7,8,9},0,2⟩, ⟨{3,4,5,7,8,10},0,3⟩,
    ⟨{3,4,5,7,9},0,1⟩, ⟨{3,4,5,7,9,11},0,4⟩, ⟨{3,4,5,7,9,12},0,5⟩,
    ⟨{3,4,5,7,10},9,1⟩, ⟨{3,4,5,7,10,12},0,6⟩, ⟨{3,4,5,8},0,0⟩,
    ⟨{3,4,5,8,9},7,1⟩, ⟨{3,4,5,8,9,11},0,7⟩]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 60000000 in
private theorem complete : coverBits (fun i => (witnesses i).face) = targetBits true := by
  decide +kernel

private theorem checked (i : Fin 17) :
    (witnesses i).face.map (axis (witnesses i).move).toEmbedding ⊆ targets (witnesses i).into := by
  fin_cases i <;> decide +kernel

private theorem rectangle (i : Fin 8) (hi : i.val < 4) (S : Finset (Fin 13)) (hs : S ⊆ targets i) :
    BudgetOn S := by
  have covers : ∀ j : Fin 8, j.val < 4 → ∃ r : Fin 24,
      (targets j).map (axis r).toEmbedding ⊆ ContactRectangleBudget.rectangleSupport := by
    decide +kernel
  obtain ⟨r, hr⟩ := covers i hi
  exact (budgetOn_map_iff r S).mp
    (ContactRectangleBudget.budgetOn ((Finset.map_subset_map.mpr hs).trans hr))

def HardSupport (x : Fin 13 → ℝ) : Prop :=
  positiveSupport x ⊆ targets 4 ∨ positiveSupport x ⊆ targets 5 ∨
    positiveSupport x ⊆ targets 6 ∨ positiveSupport x ⊆ targets 7

/-- Every failed canonical budget with at least three positive singletons yields
a strict failure in a section outside the contact-rectangle family. -/
theorem normalize (x : Fin 13 → ℝ) (hcard : (positiveSupport x).card ≤ 6)
    (hp : (Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)).card = 0)
    (hs : 3 ≤ singletonCount (positiveSupport x)) (hbad : Bad x) :
    ∃ y, Bad y ∧ HardSupport y := by
  classical
  by_contra no
  have hard (i : Fin 8) (into : ∀ y, positiveSupport y ⊆ targets i → HardSupport y) :
      RawClosed (targets i) := by
    intro V A M μ y hA hμ hy hg hn hyS
    apply le_of_not_gt
    intro fail
    exact no ⟨y, ⟨V,A,M,μ,hA,hμ,hy,hg,hn,fail⟩, into y hyS⟩
  have closed (i : Fin 8) (S : Finset (Fin 13)) (h : S ⊆ targets i) : BudgetOn S := by
    fin_cases i
    · exact rectangle 0 (by decide) S h
    · exact rectangle 1 (by decide) S h
    · exact rectangle 2 (by decide) S h
    · exact rectangle 3 (by decide) S h
    · exact budget_of_rawClosed (hard 4 (fun _ ht => Or.inl ht)) h
    · exact budget_of_rawClosed (hard 5 (fun _ ht => Or.inr (Or.inl ht))) h
    · exact budget_of_rawClosed (hard 6 (fun _ ht => Or.inr (Or.inr (Or.inl ht)))) h
    · exact budget_of_rawClosed (hard 7 (fun _ ht => Or.inr (Or.inr (Or.inr ht)))) h
  have hfree (i : Fin 13) (hi : i ∈ positiveSupport x) : 3 ≤ i.val := by
    by_contra! hsmall
    change i ∈ Finset.univ.filter (fun j => 0 < x j) at hi
    have hit : i ∈ Finset.univ.filter (fun j : Fin 13 => j.val < 3 ∧ 0 < x j) := by
      simpa [hsmall] using (Finset.mem_filter.mp hi).2
    rw [Finset.card_eq_zero.mp hp] at hit
    exact Finset.notMem_empty i hit
  rcases hbad with ⟨V,A,M,μ,hA,hμ,hx,hg,hn,fail⟩
  have hb := budget_of_cover witnesses targets complete checked closed _ hfree hs hcard
  have bound := hb V A M μ x hA hμ hx ((rawGap_iff ..).mp hg) rfl ((mean_ray V).symm ▸ hn)
  rw [mean_ray] at bound
  exact (not_lt_of_ge bound) fail

end OMA.MDO4.ManySingletonNormalize
