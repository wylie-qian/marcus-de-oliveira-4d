import MDO4.PrincipalPairClosed
import MDO4.PrincipalSingletonCover
import MDO4.ContactRectangleBudget
import MDO4.BudgetFiveCycles

/-! Normalize a failed principal-free budget with two positive singleton blocks. -/
namespace OMA.MDO4.PrincipalPairNormalize

open scoped BigOperators Matrix
open BudgetSymmetry (BudgetOn budgetOn_map_iff)
open ContactOrbitData (axis)
open PrincipalSingletonCover (Witness coverBits targetBits singletonCount singletonAxes budget_of_cover)
open PrincipalPairClosed (Bad RawClosed rawGap_iff budget_of_rawClosed)
open CanonicalContactNormalization (mean_ray)
open SevenContactTarget (positiveSupport)

private def targets (i : Fin 5) : Finset (Fin 13) :=
  ![{3,4,7,8,9,10}, {3,4,7,8,9,11}, {3,4,7,9,10,11}, {3,4,7,9,10,12}, BudgetFiveCycles.axes] i

private def witnesses : Fin 24 → Witness 5 :=
  ![⟨{3,4}, 0, 0⟩,
    ⟨{3,4,7}, 0, 0⟩,
    ⟨{3,4,7,8}, 0, 0⟩,
    ⟨{3,4,7,8,9}, 0, 0⟩,
    ⟨{3,4,7,8,9,10}, 0, 0⟩,
    ⟨{3,4,7,8,9,11}, 0, 1⟩,
    ⟨{3,4,7,8,10}, 0, 0⟩,
    ⟨{3,4,7,8,10,11}, 10, 4⟩,
    ⟨{3,4,7,8,11}, 0, 1⟩,
    ⟨{3,4,7,8,11,12}, 10, 4⟩,
    ⟨{3,4,7,9}, 0, 0⟩,
    ⟨{3,4,7,9,10}, 0, 0⟩,
    ⟨{3,4,7,9,10,11}, 0, 2⟩,
    ⟨{3,4,7,9,10,12}, 0, 3⟩,
    ⟨{3,4,7,9,11}, 0, 1⟩,
    ⟨{3,4,7,9,12}, 1, 1⟩,
    ⟨{3,4,7,10}, 0, 0⟩,
    ⟨{3,4,7,10,11}, 0, 2⟩,
    ⟨{3,4,7,10,12}, 0, 3⟩,
    ⟨{3,4,7,11}, 0, 1⟩,
    ⟨{3,4,7,12}, 1, 1⟩,
    ⟨{3,4,9}, 0, 0⟩,
    ⟨{3,4,9,10}, 0, 0⟩,
    ⟨{3,4,10}, 0, 0⟩]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 60000000 in
private theorem complete : coverBits (fun j => (witnesses j).face) = targetBits false := by
  decide +kernel

private theorem checked (j : Fin 24) :
    (witnesses j).face.map (axis (witnesses j).move).toEmbedding ⊆ targets (witnesses j).into := by
  fin_cases j <;> decide +kernel

private theorem rectangle (S : Finset (Fin 13)) (h : S ⊆ targets 0) : BudgetOn S := by
  obtain ⟨r,hr⟩ : ∃ r : Fin 24, (targets 0).map (axis r).toEmbedding ⊆ ContactRectangleBudget.rectangleSupport := by
    decide +kernel
  apply (budgetOn_map_iff r S).mp
  exact ContactRectangleBudget.budgetOn ((Finset.map_subset_map.mpr h).trans hr)

def HardSupport (x : Fin 13 → ℝ) : Prop :=
  positiveSupport x ⊆ {3,4,7,8,9,11} ∨ positiveSupport x ⊆ {3,4,7,9,10,11} ∨
  positiveSupport x ⊆ {3,4,7,9,10,12}

/-- A bad gap with the original support counts has a bad representative
inside one of the three closed supports. -/
theorem normalize (x : Fin 13 → ℝ) (hcard : (positiveSupport x).card ≤ 6)
    (hprincipal : (Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)).card = 0)
    (hsingle : singletonCount (positiveSupport x) = 2) (hbad : Bad x) :
    ∃ y, Bad y ∧ HardSupport y := by
  classical
  by_contra no
  have hard (j : Fin 5) (into : ∀ y, positiveSupport y ⊆ targets j → HardSupport y) :
      RawClosed (targets j) := by
    intro V A M μ y hA hμ hy hg hn hs
    apply le_of_not_gt
    intro fail
    exact no ⟨y, ⟨V,A,M,μ,hA,hμ,hy,hg,hn,fail⟩, into y hs⟩
  have closed (i : Fin 5) (S : Finset (Fin 13)) (h : S ⊆ targets i) : BudgetOn S := by
    fin_cases i
    · exact rectangle S h
    · exact budget_of_rawClosed (hard 1 (fun _ hs => Or.inl hs)) h
    · exact budget_of_rawClosed (hard 2 (fun _ hs => Or.inr (Or.inl hs))) h
    · exact budget_of_rawClosed (hard 3 (fun _ hs => Or.inr (Or.inr hs))) h
    · exact BudgetFiveCycles.budgetOn_of_subset h
  have hfree (i : Fin 13) (hi : i ∈ positiveSupport x) : 3 ≤ i.val := by
    by_contra! hsmall
    change i ∈ Finset.univ.filter (fun j => 0 < x j) at hi
    have hit : i ∈ Finset.univ.filter (fun j : Fin 13 => j.val < 3 ∧ 0 < x j) := by
      simpa [hsmall] using (Finset.mem_filter.mp hi).2
    rw [Finset.card_eq_zero.mp hprincipal] at hit
    exact Finset.notMem_empty i hit
  rcases hbad with ⟨V,A,M,μ,hA,hμ,hx,hg,hn,fail⟩
  have hb := budget_of_cover witnesses targets complete checked closed _ hfree hsingle hcard
  have bound := hb V A M μ x hA hμ hx ((rawGap_iff ..).mp hg) rfl ((mean_ray V).symm ▸ hn)
  rw [mean_ray] at bound
  exact (not_lt_of_ge bound) fail

end OMA.MDO4.PrincipalPairNormalize
