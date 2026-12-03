import MDO4.BudgetFiveCycles
import MDO4.PairedPureCycles
import MDO4.PairedMixedSingleton
import MDO4.GaleNumeratorBudget
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GaleNumeratorSectionSixPeelingData
import MDO4.GalePeelingCheck
import MDO4.SectionSupportTable

/-! Principal-free support with at most one positive singleton block. -/
namespace OMA.MDO4.PrincipalSparseSingleton

open BudgetSymmetry (BudgetOn budgetOn_map_iff)
open ContactOrbitData (axis)
open SectionSupportTable (activeSet)
open SixSectionData (axes terms)
open GaleNumeratorSection.Six (boundsCheck identity_of_subset_checks)
open GaleNumeratorSection.Six.Peeling (comparisonCheck)

def singletonAxes : Finset (Fin 13) := {3,4,5,6}

private def crossed : Finset (Fin 13) := PairedPureCycles.support

private theorem singleton_of_not_crossed (i : Fin 13) (hi : 3 ≤ i.val) (hc : i ∉ crossed) :
    i ∈ singletonAxes := by
  fin_cases i <;> simp_all [crossed,PairedPureCycles.support,singletonAxes]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bound101 : boundsCheck 101 = true := by decide +kernel

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparison101 (r : Fin 2) : comparisonCheck 101 r = true := by
  fin_cases r <;> decide +kernel

private theorem identity101 :
    GaleNumeratorBudget.SectionIdentity (axes 101) (fun x => SectionPolynomial.value x (terms 101)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 101 bound101 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison101

private theorem row101 {S : Finset (Fin 13)} (hS : S ⊆ activeSet (axes 101)) : BudgetOn S := by
  apply GaleNumeratorBudget.budgetOn_of_excluded (axes 101) hS identity101
  intro _ A m x hA hx _ _ h hz
  exact PairedMixedSingleton.no_matching_of_zero A hA m x hx h hz

set_option maxRecDepth 24000 in
set_option maxHeartbeats 26000000 in
private theorem cover (i : Fin 13) (hi : i ∈ singletonAxes) (j : Fin 13) (hj : j ∈ crossed) :
    ∃ r : Fin 24, let T := (insert i (crossed.erase j)).map (axis r).toEmbedding
      T ⊆ activeSet (axes 101) ∨ T ⊆ BudgetFiveCycles.axes := by
  revert i j
  decide +kernel

private theorem use_cover {S : Finset (Fin 13)} {i j : Fin 13} (hi : i ∈ singletonAxes) (hj : j ∈ crossed)
    (hs : S ⊆ insert i (crossed.erase j)) : BudgetOn S := by
  obtain ⟨r,hr⟩ := cover i hi j hj
  apply (budgetOn_map_iff r S).mp
  have hm := (Finset.map_subset_map (f := (axis r).toEmbedding)).mpr hs
  rcases hr with h | h
  · exact row101 (hm.trans h)
  · exact BudgetFiveCycles.budgetOn_of_subset (hm.trans h)

private theorem insert_bound {S : Finset (Fin 13)} {i : Fin 13} (hi : i ∉ crossed) (his : i ∈ S)
    (hcard : S.card ≤ 6) : ∃ j ∈ crossed, j ∉ S := by
  by_contra! hall
  have ht : insert i crossed ⊆ S := Finset.insert_subset_iff.mpr ⟨his,hall⟩
  have hc : (insert i crossed).card = 7 := by
    rw [Finset.card_insert_of_notMem hi]
    decide +kernel
  have hb := Finset.card_le_card ht
  omega

/-- The canonical budget on principal-free supports with at most one singleton coordinate. -/
theorem budget (S : Finset (Fin 13)) (hfree : ∀ i ∈ S, 3 ≤ i.val)
    (hone : (S ∩ singletonAxes).card ≤ 1) (hcard : S.card ≤ 6) : BudgetOn S := by
  by_cases hS : S ⊆ crossed
  · by_cases hfull : crossed ⊆ S
    · rw [Finset.Subset.antisymm hS hfull]
      exact PairedPureCycles.budgetOn
    obtain ⟨j,hj,hjs⟩ := Finset.not_subset.mp hfull
    apply use_cover (i := 3) (by decide +kernel) hj
    intro k hk
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hjs (h ▸ hk),hS hk⟩)
  obtain ⟨i,his,hi⟩ := Finset.not_subset.mp hS
  have hsingle := singleton_of_not_crossed i (hfree i his) hi
  have hsub : ({i} : Finset (Fin 13)) ⊆ S ∩ singletonAxes :=
    Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨his,hsingle⟩)
  have he : ({i} : Finset (Fin 13)) = S ∩ singletonAxes :=
    Finset.eq_of_subset_of_card_le hsub (by simpa only [Finset.card_singleton] using hone)
  obtain ⟨j,hj,hjs⟩ := insert_bound hi his hcard
  apply use_cover hsingle hj
  intro k hk
  by_cases hcross : k ∈ crossed
  · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hjs (h ▸ hk),hcross⟩)
  have hs := singleton_of_not_crossed k (hfree k hk) hcross
  have hik : k ∈ ({i} : Finset (Fin 13)) := he ▸ Finset.mem_inter.mpr ⟨hk,hs⟩
  exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hik))

end OMA.MDO4.PrincipalSparseSingleton
