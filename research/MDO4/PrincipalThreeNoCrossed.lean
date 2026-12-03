import MDO4.CanonicalContactNormalization
import MDO4.PrincipalFiberRows
import MDO4.GaleNumeratorBudget
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck

/-! Unitary budgets for three positive principal coefficients with singleton support. -/
namespace OMA.MDO4.PrincipalThreeNoCrossed

open scoped BigOperators Matrix
open BudgetSymmetry (BudgetOn budgetOn_map_iff)
open BlockGapCoordinates (ordinary exceptional expectation ordinaryCost)
open BlockGapRelabel (Mat rankTwoGap)
open SpectralOrbit (Perm Unitary4)
open RelaxedOrders (permutation)
open SevenContactTarget (positiveSupport)
open CanonicalContactNormalization (ray axis ordinary_at exceptional_at mean_ray)
open SixSectionData (axes terms)
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

private def ground : Finset (Fin 13) := {0,1,2,3,4,5,6}
private def principals : Finset (Fin 13) := {0,1,2}
private def singletons : Finset (Fin 13) := {3,4,5,6}

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds0 : boundsCheck 0 = true := by decide +kernel

set_option Elab.async false in
set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons0 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 0) (terms 0) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity0 :
    GaleNumeratorBudget.SectionIdentity (axes 0) (fun x => SectionPolynomial.value x (terms 0)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 0 bounds0 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparisons0

private theorem row0 {S : Finset (Fin 13)} (hs : S ⊆ Finset.univ.map (axes 0)) : BudgetOn S :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 0) hs (terms 0) identity0 PrincipalFiberRows.row0_pos

private theorem orbit : ∀ i ∈ singletons, ∃ r : Fin 24,
    (Finset.univ.map (axes 0)).map (ContactOrbitData.axis r).toEmbedding = ground.erase i := by
  decide +kernel

/-- All three principal blocks and any subset of at most three singleton blocks pass. -/
theorem budget (S : Finset (Fin 13)) (hS : S ⊆ ground) (hp : principals ⊆ S) (hcard : S.card ≤ 6) :
    BudgetOn S := by
  classical
  have hmissing : ∃ i ∈ singletons, i ∉ S := by
    by_contra! hall
    have hh : ground ⊆ S := by
      rw [show ground = principals ∪ singletons by decide]
      exact Finset.union_subset hp hall
    have h := Finset.card_le_card hh
    rw [show ground.card = 7 by decide] at h
    omega
  obtain ⟨i, hi, hnot⟩ := hmissing
  obtain ⟨r, hr⟩ := orbit i hi
  let e := ContactOrbitData.axis r
  let T := S.map e.symm.toEmbedding
  have hmap : T.map e.toEmbedding = S := by
    change (S.map e.symm.toEmbedding).map e.toEmbedding = S
    rw [Finset.map_map]
    have he : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl _ := by
      ext j
      exact congrArg Fin.val (e.apply_symm_apply j)
    rw [he, Finset.map_refl]
  have hsub : T ⊆ Finset.univ.map (axes 0) := by
    apply (Finset.map_subset_map (f := e.toEmbedding)).mp
    rw [hmap, hr]
    exact fun j hj => Finset.mem_erase.mpr ⟨fun he => hnot (he ▸ hj), hS hj⟩
  have h := (budgetOn_map_iff r T).mpr (row0 hsub)
  exact hmap ▸ h

/-- The same leaf expressed on intrinsic permutations, with the genuine unitary cost. -/
theorem certified (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ s : Perm, M - (∏ r, A r (s r)).re = μ * (ray s + ∑ i, x i * axis i s))
    (hcard : (positiveSupport x).card ≤ 6) (hneg : (∑ s, ray s * weight V s) < 0)
    (hp : (Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)).card = 3)
    (hc : ∀ i : Fin 13, 7 ≤ i.val → x i = 0) :
    -(∑ s, ray s * weight V s) ≤ ∑ i, x i * ordinaryCost (weight V) i := by
  classical
  let S := positiveSupport x
  let P := Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)
  have hgS : S ⊆ ground := by
    intro i hi
    by_contra hn
    have hit : 7 ≤ i.val := by fin_cases i <;> simp_all [ground]
    exact (ne_of_gt (Finset.mem_filter.mp hi).2) (hc i hit)
  have hpS : principals ⊆ S := by
    have hpP : P ⊆ principals := by
      intro i hi
      have hv := (Finset.mem_filter.mp hi).2.1
      fin_cases i <;> simp_all [principals]
    have he : P = principals := Finset.eq_of_subset_of_card_le hpP (by rw [show P.card = 3 from hp]; decide)
    rw [← he]
    exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
  have hgap : ∀ q, rankTwoGap A M q = μ * (exceptional q + ∑ i, x i * ordinary i q) := by
    intro q
    have hq := hg (permutation q)
    change rankTwoGap A M q = μ * (ray (permutation q) + ∑ i, x i * axis i (permutation q)) at hq
    rw [← exceptional_at] at hq
    simp_rw [← ordinary_at] at hq
    exact hq
  have hb := budget S hgS hpS hcard V A M μ x hA hμ hx hgap rfl ((mean_ray V).symm ▸ hneg)
  rwa [mean_ray] at hb

end OMA.MDO4.PrincipalThreeNoCrossed
