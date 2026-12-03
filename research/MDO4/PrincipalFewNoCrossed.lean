import MDO4.CanonicalContactNormalization
import MDO4.PrincipalSectionPositivity
import MDO4.GaleNumeratorBudget
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck

/-! Unitary budgets on singleton faces with one or more missing principal blocks. -/
namespace OMA.MDO4.PrincipalFewNoCrossed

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
open SectionFactorBudget (PositiveOnBudget)

private def ground : Finset (Fin 13) := {0,1,2,3,4,5,6}
private def principals : Finset (Fin 13) := {0,1,2}

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds11 : boundsCheck 11 = true := by decide +kernel

set_option Elab.async false in
set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons11 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 11) (terms 11) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity11 :
    GaleNumeratorBudget.SectionIdentity (axes 11) (fun x => SectionPolynomial.value x (terms 11)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 11 bounds11 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparisons11

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem row11_positive : PositiveOnBudget (axes 11) (terms 11) := by
  intro U
  exact PrincipalSectionPositivity.evaluate_pos_of_check U (axes 11) 1 [5] 2 (terms 11)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

private theorem row11 {S : Finset (Fin 13)} (hs : S ⊆ Finset.univ.map (axes 11)) : BudgetOn S :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 11) hs (terms 11) identity11 row11_positive

private theorem orbit : ∀ i ∈ principals, ∃ r : Fin 24,
    (Finset.univ.map (axes 11)).map (ContactOrbitData.axis r).toEmbedding = ground.erase i := by
  decide +kernel

/-- A singleton support with a missing principal block is a face of a relabeling of row 11. -/
theorem budget (S : Finset (Fin 13)) (hS : S ⊆ ground) (hp : ∃ i ∈ principals, i ∉ S) :
    BudgetOn S := by
  classical
  obtain ⟨i, hi, hnot⟩ := hp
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
  have hsub : T ⊆ Finset.univ.map (axes 11) := by
    apply (Finset.map_subset_map (f := e.toEmbedding)).mp
    rw [hmap, hr]
    exact fun j hj => Finset.mem_erase.mpr ⟨fun he => hnot (he ▸ hj), hS hj⟩
  have h := (budgetOn_map_iff r T).mpr (row11 hsub)
  exact hmap ▸ h

/-- A common certificate for the intrinsic one- and two-principal singleton leaves. -/
theorem certified (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ s : Perm, M - (∏ r, A r (s r)).re = μ * (ray s + ∑ i, x i * axis i s))
    (hneg : (∑ s, ray s * weight V s) < 0)
    (hp : (Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)).card ≤ 2)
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
  have hpS : ∃ i ∈ principals, i ∉ S := by
    by_contra! hall
    have hsub : principals ⊆ P := by
      intro i hi
      have hsmall : i.val < 3 := by fin_cases i <;> simp_all [principals]
      have hpos : 0 < x i := (Finset.mem_filter.mp (hall i hi)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsmall, hpos⟩
    have hcard := Finset.card_le_card hsub
    change P.card ≤ 2 at hp
    rw [show principals.card = 3 by decide] at hcard
    omega
  have hgap : ∀ q, rankTwoGap A M q = μ * (exceptional q + ∑ i, x i * ordinary i q) := by
    intro q
    have hq := hg (permutation q)
    change rankTwoGap A M q = μ * (ray (permutation q) + ∑ i, x i * axis i (permutation q)) at hq
    rw [← exceptional_at] at hq
    simp_rw [← ordinary_at] at hq
    exact hq
  have hb := budget S hgS hpS V A M μ x hA hμ hx hgap rfl ((mean_ray V).symm ▸ hneg)
  rwa [mean_ray] at hb

end OMA.MDO4.PrincipalFewNoCrossed
