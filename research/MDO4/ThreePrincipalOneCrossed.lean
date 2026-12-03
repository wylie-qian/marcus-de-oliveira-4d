import MDO4.PrincipalPairClosed
import MDO4.GaleNumeratorBudget
import MDO4.GaleNumeratorSectionSixBounds
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GaleNumeratorSectionSixPeelingComparisons
import MDO4.GalePeelingCheck
import MDO4.SixPrincipalDFFCap

/-! Normalize this genuine unitary budget using the stabilizer of the exceptional ray. -/
namespace OMA.MDO4.ThreePrincipalOneCrossed

open scoped BigOperators Matrix
open BudgetSymmetry (BudgetOn budgetOn_map_iff)
open ContactOrbitData (axis)
open PrincipalPairClosed (Bad rawGap_iff)
open CanonicalContactNormalization (mean_ray)
open SevenContactTarget (positiveSupport)
open SixSectionData (axes terms)
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

private def principals : Finset (Fin 13) := {0,1,2}
private def singletons : Finset (Fin 13) := {3,4,5,6}
private def crossed : Finset (Fin 13) := {7,8,9,10,11,12}

private def first : Finset (Fin 13) := {0,1,2,3,4,7}
private def second : Finset (Fin 13) := {0,1,2,3,4,9}
private def third : Finset (Fin 13) := {0,1,2,3,4,10}
private def fourth : Finset (Fin 13) := {0,1,2,3,7,8}

def HardSupport (S : Finset (Fin 13)) : Prop := S = first ∨ S = second ∨ S ⊆ third

private def singletonChoices : Fin 11 → Finset (Fin 13) :=
  ![∅, {3}, {4}, {5}, {6}, {3,4}, {3,5}, {3,6}, {4,5}, {4,6}, {5,6}]

private theorem complete : Finset.univ.image singletonChoices =
    singletons.powerset.filter (fun T => T.card ≤ 2) := by decide +kernel

private def secondMove : Fin 11 → Fin 24 := ![12,0,12,12,21,0,2,3,12,21,23]

private theorem checkMove (j : Fin 11) :
    let S := (principals ∪ singletonChoices j ∪ {7}).map (axis (secondMove j)).toEmbedding
    HardSupport S ∨ S ⊆ fourth := by
  unfold HardSupport
  fin_cases j <;> decide +kernel

private def toSeven : Fin 6 → Fin 24 := ![0,7,4,8,1,6]

private def crossedChoice : Fin 6 → Fin 13 := ![7,8,9,10,11,12]

private theorem crossedChoices : Finset.univ.image crossedChoice = crossed := by decide +kernel

private theorem checkSeven (j : Fin 6) :
    axis (toSeven j) (crossedChoice j) = 7 ∧
    principals.map (axis (toSeven j)).toEmbedding = principals ∧
    singletons.map (axis (toSeven j)).toEmbedding = singletons := by
  fin_cases j <;> decide +kernel

private theorem decompose (x : Fin 13 → ℝ)
    (hcard : (positiveSupport x).card ≤ 6)
    (hp : (Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)).card = 3)
    (hc : (positiveSupport x ∩ crossed).card = 1) :
    ∃ d ∈ crossed, ∃ T ⊆ singletons, T.card ≤ 2 ∧ positiveSupport x = principals ∪ T ∪ {d} := by
  classical
  let S := positiveSupport x
  let P := Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)
  let T := S ∩ singletons
  have hP : P ⊆ principals := by
    intro i hi
    have hv := (Finset.mem_filter.mp hi).2.1
    fin_cases i <;> simp_all [principals]
  have he : P = principals := Finset.eq_of_subset_of_card_le hP (by rw [show P.card = 3 from hp]; decide)
  have hSP : S ∩ principals = principals := by
    apply Finset.inter_eq_right.mpr
    rw [← he]
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hc
  have hdc : d ∈ crossed := Finset.mem_of_mem_inter_right (hd.symm ▸ Finset.mem_singleton_self d)
  have hpartition : principals ∪ singletons ∪ crossed = Finset.univ := by decide
  have hS : S = principals ∪ T ∪ {d} := by
    calc
      S = S ∩ (principals ∪ singletons ∪ crossed) := by rw [hpartition, Finset.inter_univ]
      _ = principals ∪ T ∪ {d} := by rw [Finset.inter_union_distrib_left,
        Finset.inter_union_distrib_left, hSP, hd]
  have hpt : Disjoint principals T :=
    (by decide : Disjoint principals singletons).mono_right Finset.inter_subset_right
  have htc : Disjoint (principals ∪ T) ({d} : Finset (Fin 13)) :=
    ((by decide : Disjoint (principals ∪ singletons) crossed).mono_left
      (Finset.union_subset_union_right Finset.inter_subset_right)).mono_right (Finset.singleton_subset_iff.mpr hdc)
  change S.card ≤ 6 at hcard
  rw [hS, Finset.card_union_of_disjoint htc, Finset.card_union_of_disjoint hpt,
    Finset.card_singleton, show principals.card = 3 by decide] at hcard
  exact ⟨d, hdc, T, Finset.inter_subset_right, by omega, hS⟩

private theorem two_moves (x : Fin 13 → ℝ)
    (hcard : (positiveSupport x).card ≤ 6)
    (hp : (Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)).card = 3)
    (hc : (positiveSupport x ∩ crossed).card = 1) :
    ∃ p q : Fin 24, let S := ((positiveSupport x).map (axis p).toEmbedding).map (axis q).toEmbedding
      HardSupport S ∨ S ⊆ fourth := by
  classical
  obtain ⟨d, hd, T, hT, hcardT, hS⟩ := decompose x hcard hp hc
  rw [← crossedChoices] at hd
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hcross, hprincipal, hsingle⟩ := checkSeven j
  let E := (axis (toSeven j)).toEmbedding
  have hE : T.map E ⊆ singletons := hsingle ▸ Finset.map_subset_map.mpr hT
  have hF : T.map E ∈ singletons.powerset.filter (fun K => K.card ≤ 2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE, by simpa only [Finset.card_map] using hcardT⟩
  rw [← complete] at hF
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hF
  refine ⟨toSeven j, secondMove k, ?_⟩
  change HardSupport (((positiveSupport x).map E).map (axis (secondMove k)).toEmbedding) ∨
    (((positiveSupport x).map E).map (axis (secondMove k)).toEmbedding) ⊆ fourth
  have hQ : (positiveSupport x).map E = principals ∪ singletonChoices k ∪ {7} := by
    rw [hS, Finset.map_union, Finset.map_union, Finset.map_singleton, ← hk]
    exact congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) hprincipal rfl)
      (congrArg (fun i : Fin 13 => ({i} : Finset (Fin 13))) hcross)
  rw [hQ]
  exact checkMove k

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds : boundsCheck 4 = true := by
  exact GaleNumeratorSection.Six.allBounds 4

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 4) (terms 4) (GalePeelingCheck.weights r) bits = true := by
  exact GaleNumeratorSection.Six.Peeling.comparison_checked 4 r

private theorem identityOn :
    GaleNumeratorBudget.SectionIdentity (axes 4) (fun x => SectionPolynomial.value x (terms 4)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 4 bounds _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparisons

private theorem fourth_closed {S : Finset (Fin 13)} (hS : S ⊆ fourth) : BudgetOn S := by
  have h : Finset.univ.map (axes 4) = fourth := by decide +kernel
  exact GaleNumeratorBudget.budgetOn_of_positive_terms (axes 4) (h.symm ▸ hS) (terms 4)
    identityOn SixPrincipalDFFCap.evaluate_pos

/-- The remaining five-axis orbit is a closed face of section 4, whose actual
unitary budget removes it before the bad representatives are returned. -/
theorem normalize (x : Fin 13 → ℝ)
    (hcard : (positiveSupport x).card ≤ 6)
    (hp : (Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)).card = 3)
    (hc : (positiveSupport x ∩ crossed).card = 1) (hbad : Bad x) :
    ∃ y, Bad y ∧ HardSupport (positiveSupport y) := by
  classical
  obtain ⟨p, q, hq⟩ := two_moves x hcard hp hc
  by_contra no
  have closed (S : Finset (Fin 13)) (hr : HardSupport S ∨ S ⊆ fourth) : BudgetOn S := by
    rcases hr with hr | hf
    · intro V A M μ y hA hμ hy hg hS hn
      rw [mean_ray] at hn ⊢
      apply le_of_not_gt
      intro fail
      exact no ⟨y, ⟨V,A,M,μ,hA,hμ,hy,(rawGap_iff ..).mpr hg,hn,fail⟩, hS.symm ▸ hr⟩
    · exact fourth_closed hf
  let S := positiveSupport x
  have h : BudgetOn S := (budgetOn_map_iff p S).mp
    ((budgetOn_map_iff q (S.map (axis p).toEmbedding)).mp (closed _ hq))
  rcases hbad with ⟨V,A,M,μ,hA,hμ,hx,hg,hn,fail⟩
  have bound := h V A M μ x hA hμ hx ((rawGap_iff ..).mp hg) rfl ((mean_ray V).symm ▸ hn)
  rw [mean_ray] at bound
  exact (not_lt_of_ge bound) fail

end OMA.MDO4.ThreePrincipalOneCrossed
