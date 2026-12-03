import MDO4.PrincipalPairClosed

/-! Three principal and three crossed coordinates give exactly three full-support orbits. -/
namespace OMA.MDO4.ThreePrincipalOrbit

open scoped BigOperators Matrix
open BudgetSymmetry (BudgetOn budgetOn_map_iff)
open ContactOrbitData (axis)
open PrincipalPairClosed (Bad rawGap_iff)
open CanonicalContactNormalization (mean_ray)
open SevenContactTarget (positiveSupport)

private def P : Finset (Fin 13) := {0,1,2}
private def C : Finset (Fin 13) := {7,8,9,10,11,12}
private def first : Finset (Fin 13) := {0,1,2,7,8,9}
private def second : Finset (Fin 13) := {0,1,2,7,9,11}
private def third : Finset (Fin 13) := {0,1,2,7,9,12}

def HardSupport (S : Finset (Fin 13)) : Prop := S = first ∨ S = second ∨ S = third

private def triples : Fin 20 → Finset (Fin 13) :=
  ![{7,8,9}, {7,8,10}, {7,8,11}, {7,8,12}, {7,9,10}, {7,9,11}, {7,9,12},
    {7,10,11}, {7,10,12}, {7,11,12}, {8,9,10}, {8,9,11}, {8,9,12}, {8,10,11},
    {8,10,12}, {8,11,12}, {9,10,11}, {9,10,12}, {9,11,12}, {10,11,12}]

private def moves : Fin 20 → Fin 24 := ![0,16,2,13,5,0,0,2,9,3,14,1,6,8,12,12,4,15,1,17]

private theorem complete : Finset.univ.image triples = C.powersetCard 3 := by decide +kernel

private theorem checked (j : Fin 20) : HardSupport ((P ∪ triples j).map (axis (moves j)).toEmbedding) := by
  unfold HardSupport
  fin_cases j <;> decide +kernel

private theorem cover (D : Finset (Fin 13)) (hi : D ∈ C.powersetCard 3) :
    ∃ r : Fin 24, HardSupport ((P ∪ D).map (axis r).toEmbedding) := by
  rw [← complete] at hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact ⟨moves j, checked j⟩

private theorem some_image (x : Fin 13 → ℝ) (hcard : (positiveSupport x).card ≤ 6)
    (hp : (Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)).card = 3)
    (hc : 3 ≤ (positiveSupport x ∩ C).card) :
    ∃ r : Fin 24, HardSupport ((positiveSupport x).map (axis r).toEmbedding) := by
  classical
  let S := positiveSupport x
  let D := S ∩ C
  let A := Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)
  have hAP : A ⊆ P := by
    intro i hi
    have hv := (Finset.mem_filter.mp hi).2.1
    fin_cases i <;> simp_all [P]
  have hAC : A = P := Finset.eq_of_subset_of_card_le hAP (by rw [show A.card = 3 from hp]; decide)
  have hPS : P ⊆ S := by
    rw [← hAC]
    exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
  have hd : Disjoint P D := (show Disjoint P C by decide).mono_right Finset.inter_subset_right
  have hsub : P ∪ D ⊆ S := Finset.union_subset hPS Finset.inter_subset_left
  have hsize : (P ∪ D).card = 3 + D.card := by
    rw [Finset.card_union_of_disjoint hd, show P.card = 3 by decide]
  have hle := Finset.card_le_card hsub
  change S.card ≤ 6 at hcard
  change 3 ≤ D.card at hc
  have hD : D.card = 3 := by omega
  have hS : P ∪ D = S := Finset.eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨r, hr⟩ := cover D (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,hD⟩)
  refine ⟨r, ?_⟩
  change HardSupport (S.map (axis r).toEmbedding)
  rw [← hS]
  exact hr

/-- The twenty ways to choose three crossed axes reduce to three full supports. -/
theorem normalize (x : Fin 13 → ℝ) (hcard : (positiveSupport x).card ≤ 6)
    (hp : (Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)).card = 3)
    (hc : 3 ≤ (positiveSupport x ∩ C).card) (hbad : Bad x) :
    ∃ y, Bad y ∧ HardSupport (positiveSupport y) := by
  classical
  obtain ⟨r, hr⟩ := some_image x hcard hp hc
  by_contra no
  have h : BudgetOn ((positiveSupport x).map (axis r).toEmbedding) := by
    intro V A M μ y hA hμ hy hg hS hn
    rw [mean_ray] at hn ⊢
    apply le_of_not_gt
    intro hf
    exact no ⟨y, ⟨V,A,M,μ,hA,hμ,hy,(rawGap_iff ..).mpr hg,hn,hf⟩, hS.symm ▸ hr⟩
  rcases hbad with ⟨V,A,M,μ,hA,hμ,hx,hg,hn,fail⟩
  have bound := ((budgetOn_map_iff r _).mp h) V A M μ x hA hμ hx ((rawGap_iff ..).mp hg) rfl
    ((mean_ray V).symm ▸ hn)
  rw [mean_ray] at bound
  exact (not_lt_of_ge bound) fail

end OMA.MDO4.ThreePrincipalOrbit
