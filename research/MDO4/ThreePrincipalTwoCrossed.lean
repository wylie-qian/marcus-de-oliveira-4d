import MDO4.CanonicalBadRelabel

/-! With all three principals and two crossed coordinates, at most one diagonal singleton can occur. -/
namespace OMA.MDO4.ThreePrincipalTwoCrossed

open PrincipalPairClosed (Bad)
open SevenContactTarget (positiveSupport)
open ContactOrbitData (axis)

private def P : Finset (Fin 13) := {0,1,2}
private def D : Finset (Fin 13) := {3,4,5,6}
private def C : Finset (Fin 13) := {7,8,9,10,11,12}
private def pairs : Fin 15 → Finset (Fin 13) := ![{7,8}, {7,9}, {7,10}, {7,11}, {7,12}, {8,9}, {8,10}, {8,11}, {8,12}, {9,10}, {9,11}, {9,12}, {10,11}, {10,12}, {11,12}]
private def singles : Fin 5 → Finset (Fin 13) := ![∅,{3},{4},{5},{6}]
private def turns : Fin 15 → Fin 5 → Fin 24 := ![![0,0,7,10,21],
    ![14,0,18,14,23],
    ![7,0,7,14,9],
    ![12,2,12,20,21],
    ![10,2,12,10,11],
    ![9,5,7,16,9],
    ![0,0,7,14,9],
    ![11,3,13,10,11],
    ![2,2,12,10,11],
    ![4,4,18,8,9],
    ![15,1,19,22,15],
    ![8,4,6,8,17],
    ![6,1,6,8,15],
    ![1,1,6,8,15],
    ![1,1,6,20,11]]

def HardSupport (S : Finset (Fin 13)) : Prop :=
  S ⊆ {0,1,2,3,7,8} ∨ S ⊆ {0,1,2,3,8,10} ∨ S = {0,1,2,3,7,9} ∨ S = {0,1,2,3,7,10}

private theorem pair_list : Finset.univ.image pairs = C.powersetCard 2 := by decide +kernel

private theorem singleton_list : ∀ i ∈ D, ∃ j : Fin 5, singles j = {i} := by decide +kernel

private theorem checked (i : Fin 15) (j : Fin 5) :
    HardSupport ((P ∪ pairs i ∪ singles j).map (axis (turns i j)).toEmbedding) := by
  unfold HardSupport
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Every strict failure on one of the 75 supports has a representative in the four specified sections. -/
theorem normalize (x : Fin 13 → ℝ) (hcard : (positiveSupport x).card ≤ 6)
    (hp : (Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)).card = 3)
    (hc : (positiveSupport x ∩ C).card = 2) (hbad : Bad x) :
    ∃ y, Bad y ∧ HardSupport (positiveSupport y) := by
  classical
  let S := positiveSupport x
  let X := S ∩ C
  let Y := S ∩ D
  let A := Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)
  have hAP : A ⊆ P := by
    intro i hi
    have hv := (Finset.mem_filter.mp hi).2.1
    fin_cases i <;> simp_all [P]
  have hAC := Finset.eq_of_subset_of_card_le hAP (by rw [show A.card = 3 from hp]; decide)
  have hPS : P ⊆ S := by
    rw [← hAC]
    exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
  have hPX : Disjoint P X := (show Disjoint P C by decide).mono_right Finset.inter_subset_right
  have hPD : Disjoint P Y := (show Disjoint P D by decide).mono_right Finset.inter_subset_right
  have hXY : Disjoint X Y :=
    ((show Disjoint C D by decide).mono_left Finset.inter_subset_right).mono_right Finset.inter_subset_right
  have hS : P ∪ X ∪ Y = S := by
    apply Finset.Subset.antisymm
    · exact Finset.union_subset (Finset.union_subset hPS Finset.inter_subset_left) Finset.inter_subset_left
    · intro i hi
      have partition : ∀ i : Fin 13, i ∈ P ∨ i ∈ C ∨ i ∈ D := by decide +kernel
      rcases partition i with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hi,h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hi,h⟩)
  have hsize : S.card = 5 + Y.card := by
    rw [← hS, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hPD,hXY⟩),
      Finset.card_union_of_disjoint hPX, show P.card = 3 by decide, show X.card = 2 from hc]
  have hXlist : X ∈ Finset.univ.image pairs := by
    rw [pair_list]
    exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,hc⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hXlist
  have hY : ∃ j : Fin 5, singles j = Y := by
    by_cases hz : Y = ∅
    · exact ⟨0, hz.symm⟩
    have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
    change S.card ≤ 6 at hcard
    have hone : Y.card = 1 := by omega
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hone
    have hqY : q ∈ Y := by rw [hq]; exact Finset.mem_singleton_self _
    have hD : q ∈ D := (Finset.mem_inter.mp hqY).2
    obtain ⟨j,hj⟩ := singleton_list q hD
    exact ⟨j, hj.trans hq.symm⟩
  obtain ⟨j,hj⟩ := hY
  obtain ⟨y,hy,hmap⟩ := CanonicalBadRelabel.exists_bad_on_image x (turns i j) hbad
  refine ⟨y,hy,?_⟩
  rw [hmap]
  change HardSupport (S.map (axis (turns i j)).toEmbedding)
  rw [← hS, ← hi, ← hj]
  exact checked i j

end OMA.MDO4.ThreePrincipalTwoCrossed
