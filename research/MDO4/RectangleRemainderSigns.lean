import MDO4.RecursiveCatalogSigns75
import MDO4.RecursiveCatalogSigns0
import MDO4.RecursiveCatalogSigns1
import MDO4.RecursiveCatalogSigns2
import MDO4.RecursiveCatalogSigns3
import MDO4.RecursiveCatalogSigns4
import MDO4.RecursiveCatalogSigns5
import MDO4.RecursiveCatalogSigns6
import MDO4.RecursiveCatalogSigns7
import MDO4.RecursiveCatalogSigns8
import MDO4.CompactOrdinarySigns
import MDO4.CompactMixedCap
import MDO4.PrincipalFiberRows

/-! The ordinary section signs used outside the fifteen sections with a complete matching rectangle. -/
namespace OMA.MDO4.RectangleRemainderSigns

open SixSectionData (axes terms)
open SectionFactorBudget (PositiveOnBudget)

private theorem from_coefficients (j : Fin 103)
    (hc : SectionSupportTable.positiveCoefficients (terms j) = true) :
    PositiveOnBudget (axes j) (terms j) :=
  fun _ x hx _ => SectionSupportTable.positive_of_coefficients _ hc x hx

private theorem from_principal (j : Fin 103) (p q : Fin 6)
    (h : (axes j p).val < 3 ∧ (axes j q).val < 3 ∧ p ≠ q)
    (hc : PrincipalSectionPositivity.check p [q] 2 (terms j) = true) :
    PositiveOnBudget (axes j) (terms j) :=
  fun U => PrincipalSectionPositivity.evaluate_pos_of_check U (axes j) p [q] 2 _ h.1
    (fun i hi => (List.mem_singleton.mp hi).symm ▸ h.2.1)
    (fun he => h.2.2 (List.mem_singleton.mp he)) (by simp) hc

private def group0 : Finset (Fin 103) := {0,3,4,7,8,9,11,12,13,14,15,16,17,18,19,20}

set_option maxRecDepth 50000 in
set_option maxHeartbeats 70000000 in
private theorem group0_pos (j : Fin 103) (hj : j ∈ group0) : PositiveOnBudget (axes j) (terms j) := by
  simp only [group0,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PrincipalFiberRows.row0_pos
  · exact RecursiveCatalogData.signs0 0
  · exact SixPrincipalDFFCap.evaluate_pos
  · exact PrincipalFiberRows.row7_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.SixCrossedRow8.evaluate_pos
  · exact PrincipalFiberRows.row9_pos
  · exact RecursiveCatalogData.signs0 1
  · exact RecursiveCatalogData.signs0 2
  · exact RecursiveCatalogData.signs0 3
  · exact RecursiveCatalogData.signs0 4
  · exact RecursiveCatalogData.signs0 5
  · exact RecursiveCatalogData.signs1 0
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedProjected0.row17_pos
  · exact RecursiveCatalogData.signs1 1
  · exact RecursiveCatalogData.signs1 2
  · exact RecursiveCatalogData.signs1 3

private def group1 : Finset (Fin 103) := {21,22,23,25,26,27,29,30,31,32,33,34,35,36,37,39}

set_option maxRecDepth 50000 in
set_option maxHeartbeats 70000000 in
private theorem group1_pos (j : Fin 103) (hj : j ∈ group1) : PositiveOnBudget (axes j) (terms j) := by
  simp only [group1,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactChamberSingleton.evaluate_pos
  · exact CompactMixedCap.evaluate_pos_of_face FiveSectionProjection.evaluate_pos_two_principals_ccf
  · exact RecursiveCatalogData.signs1 4
  · exact RecursiveCatalogData.signs1 5
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.SixChamberCompression.evaluate_pos
  · exact RecursiveCatalogData.signs2 0
  · exact RecursiveCatalogData.signs2 1
  · exact RecursiveCatalogData.signs2 2
  · exact RecursiveCatalogData.signs2 3
  · exact RecursiveCatalogData.signs2 4
  · exact RecursiveCatalogData.signs2 5
  · exact RecursiveCatalogData.signs3 0
  · exact SixHarmonicPair.evaluate_pos
  · exact RecursiveCatalogData.signs3 1
  · exact RecursiveCatalogData.signs3 2
  · exact RecursiveCatalogData.signs3 3

private def group2 : Finset (Fin 103) := {40,41,42,43,44,45,48,50,51,54,55,57,58,59,61,62}

set_option maxRecDepth 50000 in
set_option maxHeartbeats 70000000 in
private theorem group2_pos (j : Fin 103) (hj : j ∈ group2) : PositiveOnBudget (axes j) (terms j) := by
  simp only [group2,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact RecursiveCatalogData.signs3 4
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactChamberDFF41.evaluate_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactChamberDFF42.evaluate_pos
  · exact RecursiveCatalogData.signs3 5
  · exact RecursiveCatalogData.signs4 0
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedProjected1.row45_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedFace0.Row48.row48_pos
  · exact RecursiveCatalogData.signs4 1
  · exact RecursiveCatalogData.signs4 2
  · exact CompactProductCrossed54.row54_pos
  · exact RecursiveCatalogData.signs4 3
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactProductDisjoint57.row57_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedProjected2.row58_pos
  · exact RecursiveCatalogData.signs4 4
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactChamberExtra61.row61_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedProjected2.row62_pos

private def group3 : Finset (Fin 103) := {64,65,66,69,70,71,72,73,75,76,77,78,79,80,81,82}

set_option maxRecDepth 50000 in
set_option maxHeartbeats 70000000 in
private theorem group3_pos (j : Fin 103) (hj : j ∈ group3) : PositiveOnBudget (axes j) (terms j) := by
  simp only [group3,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact RecursiveCatalogData.signs5 0
  · exact RecursiveCatalogData.signs5 1
  · exact RecursiveCatalogData.signs5 2
  · exact RecursiveCatalogData.signs5 3
  · exact RecursiveCatalogData.signs5 4
  · exact RecursiveCatalogData.signs5 5
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.SixChamberSlope.evaluate_pos
  · exact RecursiveCatalogData.signs6 0
  · exact RecursiveCatalogData.row75_pos
  · exact RecursiveCatalogData.signs6 1
  · exact RecursiveCatalogData.signs6 2
  · exact RecursiveCatalogData.signs6 3
  · exact RecursiveCatalogData.signs6 4
  · exact RecursiveCatalogData.signs6 5
  · exact RecursiveCatalogData.signs7 0
  · exact RecursiveCatalogData.signs7 1

private def group4 : Finset (Fin 103) := {84,85,86,93,94,95,98,99,100}

set_option maxRecDepth 50000 in
set_option maxHeartbeats 70000000 in
private theorem group4_pos (j : Fin 103) (hj : j ∈ group4) : PositiveOnBudget (axes j) (terms j) := by
  simp only [group4,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact RecursiveCatalogData.signs7 2
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedStraight3.row85_pos
  · exact RecursiveCatalogData.signs7 3
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedFace1.Row93.row93_pos
  · exact RecursiveCatalogData.signs7 4
  · exact RecursiveCatalogData.signs8 0
  · exact RecursiveCatalogData.signs8 1
  · exact RecursiveCatalogData.signs8 2
  · exact RecursiveCatalogData.signs8 3

def cases : Finset (Fin 103) := group0 ∪ group1 ∪ group2 ∪ group3 ∪ group4

theorem cases_card : cases.card = 73 := by decide +kernel

theorem evaluate_pos (j : Fin 103) (hj : j ∈ cases) : PositiveOnBudget (axes j) (terms j) := by
  simp only [cases,Finset.mem_union] at hj
  rcases hj with (((h | h) | h) | h) | h
  · exact group0_pos j h
  · exact group1_pos j h
  · exact group2_pos j h
  · exact group3_pos j h
  · exact group4_pos j h

end OMA.MDO4.RectangleRemainderSigns
