import MDO4.CompactOrdinarySigns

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
  · exact SixPrincipalRow0.evaluate_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedFace0.Row3.row3_pos
  · exact SixPrincipalDFFCap.evaluate_pos
  · exact SixPrincipalRow7.evaluate_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.SixCrossedRow8.evaluate_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedStraight1.row9_pos
  · exact from_principal 11 1 5 (by decide +kernel) (by decide +kernel)
  · exact from_principal 12 0 1 (by decide +kernel) (by decide +kernel)
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedFace2.Row13.row13_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedProjected0.row14_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedFace0.Row15.row15_pos
  · exact from_principal 16 0 1 (by decide +kernel) (by decide +kernel)
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedProjected0.row17_pos
  · exact from_principal 18 0 1 (by decide +kernel) (by decide +kernel)
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedStraight0.row19_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedFace2.Row20.row20_pos

private def group1 : Finset (Fin 103) := {21,22,23,25,26,27,29,30,31,32,33,34,35,36,37,39}

set_option maxRecDepth 50000 in
set_option maxHeartbeats 70000000 in
private theorem group1_pos (j : Fin 103) (hj : j ∈ group1) : PositiveOnBudget (axes j) (terms j) := by
  simp only [group1,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactChamberSingleton.evaluate_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.SixMixedCap.evaluate_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedStraight0.row23_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedFace2.Row25.row25_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.SixChamberCompression.evaluate_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedFace0.Row27.row27_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedProjected0.row29_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedProjected1.row30_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedStraight0.row31_pos
  · exact from_principal 32 0 1 (by decide +kernel) (by decide +kernel)
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactChamberDFF33.evaluate_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedProjected1.row34_pos
  · exact SixHarmonicPair.evaluate_pos
  · exact from_principal 36 0 1 (by decide +kernel) (by decide +kernel)
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactChamberDFF37.evaluate_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedStraight0.row39_pos

private def group2 : Finset (Fin 103) := {40,41,42,43,44,45,48,50,51,54,55,57,58,59,61,62}

set_option maxRecDepth 50000 in
set_option maxHeartbeats 70000000 in
private theorem group2_pos (j : Fin 103) (hj : j ∈ group2) : PositiveOnBudget (axes j) (terms j) := by
  simp only [group2,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedStraight0.row40_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactChamberDFF41.evaluate_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactChamberDFF42.evaluate_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedStraight1.row43_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedStraight0.row44_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedProjected1.row45_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedFace0.Row48.row48_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedProjected2.row50_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedFace3.Row51.row51_pos
  · exact CompactProductCrossed54.row54_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedStraight0.row55_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactProductDisjoint57.row57_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedProjected2.row58_pos
  · exact from_coefficients 59 (by decide +kernel)
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactChamberExtra61.row61_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedProjected2.row62_pos

private def group3 : Finset (Fin 103) := {64,65,66,69,70,71,72,73,75,76,77,78,79,80,81,82}

set_option maxRecDepth 50000 in
set_option maxHeartbeats 70000000 in
private theorem group3_pos (j : Fin 103) (hj : j ∈ group3) : PositiveOnBudget (axes j) (terms j) := by
  simp only [group3,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact from_coefficients 64 (by decide +kernel)
  · exact from_coefficients 65 (by decide +kernel)
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedFace4.Row66.row66_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedStraight1.row69_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedStraight1.row70_pos
  · exact CompactCheckedStraight0.row71_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.SixChamberSlope.evaluate_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedFace4.Row73.row73_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactChamberExtra75.row75_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactChamber76.row76_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedStraight0.row77_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedStraight2.row78_pos
  · exact CompactCheckedStraight2.row79_pos
  · exact CompactCheckedStraight0.row80_pos
  · exact from_coefficients 81 (by decide +kernel)
  · exact from_coefficients 82 (by decide +kernel)

private def group4 : Finset (Fin 103) := {84,85,86,93,94,95,98,99,100}

set_option maxRecDepth 50000 in
set_option maxHeartbeats 70000000 in
private theorem group4_pos (j : Fin 103) (hj : j ∈ group4) : PositiveOnBudget (axes j) (terms j) := by
  simp only [group4,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedStraight2.row84_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedStraight3.row85_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedStraight3.row86_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedFace1.Row93.row93_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedStraight0.row94_pos
  · exact from_coefficients 95 (by decide +kernel)
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedStraight3.row98_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedFace2.Row99.row99_pos
  · exact CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedStraight0.row100_pos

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
