import MDO4.SixSectionPositivity
import MDO4.CompactChamberStraight
import MDO4.CompactChamberProjected
import MDO4.CompactChamberFace
import MDO4.CompactChamberExtra61
import MDO4.CompactChamberExtra75
import MDO4.CompactProductCrossed54
import MDO4.CompactProductDisjoint57
import MDO4.CompactChamberDFF33
import MDO4.CompactChamberDFF37
import MDO4.CompactChamberDFF41
import MDO4.CompactChamberDFF42
import MDO4.CompactChamberSingleton
import MDO4.SixPrincipalRow0
import MDO4.SixPrincipalRow7
import MDO4.SixPrincipalDFFCap
import MDO4.SixCrossedRow8
import MDO4.SixMixedCap
import MDO4.SixChamberCompression
import MDO4.SixHarmonicPair
import MDO4.SixChamberSlope

/-! Strict unitary budget signs for the 88 ordinary six-axis sections. -/

namespace OMA.MDO4.CompactChamberSigns

open SixSectionData (axes terms)
open SectionFactorBudget (PositiveOnBudget)

def cases : Finset (Fin 103) := SixSectionPositivity.cases ∪ CompactChamberFace.cases ∪
  CompactChamberStraight.cases ∪ CompactChamberProjected.cases ∪
  {0, 4, 7, 8, 21, 22, 26, 33, 35, 37, 41, 42, 54, 57, 61, 72, 75}

theorem cases_card : cases.card = 88 := by decide +kernel

/-- Each ordinary row is strictly positive on its genuine closed-orthant budget. -/
theorem evaluate_pos (j : Fin 103) (hj : j ∈ cases) : PositiveOnBudget (axes j) (terms j) := by
  simp only [cases, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with (((h | h) | h) | h) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact SixSectionPositivity.evaluate_pos j h
  · exact CompactChamberFace.evaluate_pos j h
  · exact CompactChamberStraight.evaluate_pos j h
  · exact CompactChamberProjected.evaluate_pos j h
  · exact SixPrincipalRow0.evaluate_pos
  · exact SixPrincipalDFFCap.evaluate_pos
  · exact SixPrincipalRow7.evaluate_pos
  · exact SixCrossedRow8.evaluate_pos
  · exact CompactChamberSingleton.evaluate_pos
  · exact SixMixedCap.evaluate_pos
  · exact SixChamberCompression.evaluate_pos
  · exact CompactChamberDFF33.evaluate_pos
  · exact SixHarmonicPair.evaluate_pos
  · exact CompactChamberDFF37.evaluate_pos
  · exact CompactChamberDFF41.evaluate_pos
  · exact CompactChamberDFF42.evaluate_pos
  · exact CompactProductCrossed54.row54_pos
  · exact CompactProductDisjoint57.row57_pos
  · exact CompactChamberExtra61.row61_pos
  · exact SixChamberSlope.evaluate_pos
  · exact CompactChamberExtra75.row75_pos

end OMA.MDO4.CompactChamberSigns
