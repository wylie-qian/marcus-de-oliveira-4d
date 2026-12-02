import MDO4.SixSectionPositivity
import MDO4.SixFaceBudget
import MDO4.SixChamberStraight
import MDO4.SixChamberProjected
import MDO4.SixChamberExtra
import MDO4.SixChamberDisjoint
import MDO4.SixChamberCrossed
import MDO4.SixPrincipalRow0
import MDO4.SixPrincipalRow7
import MDO4.SixChamberCompression
import MDO4.SixHarmonicPair
import MDO4.SixChamberSlope
import MDO4.SixProjectedDFF33
import MDO4.SixProjectedDFF37
import MDO4.SixProjectedDFF42
import MDO4.SixCrossedRow8
import MDO4.SixTwoSingletonBernstein
import MDO4.SixDoubleCap
import MDO4.SixMixedCap
import MDO4.SixPrincipalDFFCap

/-! Genuine unitary budget signs available for the six-axis matching factors. -/
namespace OMA.MDO4.SixSignCases

open SixSectionData (axes terms)
open SectionFactorBudget (PositiveOnBudget)

def cases : Finset (Fin 103) := SixSectionPositivity.cases ∪ SixFaceBudget.cases ∪
  SixChamberStraight.cases ∪ SixChamberProjected.cases ∪ SixChamberExtra.cases ∪
    {0,4,7,8,21,22,26,33,35,37,41,42,54,57,72}

theorem cases_card : cases.card = 88 := by decide +kernel

theorem evaluate_pos (j : Fin 103) (hj : j ∈ cases) : PositiveOnBudget (axes j) (terms j) := by
  simp only [cases, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with ((((h | h) | h) | h) | h) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact SixSectionPositivity.evaluate_pos j h
  · exact SixFaceBudget.evaluate_pos j h
  · exact SixChamberStraight.evaluate_pos j h
  · exact SixChamberProjected.evaluate_pos j h
  · exact SixChamberExtra.evaluate_pos j h
  · exact SixPrincipalRow0.evaluate_pos
  · exact SixPrincipalDFFCap.evaluate_pos
  · exact SixPrincipalRow7.evaluate_pos
  · exact SixCrossedRow8.evaluate_pos
  · exact SixTwoSingletonBernstein.evaluate_pos
  · exact SixMixedCap.evaluate_pos
  · exact SixChamberCompression.evaluate_pos
  · exact SixProjectedDFF33.evaluate_pos
  · exact SixHarmonicPair.evaluate_pos
  · exact SixProjectedDFF37.evaluate_pos
  · exact SixDoubleCap.evaluate_pos
  · exact SixProjectedDFF42.evaluate_pos
  · exact SixChamberCrossed.evaluate_pos
  · exact SixChamberDisjoint.evaluate_pos
  · exact SixChamberSlope.evaluate_pos

end OMA.MDO4.SixSignCases
