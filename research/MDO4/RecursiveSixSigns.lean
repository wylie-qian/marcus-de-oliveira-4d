import MDO4.RecursiveSixSigns0
import MDO4.RecursiveSixSigns1
import MDO4.RecursiveSixSigns2

/-! The seed-free recursive signs used by the ordinary dispatcher. -/

namespace OMA.MDO4.RecursiveSixSigns

open RecursiveSectionProgram
open SectionPolynomial (Term)
open SectionFactorBudget (PositiveOnBudget)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0

def cases : Finset (Fin 103) := {13,15,19,20,23,25,27,30,31,39,51,66,73,99}

theorem evaluate_pos (j : Fin 103) (hj : j ∈ cases) :
    PositiveOnBudget (SixSectionData.axes j) (SixSectionData.terms j) := by
  simp only [cases, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row6_13_pos
  · exact row6_15_pos
  · exact row6_19_pos
  · exact row6_20_pos
  · exact row6_23_pos
  · exact row6_25_pos
  · exact row6_27_pos
  · exact row6_30_pos
  · exact row6_31_pos
  · exact row6_39_pos
  · exact row6_51_pos
  · exact row6_66_pos
  · exact row6_73_pos
  · exact row6_99_pos

end OMA.MDO4.RecursiveSixSigns
