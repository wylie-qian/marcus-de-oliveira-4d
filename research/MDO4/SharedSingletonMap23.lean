import MDO4.SharedSingletonChart

/-! Reduced rational coordinates of shared-singleton chart 23. -/
namespace OMA.MDO4.SharedSingletonMap23

open SectionPolynomial (Term)
open SharedParameterSupport (joined)
open SharedSingletonChart (make checkCoordinate)

set_option maxRecDepth 96000
set_option maxHeartbeats 0

def row : Fin 11 → List (Term 4) := ![[⟨4, ![0, 0, 1, 0]⟩,
    ⟨3, ![0, 1, 0, 0]⟩,
    ⟨6, ![1, 0, 0, 0]⟩], [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0]⟩], [⟨6, ![0, 0, 0, 0]⟩], [⟨2, ![0, 0, 1, 0]⟩,
    ⟨3, ![0, 1, 0, 0]⟩,
    ⟨3, ![1, 0, 0, 0]⟩], [⟨3, ![0, 0, 0, 0]⟩], [⟨4, ![0, 0, 1, 0]⟩,
    ⟨3, ![0, 1, 0, 0]⟩], [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩], [⟨36, ![0, 0, 0, 0]⟩,
    ⟨72, ![0, 0, 1, 0]⟩,
    ⟨4, ![0, 0, 2, 0]⟩,
    ⟨72, ![0, 1, 0, 0]⟩,
    ⟨12, ![0, 1, 1, 0]⟩,
    ⟨9, ![0, 2, 0, 0]⟩,
    ⟨72, ![1, 0, 0, 0]⟩,
    ⟨24, ![1, 0, 1, 0]⟩,
    ⟨36, ![1, 1, 0, 0]⟩,
    ⟨36, ![2, 0, 0, 0]⟩], [⟨1, ![0, 0, 0, 1]⟩], [⟨36, ![0, 0, 0, 0]⟩,
    ⟨72, ![0, 0, 1, 0]⟩,
    ⟨4, ![0, 0, 2, 0]⟩,
    ⟨72, ![0, 1, 0, 0]⟩,
    ⟨12, ![0, 1, 1, 0]⟩,
    ⟨9, ![0, 2, 0, 0]⟩,
    ⟨72, ![1, 0, 0, 0]⟩], [⟨144, ![0, 0, 1, 1]⟩,
    ⟨288, ![0, 0, 2, 1]⟩,
    ⟨16, ![0, 0, 3, 1]⟩,
    ⟨108, ![0, 1, 0, 1]⟩,
    ⟨504, ![0, 1, 1, 1]⟩,
    ⟨60, ![0, 1, 2, 1]⟩,
    ⟨216, ![0, 2, 0, 1]⟩,
    ⟨72, ![0, 2, 1, 1]⟩,
    ⟨27, ![0, 3, 0, 1]⟩,
    ⟨216, ![1, 0, 0, 0]⟩,
    ⟨216, ![1, 0, 0, 1]⟩,
    ⟨432, ![1, 0, 1, 0]⟩,
    ⟨720, ![1, 0, 1, 1]⟩,
    ⟨120, ![1, 0, 2, 0]⟩,
    ⟨120, ![1, 0, 2, 1]⟩,
    ⟨432, ![1, 1, 0, 0]⟩,
    ⟨648, ![1, 1, 0, 1]⟩,
    ⟨288, ![1, 1, 1, 0]⟩,
    ⟨288, ![1, 1, 1, 1]⟩,
    ⟨162, ![1, 2, 0, 0]⟩,
    ⟨162, ![1, 2, 0, 1]⟩,
    ⟨432, ![2, 0, 0, 0]⟩,
    ⟨432, ![2, 0, 0, 1]⟩,
    ⟨288, ![2, 0, 1, 0]⟩,
    ⟨288, ![2, 0, 1, 1]⟩,
    ⟨324, ![2, 1, 0, 0]⟩,
    ⟨324, ![2, 1, 0, 1]⟩,
    ⟨216, ![3, 0, 0, 0]⟩,
    ⟨216, ![3, 0, 0, 1]⟩]]
def chart : LaurentSection.Chart 6 4 11 := make row
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0]]
  ![![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0], ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1]]

private def box : Fin 6 → Fin 4 → ℕ := ![![2, 2, 2, 0], ![2, 2, 2, 0], ![1, 2, 2, 0], ![5, 6, 6, 1], ![5, 6, 6, 2], ![16, 16, 16, 2]]
private def width : Fin 6 → ℕ := ![10, 8, 9, 27, 27, 73]

theorem positive {x y z} (h : SharedSingletonCoordinates.Parameters .bac .smallTwo .high x y z) :
    ∀ j, 0 < (chart.factor j).value (joined y z) :=
  SharedSingletonChart.positive_factors h row (by decide +kernel)

theorem represents {x y z} (h : SharedSingletonCoordinates.Parameters .bac .smallTwo .high x y z) (hx : ∀ i, 0 < x i) :
    LaurentSection.Represents chart (SharedSingletonTail.amplitudes .high x (z 0)) (joined y z) :=
  SharedSingletonChart.represents h hx chart (positive h) box width (by
    intro i
    fin_cases i <;> decide +kernel)

end OMA.MDO4.SharedSingletonMap23
