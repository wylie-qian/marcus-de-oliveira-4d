import MDO4.SharedSingletonChart

/-! Reduced rational coordinates of shared-singleton chart 20. -/
namespace OMA.MDO4.SharedSingletonMap20

open SectionPolynomial (Term)
open SharedParameterSupport (joined)
open SharedSingletonChart (make checkCoordinate)

set_option maxRecDepth 96000
set_option maxHeartbeats 0

def row : Fin 10 → List (Term 4) := ![[⟨1, ![0, 0, 1, 0]⟩,
    ⟨2, ![0, 1, 0, 0]⟩], [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0]⟩], [⟨2, ![0, 0, 0, 0]⟩], [⟨1, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0]⟩], [⟨1, ![0, 0, 1, 0]⟩], [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩], [⟨4, ![0, 0, 0, 0]⟩,
    ⟨8, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 2, 0]⟩,
    ⟨8, ![0, 1, 0, 0]⟩,
    ⟨4, ![0, 1, 1, 0]⟩,
    ⟨4, ![0, 2, 0, 0]⟩,
    ⟨8, ![1, 0, 0, 0]⟩,
    ⟨6, ![1, 0, 1, 0]⟩,
    ⟨8, ![1, 1, 0, 0]⟩,
    ⟨4, ![2, 0, 0, 0]⟩], [⟨1, ![0, 0, 0, 1]⟩], [⟨4, ![0, 0, 0, 0]⟩,
    ⟨8, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 2, 0]⟩,
    ⟨8, ![0, 1, 0, 0]⟩,
    ⟨8, ![1, 0, 0, 0]⟩,
    ⟨6, ![1, 0, 1, 0]⟩,
    ⟨4, ![1, 1, 0, 0]⟩,
    ⟨4, ![2, 0, 0, 0]⟩], [⟨4, ![0, 0, 1, 1]⟩,
    ⟨8, ![0, 0, 2, 1]⟩,
    ⟨1, ![0, 0, 3, 1]⟩,
    ⟨8, ![0, 1, 0, 0]⟩,
    ⟨8, ![0, 1, 0, 1]⟩,
    ⟨16, ![0, 1, 1, 0]⟩,
    ⟨24, ![0, 1, 1, 1]⟩,
    ⟨6, ![0, 1, 2, 0]⟩,
    ⟨6, ![0, 1, 2, 1]⟩,
    ⟨16, ![0, 2, 0, 0]⟩,
    ⟨16, ![0, 2, 0, 1]⟩,
    ⟨12, ![0, 2, 1, 0]⟩,
    ⟨12, ![0, 2, 1, 1]⟩,
    ⟨8, ![0, 3, 0, 0]⟩,
    ⟨8, ![0, 3, 0, 1]⟩,
    ⟨8, ![1, 0, 1, 1]⟩,
    ⟨6, ![1, 0, 2, 1]⟩,
    ⟨16, ![1, 1, 0, 0]⟩,
    ⟨16, ![1, 1, 0, 1]⟩,
    ⟨16, ![1, 1, 1, 0]⟩,
    ⟨20, ![1, 1, 1, 1]⟩,
    ⟨16, ![1, 2, 0, 0]⟩,
    ⟨16, ![1, 2, 0, 1]⟩,
    ⟨4, ![2, 0, 1, 1]⟩,
    ⟨8, ![2, 1, 0, 0]⟩,
    ⟨8, ![2, 1, 0, 1]⟩]]
def chart : LaurentSection.Chart 6 4 10 := make row
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 1, 0, 1, 0]]
  ![![0, 1, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 1, 0, 0, 1, 0, 0], ![0, 1, 1, 0, 0, 0, 0, 0, 0, 1]]

private def box : Fin 6 → Fin 4 → ℕ := ![![1, 2, 2, 0], ![2, 2, 2, 0], ![1, 1, 2, 0], ![5, 5, 6, 1], ![5, 5, 6, 2], ![15, 16, 16, 2]]
private def width : Fin 6 → ℕ := ![6, 5, 5, 17, 17, 47]

theorem positive {x y z} (h : SharedSingletonCoordinates.Parameters .bac .smallOne .high x y z) :
    ∀ j, 0 < (chart.factor j).value (joined y z) :=
  SharedSingletonChart.positive_factors h row (by decide +kernel)

theorem represents {x y z} (h : SharedSingletonCoordinates.Parameters .bac .smallOne .high x y z) (hx : ∀ i, 0 < x i) :
    LaurentSection.Represents chart (SharedSingletonTail.amplitudes .high x (z 0)) (joined y z) :=
  SharedSingletonChart.represents h hx chart (positive h) box width (by
    intro i
    fin_cases i <;> decide +kernel)

end OMA.MDO4.SharedSingletonMap20
