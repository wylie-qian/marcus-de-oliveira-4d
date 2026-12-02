import MDO4.SharedSingletonChart

/-! Reduced rational coordinates of shared-singleton chart 15. -/
namespace OMA.MDO4.SharedSingletonMap15

open SectionPolynomial (Term)
open SharedParameterSupport (joined)
open SharedSingletonChart (make checkCoordinate)

set_option maxRecDepth 96000
set_option maxHeartbeats 0

def row : Fin 5 → List (Term 4) := ![[⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0]⟩], [⟨1, ![0, 0, 1, 0]⟩], [⟨1, ![0, 0, 0, 0]⟩,
    ⟨2, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0]⟩], [⟨1, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0]⟩], [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨2, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0]⟩,
    ⟨2, ![1, 0, 1, 0]⟩,
    ⟨1, ![1, 1, 0, 0]⟩]]
def chart : LaurentSection.Chart 6 4 5 := make row
  ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]
  ![![0, 0, 0, 0, 0], ![1, 0, 1, 0, 0], ![1, 0, 1, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]

private def box : Fin 6 → Fin 4 → ℕ := ![![1, 0, 0, 0], ![1, 1, 2, 0], ![1, 2, 2, 0], ![3, 3, 3, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]]
private def width : Fin 6 → ℕ := ![3, 5, 6, 11, 2, 2]

theorem positive {x y z} (h : SharedSingletonCoordinates.Parameters .acb .large .low x y z) :
    ∀ j, 0 < (chart.factor j).value (joined y z) :=
  SharedSingletonChart.positive_factors h row (by decide +kernel)

theorem represents {x y z} (h : SharedSingletonCoordinates.Parameters .acb .large .low x y z) (hx : ∀ i, 0 < x i) :
    LaurentSection.Represents chart (SharedSingletonTail.amplitudes .low x (z 0)) (joined y z) :=
  SharedSingletonChart.represents h hx chart (positive h) box width (by
    intro i
    fin_cases i <;> decide +kernel)

end OMA.MDO4.SharedSingletonMap15
