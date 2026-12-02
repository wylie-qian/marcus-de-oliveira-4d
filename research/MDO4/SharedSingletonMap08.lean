import MDO4.SharedSingletonChart

/-! Reduced rational coordinates of shared-singleton chart 8. -/
namespace OMA.MDO4.SharedSingletonMap08

open SectionPolynomial (Term)
open SharedParameterSupport (joined)
open SharedSingletonChart (make checkCoordinate)

set_option maxRecDepth 96000
set_option maxHeartbeats 0

def row : Fin 8 → List (Term 4) := ![[⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0]⟩], [⟨1, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0]⟩], [⟨1, ![0, 0, 0, 0]⟩,
    ⟨2, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0]⟩], [⟨1, ![0, 0, 1, 0]⟩], [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩], [⟨1, ![0, 0, 0, 0]⟩,
    ⟨3, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 2, 0]⟩,
    ⟨2, ![0, 1, 0, 0]⟩,
    ⟨2, ![0, 1, 1, 0]⟩,
    ⟨1, ![0, 2, 0, 0]⟩,
    ⟨2, ![1, 0, 0, 0]⟩,
    ⟨6, ![1, 0, 1, 0]⟩,
    ⟨4, ![1, 0, 2, 0]⟩,
    ⟨4, ![1, 1, 0, 0]⟩,
    ⟨6, ![1, 1, 1, 0]⟩,
    ⟨2, ![1, 2, 0, 0]⟩,
    ⟨1, ![2, 0, 0, 0]⟩,
    ⟨3, ![2, 0, 1, 0]⟩,
    ⟨2, ![2, 0, 2, 0]⟩,
    ⟨2, ![2, 1, 0, 0]⟩,
    ⟨3, ![2, 1, 1, 0]⟩,
    ⟨1, ![2, 2, 0, 0]⟩], [⟨1, ![0, 0, 0, 1]⟩], [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨2, ![0, 0, 1, 0]⟩,
    ⟨3, ![0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0]⟩,
    ⟨1, ![0, 0, 2, 1]⟩,
    ⟨2, ![0, 1, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 1]⟩,
    ⟨2, ![0, 1, 1, 0]⟩,
    ⟨2, ![0, 1, 1, 1]⟩,
    ⟨1, ![0, 2, 0, 0]⟩,
    ⟨1, ![0, 2, 0, 1]⟩,
    ⟨2, ![1, 0, 0, 0]⟩,
    ⟨2, ![1, 0, 0, 1]⟩,
    ⟨6, ![1, 0, 1, 0]⟩,
    ⟨6, ![1, 0, 1, 1]⟩,
    ⟨4, ![1, 0, 2, 0]⟩,
    ⟨4, ![1, 0, 2, 1]⟩,
    ⟨4, ![1, 1, 0, 0]⟩,
    ⟨4, ![1, 1, 0, 1]⟩,
    ⟨6, ![1, 1, 1, 0]⟩,
    ⟨6, ![1, 1, 1, 1]⟩,
    ⟨2, ![1, 2, 0, 0]⟩,
    ⟨2, ![1, 2, 0, 1]⟩,
    ⟨1, ![2, 0, 0, 0]⟩,
    ⟨1, ![2, 0, 0, 1]⟩,
    ⟨3, ![2, 0, 1, 0]⟩,
    ⟨3, ![2, 0, 1, 1]⟩,
    ⟨2, ![2, 0, 2, 0]⟩,
    ⟨2, ![2, 0, 2, 1]⟩,
    ⟨2, ![2, 1, 0, 0]⟩,
    ⟨2, ![2, 1, 0, 1]⟩,
    ⟨3, ![2, 1, 1, 0]⟩,
    ⟨3, ![2, 1, 1, 1]⟩,
    ⟨1, ![2, 2, 0, 0]⟩,
    ⟨1, ![2, 2, 0, 1]⟩]]
def chart : LaurentSection.Chart 6 4 8 := make row
  ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1, 0, 0]]
  ![![0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0], ![1, 0, 1, 1, 0, 0, 0, 0], ![1, 0, 1, 1, 0, 0, 1, 0], ![1, 0, 1, 0, 0, 0, 0, 1]]

private def box : Fin 6 → Fin 4 → ℕ := ![![1, 0, 0, 0], ![1, 2, 2, 0], ![1, 1, 2, 0], ![4, 4, 5, 1], ![4, 4, 5, 2], ![10, 10, 10, 2]]
private def width : Fin 6 → ℕ := ![3, 6, 5, 15, 15, 34]

theorem positive {x y z} (h : SharedSingletonCoordinates.Parameters .abc .large .high x y z) :
    ∀ j, 0 < (chart.factor j).value (joined y z) :=
  SharedSingletonChart.positive_factors h row (by decide +kernel)

theorem represents {x y z} (h : SharedSingletonCoordinates.Parameters .abc .large .high x y z) (hx : ∀ i, 0 < x i) :
    LaurentSection.Represents chart (SharedSingletonTail.amplitudes .high x (z 0)) (joined y z) :=
  SharedSingletonChart.represents h hx chart (positive h) box width (by
    intro i
    fin_cases i <;> decide +kernel)

end OMA.MDO4.SharedSingletonMap08
