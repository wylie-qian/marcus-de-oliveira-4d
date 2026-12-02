import MDO4.SharedSingletonChart

/-! Reduced rational coordinates of shared-singleton chart 13. -/
namespace OMA.MDO4.SharedSingletonMap13

open SectionPolynomial (Term)
open SharedParameterSupport (joined)
open SharedSingletonChart (make checkCoordinate)

set_option maxRecDepth 96000
set_option maxHeartbeats 0

def row : Fin 13 → List (Term 4) := ![[⟨2, ![0, 0, 1, 0]⟩,
    ⟨3, ![0, 1, 0, 0]⟩,
    ⟨3, ![1, 0, 0, 0]⟩], [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0]⟩], [⟨3, ![0, 0, 0, 0]⟩], [⟨4, ![0, 0, 1, 0]⟩,
    ⟨3, ![0, 1, 0, 0]⟩], [⟨6, ![0, 0, 0, 0]⟩], [⟨4, ![0, 0, 1, 0]⟩,
    ⟨3, ![0, 1, 0, 0]⟩,
    ⟨6, ![1, 0, 0, 0]⟩], [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩], [⟨9, ![0, 0, 0, 0]⟩,
    ⟨18, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 2, 0]⟩,
    ⟨18, ![0, 1, 0, 0]⟩,
    ⟨18, ![1, 0, 0, 0]⟩], [⟨36, ![0, 0, 0, 0]⟩,
    ⟨72, ![0, 0, 1, 0]⟩,
    ⟨4, ![0, 0, 2, 0]⟩,
    ⟨72, ![0, 1, 0, 0]⟩,
    ⟨12, ![0, 1, 1, 0]⟩,
    ⟨9, ![0, 2, 0, 0]⟩,
    ⟨72, ![1, 0, 0, 0]⟩], [⟨72, ![0, 0, 1, 0]⟩,
    ⟨72, ![0, 0, 1, 1]⟩,
    ⟨144, ![0, 0, 2, 0]⟩,
    ⟨144, ![0, 0, 2, 1]⟩,
    ⟨8, ![0, 0, 3, 0]⟩,
    ⟨8, ![0, 0, 3, 1]⟩,
    ⟨54, ![0, 1, 0, 0]⟩,
    ⟨108, ![0, 1, 0, 1]⟩,
    ⟨252, ![0, 1, 1, 0]⟩,
    ⟨360, ![0, 1, 1, 1]⟩,
    ⟨6, ![0, 1, 2, 0]⟩,
    ⟨36, ![0, 1, 2, 1]⟩,
    ⟨108, ![0, 2, 0, 0]⟩,
    ⟨216, ![0, 2, 0, 1]⟩,
    ⟨54, ![0, 2, 1, 1]⟩,
    ⟨27, ![0, 3, 0, 1]⟩,
    ⟨108, ![1, 0, 0, 0]⟩,
    ⟨108, ![1, 0, 0, 1]⟩,
    ⟨360, ![1, 0, 1, 0]⟩,
    ⟨360, ![1, 0, 1, 1]⟩,
    ⟨12, ![1, 0, 2, 0]⟩,
    ⟨12, ![1, 0, 2, 1]⟩,
    ⟨324, ![1, 1, 0, 0]⟩,
    ⟨432, ![1, 1, 0, 1]⟩,
    ⟨36, ![1, 1, 1, 1]⟩,
    ⟨27, ![1, 2, 0, 1]⟩,
    ⟨216, ![2, 0, 0, 0]⟩,
    ⟨216, ![2, 0, 0, 1]⟩], [⟨1, ![0, 1, 0, 0]⟩], [⟨18, ![0, 0, 0, 0]⟩,
    ⟨36, ![0, 0, 1, 0]⟩,
    ⟨10, ![0, 0, 2, 0]⟩,
    ⟨36, ![0, 1, 0, 0]⟩,
    ⟨18, ![0, 1, 1, 0]⟩,
    ⟨9, ![0, 2, 0, 0]⟩,
    ⟨36, ![1, 0, 0, 0]⟩,
    ⟨12, ![1, 0, 1, 0]⟩,
    ⟨9, ![1, 1, 0, 0]⟩], [⟨9, ![0, 0, 0, 0]⟩]]
def chart : LaurentSection.Chart 6 4 13 := make row
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0]]
  ![![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]]

private def box : Fin 6 → Fin 4 → ℕ := ![![2, 2, 2, 0], ![1, 2, 2, 0], ![2, 2, 2, 0], ![11, 12, 12, 2], ![0, 0, 0, 0], ![10, 12, 12, 1]]
private def width : Fin 6 → ℕ := ![8, 9, 10, 52, 2, 51]

theorem positive {x y z} (h : SharedSingletonCoordinates.Parameters .acb .smallTwo .middle x y z) :
    ∀ j, 0 < (chart.factor j).value (joined y z) :=
  SharedSingletonChart.positive_factors h row (by decide +kernel)

theorem represents {x y z} (h : SharedSingletonCoordinates.Parameters .acb .smallTwo .middle x y z) (hx : ∀ i, 0 < x i) :
    LaurentSection.Represents chart (SharedSingletonTail.amplitudes .middle x (z 0)) (joined y z) :=
  SharedSingletonChart.represents h hx chart (positive h) box width (by
    intro i
    fin_cases i <;> decide +kernel)

end OMA.MDO4.SharedSingletonMap13
