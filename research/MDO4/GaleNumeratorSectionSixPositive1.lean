import MDO4.GaleNumeratorSectionSix

/-! Exact packed comparisons and real identities for a group of six-axis rows. -/
namespace OMA.MDO4.GaleNumeratorSection.Six.Positive1

open GaleHeightNumerator (numerator)
open GaleMatchingCoordinates (extend)
open SixSectionData (axes terms)

set_option maxRecDepth 36000
set_option maxHeartbeats 0

def cases : Finset (Fin 103) := {68, 81, 82, 83, 95}

private theorem bounds68 : boundsCheck 68 = true := by decide +kernel
private theorem compare68_0 : projectionCheck 68 0 = true := by decide +kernel
private theorem compare68_1 : projectionCheck 68 1 = true := by decide +kernel
private theorem compare68_2 : projectionCheck 68 2 = true := by decide +kernel
private theorem compare68_3 : projectionCheck 68 3 = true := by decide +kernel

private theorem bounds81 : boundsCheck 81 = true := by decide +kernel
private theorem compare81_0 : projectionCheck 81 0 = true := by decide +kernel
private theorem compare81_1 : projectionCheck 81 1 = true := by decide +kernel
private theorem compare81_2 : projectionCheck 81 2 = true := by decide +kernel
private theorem compare81_3 : projectionCheck 81 3 = true := by decide +kernel

private theorem bounds82 : boundsCheck 82 = true := by decide +kernel
private theorem compare82_0 : projectionCheck 82 0 = true := by decide +kernel
private theorem compare82_1 : projectionCheck 82 1 = true := by decide +kernel
private theorem compare82_2 : projectionCheck 82 2 = true := by decide +kernel
private theorem compare82_3 : projectionCheck 82 3 = true := by decide +kernel

private theorem bounds83 : boundsCheck 83 = true := by decide +kernel
private theorem compare83_0 : projectionCheck 83 0 = true := by decide +kernel
private theorem compare83_1 : projectionCheck 83 1 = true := by decide +kernel
private theorem compare83_2 : projectionCheck 83 2 = true := by decide +kernel
private theorem compare83_3 : projectionCheck 83 3 = true := by decide +kernel

private theorem bounds95 : boundsCheck 95 = true := by decide +kernel
private theorem compare95_0 : projectionCheck 95 0 = true := by decide +kernel
private theorem compare95_1 : projectionCheck 95 1 = true := by decide +kernel
private theorem compare95_2 : projectionCheck 95 2 = true := by decide +kernel
private theorem compare95_3 : projectionCheck 95 3 = true := by decide +kernel

private theorem bounds (j : Fin 103) (hj : j ∈ cases) : boundsCheck j = true := by
  simp only [cases, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · exact bounds68
  · exact bounds81
  · exact bounds82
  · exact bounds83
  · exact bounds95

private theorem projections (j : Fin 103) (hj : j ∈ cases) (r : Fin 4) :
    projectionCheck j r = true := by
  simp only [cases, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl <;> fin_cases r
  · exact compare68_0
  · exact compare68_1
  · exact compare68_2
  · exact compare68_3
  · exact compare81_0
  · exact compare81_1
  · exact compare81_2
  · exact compare81_3
  · exact compare82_0
  · exact compare82_1
  · exact compare82_2
  · exact compare82_3
  · exact compare83_0
  · exact compare83_1
  · exact compare83_2
  · exact compare83_3
  · exact compare95_0
  · exact compare95_1
  · exact compare95_2
  · exact compare95_3

/-- Every real point on each certified six-axis section has the same signed numerator identity. -/
theorem identity (j : Fin 103) (hj : j ∈ cases) (x : Fin 6 → ℝ) :
    numerator (sectionGap (axes j) x) =
      (-12:ℝ)*12^10*extend (sectionGap (axes j) x) 2*SectionPolynomial.value x (terms j) :=
  identity_of_split_checks j (bounds j hj) (projections j hj) x

end OMA.MDO4.GaleNumeratorSection.Six.Positive1
