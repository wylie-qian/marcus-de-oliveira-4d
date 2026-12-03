import MDO4.GaleNumeratorSectionSix

/-! Exact packed comparisons and real identities for a group of six-axis rows. -/
namespace OMA.MDO4.GaleNumeratorSection.Six.Mixed

open GaleHeightNumerator (numerator)
open GaleMatchingCoordinates (extend)
open SixSectionData (axes terms)

set_option maxRecDepth 36000
set_option maxHeartbeats 0

def cases : Finset (Fin 103) := {0, 87, 102}

private theorem bounds0 : boundsCheck 0 = true := by decide +kernel
private theorem compare0_0 : projectionCheck 0 0 = true := by decide +kernel
private theorem compare0_1 : projectionCheck 0 1 = true := by decide +kernel
private theorem compare0_2 : projectionCheck 0 2 = true := by decide +kernel
private theorem compare0_3 : projectionCheck 0 3 = true := by decide +kernel

private theorem bounds87 : boundsCheck 87 = true := by decide +kernel
private theorem compare87_0 : projectionCheck 87 0 = true := by decide +kernel
private theorem compare87_1 : projectionCheck 87 1 = true := by decide +kernel
private theorem compare87_2 : projectionCheck 87 2 = true := by decide +kernel
private theorem compare87_3 : projectionCheck 87 3 = true := by decide +kernel

private theorem bounds102 : boundsCheck 102 = true := by decide +kernel
private theorem compare102_0 : projectionCheck 102 0 = true := by decide +kernel
private theorem compare102_1 : projectionCheck 102 1 = true := by decide +kernel
private theorem compare102_2 : projectionCheck 102 2 = true := by decide +kernel
private theorem compare102_3 : projectionCheck 102 3 = true := by decide +kernel

private theorem bounds (j : Fin 103) (hj : j ∈ cases) : boundsCheck j = true := by
  simp only [cases, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · exact bounds0
  · exact bounds87
  · exact bounds102

private theorem projections (j : Fin 103) (hj : j ∈ cases) (r : Fin 4) :
    projectionCheck j r = true := by
  simp only [cases, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl <;> fin_cases r
  · exact compare0_0
  · exact compare0_1
  · exact compare0_2
  · exact compare0_3
  · exact compare87_0
  · exact compare87_1
  · exact compare87_2
  · exact compare87_3
  · exact compare102_0
  · exact compare102_1
  · exact compare102_2
  · exact compare102_3

/-- Every real point on each certified six-axis section has the same signed numerator identity. -/
theorem identity (j : Fin 103) (hj : j ∈ cases) (x : Fin 6 → ℝ) :
    numerator (sectionGap (axes j) x) =
      (-12:ℝ)*12^10*extend (sectionGap (axes j) x) 2*SectionPolynomial.value x (terms j) :=
  identity_of_split_checks j (bounds j hj) (projections j hj) x

end OMA.MDO4.GaleNumeratorSection.Six.Mixed
