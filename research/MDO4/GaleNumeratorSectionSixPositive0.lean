import MDO4.GaleNumeratorSectionSix

/-! Exact packed comparisons and real identities for a group of six-axis rows. -/
namespace OMA.MDO4.GaleNumeratorSection.Six.Positive0

open GaleHeightNumerator (numerator)
open GaleMatchingCoordinates (extend)
open SixSectionData (axes terms)

set_option maxRecDepth 36000
set_option maxHeartbeats 0

def cases : Finset (Fin 103) := {53, 59, 60, 64, 65}

private theorem bounds53 : boundsCheck 53 = true := by decide +kernel
private theorem compare53_0 : projectionCheck 53 0 = true := by decide +kernel
private theorem compare53_1 : projectionCheck 53 1 = true := by decide +kernel
private theorem compare53_2 : projectionCheck 53 2 = true := by decide +kernel
private theorem compare53_3 : projectionCheck 53 3 = true := by decide +kernel

private theorem bounds59 : boundsCheck 59 = true := by decide +kernel
private theorem compare59_0 : projectionCheck 59 0 = true := by decide +kernel
private theorem compare59_1 : projectionCheck 59 1 = true := by decide +kernel
private theorem compare59_2 : projectionCheck 59 2 = true := by decide +kernel
private theorem compare59_3 : projectionCheck 59 3 = true := by decide +kernel

private theorem bounds60 : boundsCheck 60 = true := by decide +kernel
private theorem compare60_0 : projectionCheck 60 0 = true := by decide +kernel
private theorem compare60_1 : projectionCheck 60 1 = true := by decide +kernel
private theorem compare60_2 : projectionCheck 60 2 = true := by decide +kernel
private theorem compare60_3 : projectionCheck 60 3 = true := by decide +kernel

private theorem bounds64 : boundsCheck 64 = true := by decide +kernel
private theorem compare64_0 : projectionCheck 64 0 = true := by decide +kernel
private theorem compare64_1 : projectionCheck 64 1 = true := by decide +kernel
private theorem compare64_2 : projectionCheck 64 2 = true := by decide +kernel
private theorem compare64_3 : projectionCheck 64 3 = true := by decide +kernel

private theorem bounds65 : boundsCheck 65 = true := by decide +kernel
private theorem compare65_0 : projectionCheck 65 0 = true := by decide +kernel
private theorem compare65_1 : projectionCheck 65 1 = true := by decide +kernel
private theorem compare65_2 : projectionCheck 65 2 = true := by decide +kernel
private theorem compare65_3 : projectionCheck 65 3 = true := by decide +kernel

private theorem bounds (j : Fin 103) (hj : j ∈ cases) : boundsCheck j = true := by
  simp only [cases, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · exact bounds53
  · exact bounds59
  · exact bounds60
  · exact bounds64
  · exact bounds65

private theorem projections (j : Fin 103) (hj : j ∈ cases) (r : Fin 4) :
    projectionCheck j r = true := by
  simp only [cases, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl <;> fin_cases r
  · exact compare53_0
  · exact compare53_1
  · exact compare53_2
  · exact compare53_3
  · exact compare59_0
  · exact compare59_1
  · exact compare59_2
  · exact compare59_3
  · exact compare60_0
  · exact compare60_1
  · exact compare60_2
  · exact compare60_3
  · exact compare64_0
  · exact compare64_1
  · exact compare64_2
  · exact compare64_3
  · exact compare65_0
  · exact compare65_1
  · exact compare65_2
  · exact compare65_3

/-- Every real point on each certified six-axis section has the same signed numerator identity. -/
theorem identity (j : Fin 103) (hj : j ∈ cases) (x : Fin 6 → ℝ) :
    numerator (sectionGap (axes j) x) =
      (-12:ℝ)*12^10*extend (sectionGap (axes j) x) 2*SectionPolynomial.value x (terms j) :=
  identity_of_split_checks j (bounds j hj) (projections j hj) x

end OMA.MDO4.GaleNumeratorSection.Six.Positive0
