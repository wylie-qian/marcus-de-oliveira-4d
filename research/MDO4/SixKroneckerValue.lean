import MDO4.SixKroneckerSquare
import MDO4.SixKroneckerBatch0
import MDO4.SixKroneckerBatch1
import MDO4.SixKroneckerBatch4
import MDO4.SixKroneckerBatch7
import MDO4.SixKroneckerBatch11
import MDO4.SixKroneckerBatch12
import MDO4.SixKroneckerBatch17
import MDO4.SixKroneckerBatch22
import MDO4.SixKroneckerBatch27
import MDO4.SixKroneckerBatch32
import MDO4.SixKroneckerBatch37
import MDO4.SixKroneckerBatch42
import MDO4.SixKroneckerBatch47
import MDO4.SixKroneckerBatch52
import MDO4.SixKroneckerBatch53
import MDO4.SixKroneckerBatch54
import MDO4.SixKroneckerBatch59
import MDO4.SixKroneckerBatch64
import MDO4.SixKroneckerBatch69
import MDO4.SixKroneckerBatch74
import MDO4.SixKroneckerBatch79
import MDO4.SixKroneckerBatch84
import MDO4.SixKroneckerBatch88
import MDO4.SixKroneckerBatch93
import MDO4.SixKroneckerBatch98
import MDO4.SixKroneckerBatch87
import MDO4.MixedSingletonValues
import MDO4.SixKroneckerBatch102

/-! Combine the completed six-axis batches to obtain exact section squares. -/

namespace OMA.MDO4.SixKroneckerValue

open SixSectionData (axes terms)
open SixKroneckerKernel (Checked)
open SixKroneckerSquare (square_of_checked)
open SpectralEliminant (eliminant)
open SpectralCoefficientBound (sectionGap)
open SectionPolynomial (polynomial)

/-- The residual six-axis rows whose three integer checks are included here. -/
def checkedRows : Finset (Fin 103) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
  18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35,
  36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53,
  54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71,
  72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89,
  90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102}

/-- Every included row has the verified value at all three bases. -/
theorem checked_of_mem (j : Fin 103) (hj : j ∈ checkedRows) (i : Fin 3) : Checked j i := by
  simp only [checkedRows, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact SixKroneckerBatch0.checked 0 i
  · exact SixKroneckerBatch1.checked 0 i
  · exact SixKroneckerBatch1.checked 1 i
  · exact SixKroneckerBatch1.checked 2 i
  · exact SixKroneckerBatch4.checked 0 i
  · exact SixKroneckerBatch4.checked 1 i
  · exact SixKroneckerBatch4.checked 2 i
  · exact SixKroneckerBatch7.checked 0 i
  · exact SixKroneckerBatch7.checked 1 i
  · exact SixKroneckerBatch7.checked 2 i
  · exact SixKroneckerBatch7.checked 3 i
  · exact SixKroneckerBatch11.checked 0 i
  · exact SixKroneckerBatch12.checked 0 i
  · exact SixKroneckerBatch12.checked 1 i
  · exact SixKroneckerBatch12.checked 2 i
  · exact SixKroneckerBatch12.checked 3 i
  · exact SixKroneckerBatch12.checked 4 i
  · exact SixKroneckerBatch17.checked 0 i
  · exact SixKroneckerBatch17.checked 1 i
  · exact SixKroneckerBatch17.checked 2 i
  · exact SixKroneckerBatch17.checked 3 i
  · exact SixKroneckerBatch17.checked 4 i
  · exact SixKroneckerBatch22.checked 0 i
  · exact SixKroneckerBatch22.checked 1 i
  · exact SixKroneckerBatch22.checked 2 i
  · exact SixKroneckerBatch22.checked 3 i
  · exact SixKroneckerBatch22.checked 4 i
  · exact SixKroneckerBatch27.checked 0 i
  · exact SixKroneckerBatch27.checked 1 i
  · exact SixKroneckerBatch27.checked 2 i
  · exact SixKroneckerBatch27.checked 3 i
  · exact SixKroneckerBatch27.checked 4 i
  · exact SixKroneckerBatch32.checked 0 i
  · exact SixKroneckerBatch32.checked 1 i
  · exact SixKroneckerBatch32.checked 2 i
  · exact SixKroneckerBatch32.checked 3 i
  · exact SixKroneckerBatch32.checked 4 i
  · exact SixKroneckerBatch37.checked 0 i
  · exact SixKroneckerBatch37.checked 1 i
  · exact SixKroneckerBatch37.checked 2 i
  · exact SixKroneckerBatch37.checked 3 i
  · exact SixKroneckerBatch37.checked 4 i
  · exact SixKroneckerBatch42.checked 0 i
  · exact SixKroneckerBatch42.checked 1 i
  · exact SixKroneckerBatch42.checked 2 i
  · exact SixKroneckerBatch42.checked 3 i
  · exact SixKroneckerBatch42.checked 4 i
  · exact SixKroneckerBatch47.checked 0 i
  · exact SixKroneckerBatch47.checked 1 i
  · exact SixKroneckerBatch47.checked 2 i
  · exact SixKroneckerBatch47.checked 3 i
  · exact SixKroneckerBatch47.checked 4 i
  · exact SixKroneckerBatch52.checked 0 i
  · exact SixKroneckerBatch53.checked 0 i
  · exact SixKroneckerBatch54.checked 0 i
  · exact SixKroneckerBatch54.checked 1 i
  · exact SixKroneckerBatch54.checked 2 i
  · exact SixKroneckerBatch54.checked 3 i
  · exact SixKroneckerBatch54.checked 4 i
  · exact SixKroneckerBatch59.checked 0 i
  · exact SixKroneckerBatch59.checked 1 i
  · exact SixKroneckerBatch59.checked 2 i
  · exact SixKroneckerBatch59.checked 3 i
  · exact SixKroneckerBatch59.checked 4 i
  · exact SixKroneckerBatch64.checked 0 i
  · exact SixKroneckerBatch64.checked 1 i
  · exact SixKroneckerBatch64.checked 2 i
  · exact SixKroneckerBatch64.checked 3 i
  · exact SixKroneckerBatch64.checked 4 i
  · exact SixKroneckerBatch69.checked 0 i
  · exact SixKroneckerBatch69.checked 1 i
  · exact SixKroneckerBatch69.checked 2 i
  · exact SixKroneckerBatch69.checked 3 i
  · exact SixKroneckerBatch69.checked 4 i
  · exact SixKroneckerBatch74.checked 0 i
  · exact SixKroneckerBatch74.checked 1 i
  · exact SixKroneckerBatch74.checked 2 i
  · exact SixKroneckerBatch74.checked 3 i
  · exact SixKroneckerBatch74.checked 4 i
  · exact SixKroneckerBatch79.checked 0 i
  · exact SixKroneckerBatch79.checked 1 i
  · exact SixKroneckerBatch79.checked 2 i
  · exact SixKroneckerBatch79.checked 3 i
  · exact SixKroneckerBatch79.checked 4 i
  · exact SixKroneckerBatch84.checked 0 i
  · exact SixKroneckerBatch84.checked 1 i
  · exact SixKroneckerBatch84.checked 2 i
  · exact SixKroneckerBatch87.checked i
  · exact SixKroneckerBatch88.checked 0 i
  · exact SixKroneckerBatch88.checked 1 i
  · exact SixKroneckerBatch88.checked 2 i
  · exact SixKroneckerBatch88.checked 3 i
  · exact SixKroneckerBatch88.checked 4 i
  · exact SixKroneckerBatch93.checked 0 i
  · exact SixKroneckerBatch93.checked 1 i
  · exact SixKroneckerBatch93.checked 2 i
  · exact SixKroneckerBatch93.checked 3 i
  · exact SixKroneckerBatch93.checked 4 i
  · exact SixKroneckerBatch98.checked 0 i
  · exact SixKroneckerBatch98.checked 1 i
  · exact SixKroneckerBatch98.checked 2 i
  · exact MixedSingletonValues.checked i
  · exact SixKroneckerBatch102.checked i

/-- An included row has the exact eliminant square over the integral polynomial ring. -/
theorem square_of_mem (j : Fin 103) (hj : j ∈ checkedRows) :
    eliminant (sectionGap (axes j)) =
      -(432 : MvPolynomial (Fin 6) ℤ)*(polynomial (terms j))^2 :=
  square_of_checked j (checked_of_mem j hj)

/-- All canonical residual six-axis representatives have integer certificates. -/
theorem checkedRows_eq_univ : checkedRows = Finset.univ := by decide +kernel

/-- Every six-axis section is the certified square of its stated matching factor. -/
theorem square (j : Fin 103) : eliminant (sectionGap (axes j)) =
    -(432 : MvPolynomial (Fin 6) ℤ)*(polynomial (terms j))^2 :=
  square_of_mem j (checkedRows_eq_univ.symm ▸ Finset.mem_univ j)

end OMA.MDO4.SixKroneckerValue
