import MDO4.SixKroneckerSquare
import MDO4.SixKroneckerBatch0
import MDO4.SixKroneckerBatch1

/-! Combine the completed six-axis batches to obtain exact section squares. -/

namespace OMA.MDO4.SixKroneckerValue

open SixSectionData (axes terms)
open SixKroneckerKernel (Checked)
open SixKroneckerSquare (square_of_checked)
open SpectralEliminant (eliminant)
open SpectralCoefficientBound (sectionGap)
open SectionPolynomial (polynomial)

/-- The residual six-axis rows whose three integer checks are included here. -/
def checkedRows : Finset (Fin 103) := Finset.univ.filter (fun j => j.val < 4)

/-- Every included row has the verified value at all three bases. -/
theorem checked_of_mem (j : Fin 103) (hj : j ∈ checkedRows) (i : Fin 3) : Checked j i := by
  have hval : j.val < 4 := (Finset.mem_filter.mp hj).2
  let k : Fin 4 := ⟨j.val, hval⟩
  change Checked (Fin.castLE (by decide : 4 ≤ 103) k) i
  exact Fin.cases (motive := fun a => Checked (Fin.castLE (by decide : 4 ≤ 103) a) i)
    (SixKroneckerBatch0.checked 0 i) (fun a => SixKroneckerBatch1.checked a i) k

/-- An included row has the exact eliminant square over the integral polynomial ring. -/
theorem square_of_mem (j : Fin 103) (hj : j ∈ checkedRows) :
    eliminant (sectionGap (axes j)) =
      -(432 : MvPolynomial (Fin 6) ℤ)*(polynomial (terms j))^2 :=
  square_of_checked j (checked_of_mem j hj)

end OMA.MDO4.SixKroneckerValue
