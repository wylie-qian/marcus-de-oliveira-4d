import MDO4.SixRow96Bounds
import MDO4.SixRow96Signs

/-! Kernel checks for the five extrapolation coefficients in each singleton-product chart. -/
namespace OMA.MDO4.SixRow96Checks

open SixRow96Signs (signs0 signs1 signs2 signs3 signs4)

set_option maxRecDepth 9000 in
/-- The five coefficient estimates, including the two verified by interpolation. -/
theorem checked (c k : Fin 5) (x z : Fin 6 → ℝ) (hz : ∀ j, 0 ≤ z j)
    (h : LaurentSection.Represents (SixRow96Packed.chart c) x z) :
    x 2 ≤ SectionPolynomial.value x (SixRow96Radial.wTable k) := by
  fin_cases c
  · exact SixRow96Packed.lower_bound 0 k
      (SixRow96PackedReuse.checked 0 k (SixRow96Bounds.checked 0) signs0) x z hz h
  · exact SixRow96Packed.lower_bound 1 k
      (SixRow96PackedReuse.checked 1 k (SixRow96Bounds.checked 1) signs1) x z hz h
  · exact SixRow96Packed.lower_bound 2 k
      (SixRow96PackedReuse.checked 2 k (SixRow96Bounds.checked 2) signs2) x z hz h
  · exact SixRow96Packed.lower_bound_of_sign 3 k x z
      (SixRow96PackedReuse.sliced_nonneg 3 k (SixRow96Bounds.checked 3) signs3 z hz) h
  · exact SixRow96Packed.lower_bound_of_sign 4 k x z
      (SixRow96PackedReuse.sliced_nonneg 4 k (SixRow96Bounds.checked 4) signs4 z hz) h

end OMA.MDO4.SixRow96Checks
