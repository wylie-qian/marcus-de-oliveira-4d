import MDO4.GaleFourierCoordinates
import MDO4.SpectralCubic

/-! The matching quadratic form depends only on the four Fourier intercepts. -/
namespace OMA.MDO4.GaleFourierChart

open scoped BigOperators Matrix

set_option maxRecDepth 15000 in
set_option maxHeartbeats 15000000 in
theorem quadratic_of_chart {R : Type*} [CommRing R] (u : Fin 13 → R) :
    SpectralCubic.quadratic (chart u) =
      8*(u 0^2+u 0*u 1+u 1^2-u 2^2-u 2*u 3-u 3^2) := by
  simp only [SpectralCubic.quadratic, SpectralCubic.polar, SpectralCubic.ones,
    SpectralMatching.hessian, Matrix.mulVec, dotProduct, Matrix.of_apply, chart, basisData,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Int.cast_zero, Int.cast_neg, Int.cast_one, zero_mul,
    one_mul, mul_one, add_zero, zero_add]
  ring!

end OMA.MDO4.GaleFourierChart
