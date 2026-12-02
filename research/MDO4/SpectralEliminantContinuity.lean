import MDO4.SpectralEliminant
import MDO4.SpectralGeneric
import Mathlib.Topology.Algebra.MvPolynomial

/-! Extend the polynomial spectral identity to rank-two gaps at zero quadratic height. -/

namespace OMA.MDO4.SpectralEliminant

open scoped Matrix
open Matrix SpectralCubic

private abbrev Vec := Fin 14 → ℝ
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

/-- The denominator-free eliminant is continuous on all matching coordinates. -/
theorem continuous_eliminant : Continuous (eliminant : Vec → ℝ) := by
  simpa only [eval_universal] using MvPolynomial.continuous_eval (universal ℝ)

private theorem quadratic_negShift (M : ℝ) (g : Vec) : quadratic (M • ones - g) = quadratic g := by
  have hz : ones ⬝ᵥ (SpectralMatching.hessian ones *ᵥ g) = 0 := by
    change polar ones ones g = 0
    rw [polar_exchange_outer]
    simp [polar, hessian_ones_mulVec_ones]
  unfold quadratic polar
  rw [mulVec_sub, mulVec_smul, hessian_ones_mulVec_ones, smul_zero, zero_sub,
    sub_dotProduct, smul_dotProduct, dotProduct_neg, hz]
  simp

/-- At any height, the eliminant vanishes for a rank-at-most-two complex spectrum. -/
theorem eliminant_zero_at_height (M : ℝ) (A : Mat) (hr : A.rank ≤ 2) :
    eliminant (M • ones - fun i => (coordinates A i).re) = 0 := by
  let score (B : Mat) : Vec := fun i => (coordinates B i).re
  have hs : Continuous score := by
    apply continuous_pi
    intro i
    exact (continuous_apply (SpectralMatching.basisIndex i)).comp SpectralGeneric.continuous_realProducts
  let F (B : Mat) : ℝ := eliminant (M • ones - score B)
  have hF : Continuous F := continuous_eliminant.comp (continuous_const.sub hs)
  apply SpectralGeneric.eq_of_quadratic_ne_zero (F := F) (G := fun _ => (0 : ℝ))
    hF.continuousOn continuous_const.continuousOn _ A hr
  intro B hB hK
  have he : score B = M • ones - (M • ones - score B) := (sub_sub_cancel _ _).symm
  exact eliminant_zero_of_rank_two M B hB he (by rwa [quadratic_negShift])

/-- The same identity accepts an arbitrary basis vector of a genuine rank-two gap. -/
theorem eliminant_zero_of_every_rank_two {g : Vec} (M : ℝ) (A : Mat) (hr : A.rank ≤ 2)
    (hg : (fun i => (coordinates A i).re) = M • ones - g) : eliminant g = 0 := by
  have h := eliminant_zero_at_height M A hr
  rwa [hg, sub_sub_cancel] at h

end OMA.MDO4.SpectralEliminant
