import MDO4.GaleSpectralQuartic
import MDO4.SpectralGeneric

/-! A continuous factor of the cleared quartic vanishes at every rank-two gap. -/
namespace OMA.MDO4.GaleQuarticContinuity

open scoped Matrix
open Matrix SpectralCubic GaleSpectralQuartic

private abbrev Vec := Fin 14 → ℝ
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

private theorem quadratic_gap (m : ℝ) (s : Vec) : quadratic (m • ones - s) = quadratic s := by
  have hz : ones ⬝ᵥ (SpectralMatching.hessian ones *ᵥ s) = 0 := by
    change polar ones ones s = 0
    rw [polar_exchange_outer]
    simp [polar, hessian_ones_mulVec_ones]
  unfold quadratic polar
  rw [mulVec_sub, mulVec_smul, hessian_ones_mulVec_ones, smul_zero, zero_sub,
    sub_dotProduct, smul_dotProduct, dotProduct_neg, hz]
  simp

/-- The polynomial factor can include the selected linear matching. It suffices to
check one identity on the full score space, including when a canonical gap is singular. -/
theorem factor_zero (F : Vec → ℝ) (hF : Continuous F)
    (hpoly : ∀ g : Vec, scoreQuartic ((cubic g/6) • ones - (quadratic g/2) • g) =
      -12*(quadratic g/2)^7*F g)
    (A : Mat) (hA : A.rank ≤ 2) (g : Vec) (m : ℝ)
    (hs : (fun i => (coordinates A i).re) = m • ones - g) : F g = 0 := by
  let score (B : Mat) : Vec := fun i => (coordinates B i).re
  let gap (B : Mat) := m • ones - score B
  have hscore : Continuous score := by
    apply continuous_pi
    intro i
    exact (continuous_apply (SpectralMatching.basisIndex i)).comp SpectralGeneric.continuous_realProducts
  have hgap : Continuous gap := continuous_const.sub hscore
  have hgeneric (B : Mat) (hB : B.rank ≤ 2) (hk : quadratic (score B) ≠ 0) : F (gap B) = 0 := by
    have he : score B = m • ones - gap B := (sub_sub_cancel _ _).symm
    have hvan := scaled_gap_zero B hB (gap B) m he
    rw [hpoly] at hvan
    have hk' : quadratic (gap B)/2 ≠ 0 := by
      change quadratic (m • ones - score B)/2 ≠ 0
      rw [quadratic_gap]
      exact div_ne_zero hk (by norm_num)
    exact (mul_eq_zero.mp hvan).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hk'))
  have h := SpectralGeneric.eq_of_quadratic_ne_zero (F := fun B => F (gap B)) (G := fun _ => (0 : ℝ))
    (hF.comp hgap).continuousOn continuous_const.continuousOn hgeneric A hA
  simpa only [gap, score, hs, sub_sub_cancel] using h

end OMA.MDO4.GaleQuarticContinuity
