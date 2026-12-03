import MDO4.GaleCubicSum
import Mathlib.Data.ZMod.Basic

/-! The half-quadratic and sixth-cubic heights are integral on all fourteen integer scores. -/
namespace OMA.MDO4.GaleIntegralHeight

open scoped BigOperators
open GaleMatchingCoordinates (extend linear)
open GaleCubicSum (matchingSign)
open SpectralCubic (cubic quadratic ones)

private theorem cancel_constant (i : Fin 14) : (∑ m, matchingSign m * linear m i) = 0 := by
  revert i
  decide +kernel

private theorem cancel_height (i : Fin 14) :
    (∑ m, (matchingSign m * extend (ones : Fin 14 → ℤ) m) * linear m i) = 0 := by
  revert i
  decide +kernel

private theorem cancel (w : Fin 105 → ℤ) (hw : ∀ i, (∑ m, w m * linear m i) = 0)
    (x : Fin 14 → ℤ) : (∑ m, w m * extend x m) = 0 := by
  simp only [extend, Int.cast_id, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  calc
    _ = (∑ m, w m * linear m i) * x i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => (mul_assoc _ _ _).symm
    _ = 0 := by rw [hw, zero_mul]

private theorem divides_power_sum (n p : ℕ) (hp : ∀ v : ZMod n, v^p = v)
    (w : Fin 105 → ℤ) (hw : ∀ i, (∑ m, w m * linear m i) = 0) (x : Fin 14 → ℤ) :
    (n : ℤ) ∣ ∑ m, w m * (extend x m)^p := by
  have hd (a : ℤ) : (n : ℤ) ∣ a^p-a := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
    push_cast
    exact sub_eq_zero.mpr (hp _)
  have he : (∑ m, w m * (extend x m)^p) =
      ∑ m, w m * ((extend x m)^p - extend x m) := by
    simp only [mul_sub, Finset.sum_sub_distrib, cancel w hw, sub_zero]
  rw [he]
  exact Finset.dvd_sum fun m _ => dvd_mul_of_dvd_right (hd _) _

/-- Signed cubes sum to a multiple of six on the entire integral matching space. -/
theorem six_dvd_cubic (x : Fin 14 → ℤ) : (6 : ℤ) ∣ cubic x := by
  rw [GaleCubicSum.cubic_eq_signed_matching]
  exact divides_power_sum 6 3 (by decide +kernel) matchingSign cancel_constant x

/-- The constant-height weighted signed squares always sum to an even integer. -/
theorem two_dvd_quadratic (x : Fin 14 → ℤ) : (2 : ℤ) ∣ quadratic x := by
  rw [GaleCubicSum.quadratic_eq_signed_matching]
  exact divides_power_sum 2 2 (by decide +kernel) _ cancel_height x

theorem exact_heights (x : Fin 14 → ℤ) :
    2*(quadratic x/2) = quadratic x ∧ 6*(cubic x/6) = cubic x := by
  obtain ⟨a,ha⟩ := two_dvd_quadratic x
  obtain ⟨b,hb⟩ := six_dvd_cubic x
  rw [ha,hb]
  omega

end OMA.MDO4.GaleIntegralHeight
