import MDO4.BlockGapCoordinates
import MDO4.GaleMatchingCoordinates

/-! The selected eight-point matching has a strict sign on the entire canonical cone. -/
namespace OMA.MDO4.GaleCanonicalMatching

open scoped BigOperators
open BlockGapCoordinates (exceptionalInt ordinaryInt exceptional ordinary)
open GaleMatchingCoordinates (extend)
open SpectralMatching (basisIndex)

private theorem height_int : extend (fun _ => (1 : ℤ)) 2 = 0 := by decide +kernel

private theorem exceptional_int : extend (fun j => exceptionalInt (basisIndex j)) 2 = -1 := by
  decide +kernel

private theorem ordinary_int (a : Fin 13) :
    extend (fun j => ordinaryInt a (basisIndex j)) 2 =
      (if a = 1 then -1 else 0) + (if a = 11 then -1 else 0) + (if a = 12 then -1 else 0) := by
  revert a
  decide +kernel

private theorem map_int {R : Type*} [CommRing R] (z : Fin 14 → ℤ) :
    extend (fun i => (z i : R)) 2 = (↑(extend (K := ℤ) z 2) : R) := by
  simp [extend]

/-- Adding a common height does not affect the selected matching. -/
theorem shifted {R : Type*} [CommRing R] (h k : R) (g : Fin 14 → R) :
    extend (fun i => h - k*g i) 2 = -k * extend g 2 := by
  have hsum : (∑ i, (GaleMatchingCoordinates.linear 2 i : R)) = 0 := by
    simpa [extend] using (map_int (R := R) (fun _ => (1 : ℤ))).trans (by rw [height_int, Int.cast_zero])
  calc
    _ = (∑ i, (GaleMatchingCoordinates.linear 2 i : R))*h - k*extend g 2 := by
      simp only [extend, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hsum]; ring

/-- On the normalized gap the matching uses only ordinary axes 1, 11 and 12. -/
theorem canonical (x : Fin 13 → ℝ) :
    extend (fun j => exceptional (basisIndex j) +
      ∑ a, x a * ordinary a (basisIndex j)) 2 = -1 - x 1 - x 11 - x 12 := by
  have he : extend (fun j => exceptional (basisIndex j)) 2 = -1 := by
    simpa [exceptional, exceptional_int] using map_int (R := ℝ) (fun j => exceptionalInt (basisIndex j))
  have ht (a : Fin 13) : extend (fun j => ordinary a (basisIndex j)) 2 =
      (if a = 1 then -1 else 0) + (if a = 11 then -1 else 0) + (if a = 12 then -1 else 0) := by
    simpa [ordinary, ordinary_int, apply_ite Int.cast] using
      map_int (R := ℝ) (fun j => ordinaryInt a (basisIndex j))
  have expand :
      extend (fun j => exceptional (basisIndex j) + ∑ a, x a * ordinary a (basisIndex j)) 2 =
        extend (fun j => exceptional (basisIndex j)) 2 +
          ∑ a, x a * extend (fun j => ordinary a (basisIndex j)) 2 := by
    simp only [extend, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [expand, he]
  simp_rw [ht]
  simp [mul_add, Finset.sum_add_distrib, mul_ite]
  ring

theorem canonical_neg (x : Fin 13 → ℝ) (hx : ∀ a, 0 ≤ x a) :
    extend (fun j => exceptional (basisIndex j) + ∑ a, x a * ordinary a (basisIndex j)) 2 < 0 := by
  rw [canonical]
  linarith only [hx 1, hx 11, hx 12]

end OMA.MDO4.GaleCanonicalMatching
