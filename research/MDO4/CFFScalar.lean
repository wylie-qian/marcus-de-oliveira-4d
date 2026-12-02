import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! The unequal-norm quartic inequality used in the CFF matrix budget. -/
namespace OMA.MDO4.CFFScalar

noncomputable section

private def front (x y z w : ℝ) : ℝ := max |x-z| |y-w|

private def back (x y z w : ℝ) : ℝ := max |x-w| |y-z|

private theorem front_le_back {x y z w : ℝ} (hxy : x ≤ y) (hzw : z ≤ w) :
    front x y z w ≤ back x y z w := by
  unfold front back
  have hA := abs_le.mp (le_max_left |x-w| |y-z|)
  have hB := abs_le.mp (le_max_right |x-w| |y-z|)
  exact max_le (abs_le.mpr ⟨by linarith only [hA.1,hzw], by linarith only [hB.2,hxy]⟩)
    (abs_le.mpr ⟨by linarith only [hA.1,hxy], by linarith only [hB.2,hzw]⟩)

set_option maxHeartbeats 1200000 in
private theorem sqrt_gap_ordered {x y z w : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hxy : x ≤ y) (hzw : z ≤ w) (hprod : x*y ≤ z*w) :
    (Real.sqrt (x*y) - Real.sqrt (z*w))^2 ≤ 2*front x y z w*back x y z w := by
  let m := front x y z w
  let n := back x y z w
  have hm : 0 ≤ m := (abs_nonneg _).trans (le_max_left _ _)
  have hn₀ : m ≤ n := front_le_back hxy hzw
  have hy := hx.trans hxy
  have hw := hz.trans hzw
  have hZ : |x-z| ≤ m := le_max_left _ _
  have hW : |y-w| ≤ m := le_max_right _ _
  have hzn : z ≤ x+m := by linarith only [(abs_le.mp hZ).1]
  have hwn : w ≤ y+m := by linarith only [(abs_le.mp hW).1]
  let L := y-x
  have hL : 0 ≤ L := sub_nonneg.mpr hxy
  let A := Real.sqrt (x*y)
  let B := Real.sqrt (z*w)
  have hA := Real.sqrt_nonneg (x*y)
  have hBA : A ≤ B := Real.sqrt_le_sqrt hprod
  have hA2 : A^2 = x*y := Real.sq_sqrt (mul_nonneg hx hy)
  have hB2 : B^2 = z*w := Real.sq_sqrt (mul_nonneg hz hw)
  change (A-B)^2 ≤ 2*m*n
  by_cases hwy : y ≤ w
  · have hN : |x-w| ≤ n := le_max_left _ _
    have hLn : L ≤ n := by dsimp only [L]; linarith only [(abs_le.mp hN).1,hwy]
    let T := Real.sqrt (m*(m+L))
    have hT : 0 ≤ T := Real.sqrt_nonneg _
    have hT2 : T^2 = m*(m+L) := Real.sq_sqrt (by positivity)
    have hAT : (m*x)^2 ≤ (A*T)^2 := by
      rw [mul_pow m, mul_pow A, hA2, hT2]
      have h₁ := mul_le_mul_of_nonneg_left hxy (mul_nonneg hx (sq_nonneg m))
      have h₂ := mul_nonneg (mul_nonneg (mul_nonneg hx hy) hm) hL
      nlinarith only [h₁,h₂]
    have hAT' : m*x ≤ A*T := (sq_le_sq₀ (mul_nonneg hm hx) (mul_nonneg hA hT)).mp hAT
    have hB_bound : B^2 ≤ (A+T)^2 := by
      have h := mul_le_mul hzn hwn hw (add_nonneg hx hm)
      dsimp only [L] at hT2
      nlinarith only [h,hAT',hA2,hB2,hT2]
    have hgap := (sq_le_sq₀ (sub_nonneg.mpr hBA) hT).mpr
      (sub_le_iff_le_add.mpr (by
        rw [add_comm]
        exact (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg hA hT)).mp hB_bound))
    have hTn := mul_le_mul_of_nonneg_left (add_le_add hn₀ hLn) hm
    nlinarith only [hgap,hTn,hT2]
  · have hN : |y-z| ≤ n := le_max_right _ _
    have hLn : L ≤ 2*n := by dsimp only [L]; linarith only [(abs_le.mp hN).2,hzn,hn₀]
    by_cases hm0 : m = 0
    · have he : x = z := abs_eq_zero.mp (le_antisymm (hm0 ▸ hZ) (abs_nonneg _)) |> sub_eq_zero.mp
      have he' : y = w := abs_eq_zero.mp (le_antisymm (hm0 ▸ hW) (abs_nonneg _)) |> sub_eq_zero.mp
      have hAB : A = B := by simp only [A,B,he,he']
      simp [hAB,hm0]
    have hXm : 0 < x+m := add_pos_of_nonneg_of_pos hx (lt_of_le_of_ne hm (Ne.symm hm0))
    let R := Real.sqrt (x+m)
    let Q := Real.sqrt x
    let Y := Real.sqrt y
    have hR := Real.sqrt_nonneg (x+m)
    have hQ := Real.sqrt_nonneg x
    have hY := Real.sqrt_nonneg y
    have hQR : Q ≤ R := Real.sqrt_le_sqrt (le_add_of_nonneg_right hm)
    have hR2 : R^2 = x+m := Real.sq_sqrt hXm.le
    have hQ2 : Q^2 = x := Real.sq_sqrt hx
    have hY2 : Y^2 = y := Real.sq_sqrt hy
    have hAQ : A = Q*Y := Real.sqrt_mul hx _
    have hBR : B ≤ R*Y := by
      have hb := Real.sqrt_le_sqrt (mul_le_mul hzn (le_of_not_ge hwy) hw hXm.le)
      rwa [Real.sqrt_mul hXm.le] at hb
    have hRR : R*(R-Q) ≤ m := by
      nlinarith only [hR2,hQ2,mul_nonneg hQ (sub_nonneg.mpr hQR)]
    have hRR2 := (sq_le_sq₀ (mul_nonneg hR (sub_nonneg.mpr hQR)) hm).mpr hRR
    have hgap : (B-A)^2 ≤ ((R-Q)*Y)^2 := by
      refine (sq_le_sq₀ (sub_nonneg.mpr hBA) (mul_nonneg (sub_nonneg.mpr hQR) hY)).mpr ?_
      nlinarith only [hBR,hAQ]
    have hbudget : m^2*y ≤ (x+m)*(2*m*n) := by
      have h₁ := mul_le_mul_of_nonneg_right hn₀ (mul_nonneg hm hx)
      have h₂ := mul_le_mul_of_nonneg_left hLn (sq_nonneg m)
      have h₃ := mul_nonneg hx (sq_nonneg m)
      dsimp only [L] at h₂
      nlinarith only [h₁,h₂,h₃]
    have hgap' := mul_le_mul_of_nonneg_left hgap hXm.le
    have hRR2' := mul_le_mul_of_nonneg_right hRR2 hy
    rw [mul_pow, hR2] at hRR2'
    have hgoal : (x+m)*(A-B)^2 ≤ (x+m)*(2*m*n) := by
      rw [mul_pow, hY2] at hgap'
      nlinarith only [hgap',hRR2',hbudget]
    exact le_of_mul_le_mul_left hgoal hXm

private theorem swap_first (x y z w : ℝ) :
    2*front y x z w*back y x z w = 2*front x y z w*back x y z w := by
  unfold front back
  rw [max_comm |y-z| |x-w|, max_comm |y-w| |x-z|]
  ring

private theorem swap_second (x y z w : ℝ) :
    2*front x y w z*back x y w z = 2*front x y z w*back x y z w := by
  unfold front back
  ring

private theorem swap_both (x y z w : ℝ) :
    2*front z w x y*back z w x y = 2*front x y z w*back x y z w := by
  unfold front back
  rw [abs_sub_comm z x, abs_sub_comm w y, abs_sub_comm z y, abs_sub_comm w x, max_comm |y-z| |x-w|]

private theorem sqrt_gap_sorted {x y z w : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hxy : x ≤ y) (hzw : z ≤ w) :
    (Real.sqrt (x*y)-Real.sqrt (z*w))^2 ≤ 2*front x y z w*back x y z w := by
  rcases le_total (x*y) (z*w) with h | h
  · exact sqrt_gap_ordered hx hz hxy hzw h
  · have h' := sqrt_gap_ordered hz hx hzw hxy h
    rw [swap_both] at h'
    nlinarith only [h']

/-- A product of two matching distances bounds the squared change of a geometric mean. -/
theorem sqrt_gap {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    (Real.sqrt (x*y)-Real.sqrt (z*w))^2 ≤ 2 * max |x-z| |y-w| * max |x-w| |y-z| := by
  change _ ≤ 2*front x y z w*back x y z w
  rcases le_total x y with hxy | hxy <;> rcases le_total z w with hzw | hzw
  · exact sqrt_gap_sorted hx hz hxy hzw
  · simpa only [swap_second, mul_comm w z] using sqrt_gap_sorted hx hw hxy hzw
  · simpa only [swap_first, mul_comm y x] using sqrt_gap_sorted hy hz hxy hzw
  · simpa only [swap_first, swap_second, mul_comm y x, mul_comm w z] using sqrt_gap_sorted hy hw hxy hzw

end

end OMA.MDO4.CFFScalar
