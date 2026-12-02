import Mathlib

/-! A product bound between two complementary-pair coordinates of two real
unit quaternions, written here in nonnegative real coordinates. -/

namespace OMA.MDO4.SpectralOrbit

open scoped BigOperators Matrix

private theorem four_mul_min_le_add_sq {a b u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : u ≤ a^2) (hv : v ≤ b^2) :
    4 * min u v ≤ (a+b)^2 := by
  rcases le_total a b with hab | hba
  · have h := (sq_le_sq₀ (by positivity : 0 ≤ 2*a) (by positivity : 0 ≤ a+b)).2
      (show 2*a ≤ a+b by linarith only [hab])
    nlinarith only [h, (min_le_left u v).trans hu]
  · have h := (sq_le_sq₀ (by positivity : 0 ≤ 2*b) (by positivity : 0 ≤ a+b)).2
      (show 2*b ≤ a+b by linarith only [hba])
    nlinarith only [h, (min_le_right u v).trans hv]

private theorem product_order_of_sq {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ d)
    (h₁ : c^2 ≤ a^2) (h₂ : d^2 ≤ b^2) : c*d ≤ a*b :=
  mul_le_mul (le_of_sq_le_sq h₁ ha) (le_of_sq_le_sq h₂ hb) hD ha

/-- With equal squared norms, the two quaternion products minus their squared
coordinate pairing are bounded by the product of two complementary-pair differences. -/
theorem quaternion_scalar_bound (x y : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hunit : ∑ i, (x i)^2 = ∑ i, (y i)^2) :
    2 * (x 0*x 1*x 2*x 3 + y 0*y 1*y 2*y 3) - (∑ i, (x i)^2 * (y i)^2) ≤
      |(x 0 ^ 2 - y 1 ^ 2 + (x 2 ^ 2 - y 3 ^ 2)) *
        (x 0 ^ 2 - y 1 ^ 2 + (x 3 ^ 2 - y 2 ^ 2))| := by
  let X := x 0 ^ 2 - y 1 ^ 2
  let Y := x 1 ^ 2 - y 0 ^ 2
  let Z := x 2 ^ 2 - y 3 ^ 2
  let W := x 3 ^ 2 - y 2 ^ 2
  let a := x 0 * x 1 - y 0 * y 1
  let b := x 2 * x 3 - y 2 * y 3
  let d := x 0 * x 1 - x 2 * x 3
  let e := y 0 * y 1 - y 2 * y 3
  have hsum : X+Y+Z+W = 0 := by
    dsimp only [X, Y, Z, W]
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at hunit
    linarith only [hunit]
  have hmul : (X+Z)*(X+W) = Z*W-X*Y := by linear_combination X * hsum
  have hdiff : 2*(x 0*x 1*x 2*x 3 + y 0*y 1*y 2*y 3) - (∑ i, (x i)^2*(y i)^2) =
      X*Y + Z*W - d^2 - e^2 := by
    rw [Fin.sum_univ_four]
    dsimp only [X, Y, Z, W, d, e]
    ring
  change _ ≤ |(X+Z)*(X+W)|
  rw [hmul, hdiff]
  by_cases h₁ : X*Y ≤ 0
  · linarith only [h₁, le_abs_self (Z*W-X*Y), sq_nonneg d, sq_nonneg e]
  by_cases h₂ : Z*W ≤ 0
  · have h := (le_abs_self (-(Z*W-X*Y))).trans_eq (abs_neg _)
    linarith only [h₂, h, sq_nonneg d, sq_nonneg e]
  have ha : X*Y ≤ a^2 := by
    dsimp only [a, X, Y]
    nlinarith only [sq_nonneg (x 0 * y 0 - x 1 * y 1)]
  have hb : Z*W ≤ b^2 := by
    dsimp only [b, Z, W]
    nlinarith only [sq_nonneg (x 2 * y 2 - x 3 * y 3)]
  have ha_pos (hX : 0 < X) (hY : 0 < Y) : 0 ≤ a := by
    apply sub_nonneg.mpr
    rw [mul_comm (y 0)]
    exact product_order_of_sq (hx 0) (hx 1) (hy 0) (by linarith only [hX]) (by linarith only [hY])
  have ha_neg (hX : X < 0) (hY : Y < 0) : a ≤ 0 := by
    apply sub_nonpos.mpr
    rw [mul_comm (y 0)]
    exact product_order_of_sq (hy 1) (hy 0) (hx 1) (by linarith only [hX]) (by linarith only [hY])
  have hb_pos (hZ : 0 < Z) (hW : 0 < W) : 0 ≤ b := by
    apply sub_nonneg.mpr
    rw [mul_comm (y 2)]
    exact product_order_of_sq (hx 2) (hx 3) (hy 2) (by linarith only [hZ]) (by linarith only [hW])
  have hb_neg (hZ : Z < 0) (hW : W < 0) : b ≤ 0 := by
    apply sub_nonpos.mpr
    rw [mul_comm (y 2)]
    exact product_order_of_sq (hy 3) (hy 2) (hx 3) (by linarith only [hZ]) (by linarith only [hW])
  have hsep : 4 * min (X*Y) (Z*W) ≤ (a-b)^2 := by
    rcases mul_pos_iff.mp (lt_of_not_ge h₁) with ⟨hX,hY⟩ | ⟨hX,hY⟩ <;>
      rcases mul_pos_iff.mp (lt_of_not_ge h₂) with ⟨hZ,hW⟩ | ⟨hZ,hW⟩
    · exfalso
      linarith only [hsum, hX, hY, hZ, hW]
    · have hm := four_mul_min_le_add_sq (ha_pos hX hY) (neg_nonneg.mpr (hb_neg hZ hW)) ha
        (show Z*W ≤ (-b)^2 by simpa only [neg_sq] using hb)
      simpa only [sub_eq_add_neg] using hm
    · have hm := four_mul_min_le_add_sq (neg_nonneg.mpr (ha_neg hX hY)) (hb_pos hZ hW)
        (show X*Y ≤ (-a)^2 by simpa only [neg_sq] using ha) hb
      nlinarith only [hm]
    · exfalso
      linarith only [hsum, hX, hY, hZ, hW]
  have hde : d-e = a-b := by dsimp only [a, b, d, e]; ring
  have hmine : 2 * min (X*Y) (Z*W) ≤ d^2+e^2 := by
    rw [← hde] at hsep
    nlinarith only [hsep, sq_nonneg (d+e)]
  have habs : |Z*W-X*Y| = X*Y+Z*W-2*min (X*Y) (Z*W) := by
    rcases le_total (X*Y) (Z*W) with h | h
    · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  linarith only [hmine, habs]

end OMA.MDO4.SpectralOrbit
