import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Complementary matching rectangles satisfy a real discriminant inequality. -/
namespace OMA.MDO4.PairedMatchingDiscriminant

variable {ι : Type*}

abbrev Four (ι : Type*) := Fin 4 → ι

def bracket {K : Type*} [CommRing K] (P : ι → Fin 2 → K) (i j : ι) : K :=
  P i 0 * P j 1 - P i 1 * P j 0

def firstPair {K : Type*} [CommRing K] (P : ι → Fin 2 → K) (I : Four ι) : K :=
  bracket P (I 0) (I 1) * bracket P (I 2) (I 3)

def secondPair {K : Type*} [CommRing K] (P : ι → Fin 2 → K) (I : Four ι) : K :=
  bracket P (I 0) (I 2) * bracket P (I 1) (I 3)

/-- The real area of the two bracket pairings of four complex binary vectors. -/
def volume (P : ι → Fin 2 → ℂ) (I : Four ι) : ℝ :=
  (firstPair P I * star (secondPair P I)).im

private def pair {K : Type*} [CommRing K] (s t : Fin 4 → K) (i j : Fin 4) : K :=
  s i * t j - s j * t i

private def wedge {K : Type*} [CommRing K] (s t x y : Fin 4 → K) : K :=
  pair s t 0 1 * pair x y 2 3 - pair s t 0 2 * pair x y 1 3
    + pair s t 0 3 * pair x y 1 2 + pair s t 1 2 * pair x y 0 3
    - pair s t 1 3 * pair x y 0 2 + pair s t 2 3 * pair x y 0 1

set_option maxHeartbeats 30000000 in
private theorem wedge_plucker {K : Type*} [CommRing K] (s t a b c d : Fin 4 → K) :
    wedge s t a b * wedge s t c d - wedge s t a c * wedge s t b d
      + wedge s t a d * wedge s t b c = 0 := by
  simp only [wedge,pair]
  ring

private def tensor {K : Type*} [CommRing K] (P Q : ι → Fin 2 → K) (i : ι) : Fin 4 → K :=
  ![P i 0 * Q i 0,P i 0 * Q i 1,P i 1 * Q i 0,P i 1 * Q i 1]

private theorem wedge_tensor {K : Type*} [CommRing K] (P Q : ι → Fin 2 → K) (I : Four ι) :
    wedge (tensor P Q (I 0)) (tensor P Q (I 1)) (tensor P Q (I 2)) (tensor P Q (I 3)) =
      secondPair P I * firstPair Q I - firstPair P I * secondPair Q I := by
  simp [wedge,pair,tensor,bracket,firstPair,secondPair]
  ring

def diamond (s t a b : ι) : Four ι := ![s,t,a,b]

private theorem wedge_conjugate (P : ι → Fin 2 → ℂ) (I : Four ι) :
    let W := tensor P (fun i j => star (P i j))
    wedge (W (I 0)) (W (I 1)) (W (I 2)) (W (I 3)) = (-2 * Complex.I) * (volume P I : ℂ) := by
  have h₁ : firstPair (fun i j => star (P i j)) I = star (firstPair P I) := by
    simp [bracket,firstPair]
  have h₂ : secondPair (fun i j => star (P i j)) I = star (secondPair P I) := by
    simp [bracket,secondPair]
  simp only [wedge_tensor,h₁,h₂,volume]
  apply Complex.ext <;>
    simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.star_def,
      Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,Complex.re_ofNat,Complex.im_ofNat,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring

/-- The four-point volumes satisfy the three-term Plücker relation. -/
theorem volume_plucker (P : ι → Fin 2 → ℂ) (s t a b c d : ι) :
    volume P (diamond s t a b) * volume P (diamond s t c d) -
      volume P (diamond s t a c) * volume P (diamond s t b d) +
      volume P (diamond s t a d) * volume P (diamond s t b c) = 0 := by
  let W := tensor P (fun i j => star (P i j))
  let k : ℂ := -2 * Complex.I
  have hw (a b : ι) : wedge (W s) (W t) (W a) (W b) = k * (volume P (diamond s t a b) : ℂ) :=
    wedge_conjugate P (diamond s t a b)
  have hp := wedge_plucker (W s) (W t) (W a) (W b) (W c) (W d)
  simp only [hw] at hp
  have hn : k ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have h : k^2 * ((volume P (diamond s t a b) * volume P (diamond s t c d) -
      volume P (diamond s t a c) * volume P (diamond s t b d) +
      volume P (diamond s t a d) * volume P (diamond s t b c) : ℝ) : ℂ) = 0 := by
    push_cast
    linear_combination hp
  exact_mod_cast (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hn)

/-- Reverse determinant of the real part of a two-by-two matching rectangle. -/
def rectangle (P : ι → Fin 2 → ℂ) (I J : Four ι) : ℝ :=
  (firstPair P I * secondPair P J).re * (secondPair P I * firstPair P J).re -
    (firstPair P I * firstPair P J).re * (secondPair P I * secondPair P J).re

theorem rectangle_eq_volume (P : ι → Fin 2 → ℂ) (I J : Four ι) :
    rectangle P I J = volume P I * volume P J := by
  simp [rectangle,volume,Complex.mul_re,Complex.mul_im,Complex.star_def]
  ring

def discriminant (a b c : ℝ) : ℝ := a^2+b^2+c^2-2*(a*b+a*c+b*c)

theorem product_discriminant {a b c x y z : ℝ} (h₁ : a-b+c = 0) (h₂ : x-y+z = 0) :
    discriminant (a*x) (b*y) (c*z) = (a*y-b*x)^2 := by
  have hc : c = b-a := by linear_combination h₁
  have hz : z = y-x := by linear_combination h₂
  rw [hc,hz]
  unfold discriminant
  ring

/-- The discriminant of the three complementary products for two fixed pairs and four other indices. -/
def pairedDiscriminant (t : Four ι → Four ι → ℝ) (s₀ s₁ t₀ t₁ a b c d : ι) : ℝ :=
  discriminant
    (t (diamond s₀ s₁ a b) (diamond t₀ t₁ c d) * t (diamond s₀ s₁ c d) (diamond t₀ t₁ a b))
    (t (diamond s₀ s₁ a c) (diamond t₀ t₁ b d) * t (diamond s₀ s₁ b d) (diamond t₀ t₁ a c))
    (t (diamond s₀ s₁ a d) (diamond t₀ t₁ b c) * t (diamond s₀ s₁ b c) (diamond t₀ t₁ a d))

/-- Every actual complex binary configuration gives a nonnegative paired discriminant. -/
theorem nonneg (P : ι → Fin 2 → ℂ) (s₀ s₁ t₀ t₁ a b c d : ι) :
    0 ≤ pairedDiscriminant (rectangle P) s₀ s₁ t₀ t₁ a b c d := by
  let V := volume P
  have h (i j k l : ι) :
      rectangle P (diamond s₀ s₁ i j) (diamond t₀ t₁ k l) *
        rectangle P (diamond s₀ s₁ k l) (diamond t₀ t₁ i j) =
      (V (diamond s₀ s₁ i j) * V (diamond s₀ s₁ k l)) *
        (V (diamond t₀ t₁ i j) * V (diamond t₀ t₁ k l)) := by
    rw [rectangle_eq_volume,rectangle_eq_volume]
    change _ = (volume P _ * volume P _) * (volume P _ * volume P _)
    ring
  unfold pairedDiscriminant
  rw [h,h,h,product_discriminant (volume_plucker P s₀ s₁ a b c d) (volume_plucker P t₀ t₁ a b c d)]
  exact sq_nonneg _

end OMA.MDO4.PairedMatchingDiscriminant
