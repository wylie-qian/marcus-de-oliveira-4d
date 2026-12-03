import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-! The genuine unitary budget on the specified dense one-principal supports. -/

namespace OMA.MDO4.SpectralMatching

open scoped BigOperators Matrix

open Matrix

set_option maxRecDepth 8000 in
def basisIndex : Fin 14 → Fin 24 := ![0,1,2,3,4,6,7,8,9,10,12,13,16,18]

set_option maxRecDepth 8000 in
def hessian {K : Type*} [CommRing K] (x : Fin 14 → K) : Matrix (Fin 14) (Fin 14) K :=
  !![-2 * x 6, x 5 + x 6, 2 * x 6, -x 6, -x 6, x 1 + x 6, -2 * x 0 + x 1 - x 10 + x 12 + x 13 + 2 * x 2 - x 3 - x 4 + x 5 - 2 * x 6 - x 7 + x 8, -x 6, -x 13 + x 6, 0, -x 6, 0, x 6, x 6 - x 8;
    x 5 + x 6, -2 * x 5, -x 5 - x 6, x 5, x 5, x 0 - 2 * x 1 + x 10 - x 12 - x 13 - x 2 + x 3 + x 4 - 2 * x 5 + x 6 + x 7 - x 8, x 0 - x 2 + x 5, -x 10 + x 13 + x 5, x 10 - x 5, 0, x 5 - x 7 + x 8, 0, -x 5, -x 5 + x 7;
    2 * x 6, -x 5 - x 6, -2 * x 6, x 6, x 6, -x 1 - x 6, 2 * x 0 - x 1 + x 10 - x 13 - 2 * x 2 + x 3 + x 4 - x 5 + 2 * x 6 + x 7 - x 8, x 6, x 13 - x 6, -x 11, x 6, -x 9, 0, -x 6 + x 8;
    -x 6, x 5, x 6, 0, -x 5, x 1 + x 13 - x 4, -x 0 - x 10 + x 2, -x 13, 0, x 10, -x 6 + x 9, 0, 0, x 5 - x 7;
    -x 6, x 5, x 6, -x 5, 0, x 1 - x 3 + x 8, -x 0 + x 2 - x 7, x 11 - x 6, -x 10 + x 5, 0, -x 8, x 7, 0, 0;
    x 1 + x 6, x 0 - 2 * x 1 + x 10 - x 12 - x 13 - x 2 + x 3 + x 4 - 2 * x 5 + x 6 + x 7 - x 8, -x 1 - x 6, x 1 + x 13 - x 4, x 1 - x 3 + x 8, -2 * x 1, x 0 + x 1 - x 2, x 1, -x 1 + x 4, 0, x 1, 0, -x 1, -x 1 + x 3;
    -2 * x 0 + x 1 - x 10 + x 12 + x 13 + 2 * x 2 - x 3 - x 4 + x 5 - 2 * x 6 - x 7 + x 8, x 0 - x 2 + x 5, 2 * x 0 - x 1 + x 10 - x 13 - 2 * x 2 + x 3 + x 4 - x 5 + 2 * x 6 + x 7 - x 8, -x 0 - x 10 + x 2, -x 0 + x 2 - x 7, x 0 + x 1 - x 2, -2 * x 0 + 2 * x 2, -x 0 + x 2 - x 4, x 0 - x 2, 0, -x 0 + x 2 - x 3, 0, x 0, x 0 - x 2;
    -x 6, -x 10 + x 13 + x 5, x 6, -x 13, x 11 - x 6, x 1, -x 0 + x 2 - x 4, 0, 0, 0, -x 1, x 4, 0, x 1 - x 3;
    -x 13 + x 6, x 10 - x 5, x 13 - x 6, 0, -x 10 + x 5, -x 1 + x 4, x 0 - x 2, 0, 0, 0, x 1 - x 4, 0, 0, -x 0 + x 2;
    0, 0, -x 11, x 10, 0, 0, 0, 0, 0, 0, x 3, -x 2, 0, 0;
    -x 6, x 5 - x 7 + x 8, x 6, -x 6 + x 9, -x 8, x 1, -x 0 + x 2 - x 3, -x 1, x 1 - x 4, x 3, 0, 0, 0, 0;
    0, 0, -x 9, 0, x 7, 0, 0, x 4, 0, -x 2, 0, 0, 0, 0;
    x 6, -x 5, 0, 0, 0, -x 1, x 0, 0, 0, 0, 0, 0, 0, 0;
    x 6 - x 8, -x 5 + x 7, -x 6 + x 8, x 5 - x 7, 0, -x 1 + x 3, x 0 - x 2, x 1 - x 3, -x 0 + x 2, 0, 0, 0, 0, 0]

set_option maxRecDepth 8000 in
theorem sum14 {K : Type*} [AddCommMonoid K] (v : Fin 14 → K) :
    ∑ i, v i = v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9 + v 10 + v 11 + v 12 + v 13 := by
  simp [Fin.sum_univ_succ, add_assoc]

end OMA.MDO4.SpectralMatching

namespace OMA.MDO4.RelaxedOrders

abbrev Perm := Equiv.Perm (Fin 4)

def permutation : Fin 24 → Perm := ![
  ⟨![0,1,2,3], ![0,1,2,3], by decide, by decide⟩,
  ⟨![0,1,3,2], ![0,1,3,2], by decide, by decide⟩,
  ⟨![0,2,1,3], ![0,2,1,3], by decide, by decide⟩,
  ⟨![0,2,3,1], ![0,3,1,2], by decide, by decide⟩,
  ⟨![0,3,1,2], ![0,2,3,1], by decide, by decide⟩,
  ⟨![0,3,2,1], ![0,3,2,1], by decide, by decide⟩,
  ⟨![1,0,2,3], ![1,0,2,3], by decide, by decide⟩,
  ⟨![1,0,3,2], ![1,0,3,2], by decide, by decide⟩,
  ⟨![1,2,0,3], ![2,0,1,3], by decide, by decide⟩,
  ⟨![1,2,3,0], ![3,0,1,2], by decide, by decide⟩,
  ⟨![1,3,0,2], ![2,0,3,1], by decide, by decide⟩,
  ⟨![1,3,2,0], ![3,0,2,1], by decide, by decide⟩,
  ⟨![2,0,1,3], ![1,2,0,3], by decide, by decide⟩,
  ⟨![2,0,3,1], ![1,3,0,2], by decide, by decide⟩,
  ⟨![2,1,0,3], ![2,1,0,3], by decide, by decide⟩,
  ⟨![2,1,3,0], ![3,1,0,2], by decide, by decide⟩,
  ⟨![2,3,0,1], ![2,3,0,1], by decide, by decide⟩,
  ⟨![2,3,1,0], ![3,2,0,1], by decide, by decide⟩,
  ⟨![3,0,1,2], ![1,2,3,0], by decide, by decide⟩,
  ⟨![3,0,2,1], ![1,3,2,0], by decide, by decide⟩,
  ⟨![3,1,0,2], ![2,1,3,0], by decide, by decide⟩,
  ⟨![3,1,2,0], ![3,1,2,0], by decide, by decide⟩,
  ⟨![3,2,0,1], ![2,3,1,0], by decide, by decide⟩,
  ⟨![3,2,1,0], ![3,2,1,0], by decide, by decide⟩]

end OMA.MDO4.RelaxedOrders

namespace OMA.MDO4.SpectralCubic

open scoped BigOperators Matrix Topology

open Matrix SpectralMatching

open RelaxedOrders (permutation)

set_option maxRecDepth 8000 in
def products {K : Type*} [CommRing K] (A : Matrix (Fin 4) (Fin 4) K) : Fin 24 → K :=
  fun p => ∏ i, A i (permutation p i)

set_option maxRecDepth 8000 in
def coordinates {K : Type*} [CommRing K] (A : Matrix (Fin 4) (Fin 4) K) : Fin 14 → K :=
  fun i => products A (basisIndex i)

set_option maxRecDepth 8000 in
private def otherIndices (i : Fin 4) : Fin 3 → Fin 4 :=
  (![![1,2,3], ![0,2,3], ![0,1,3], ![0,1,2]] : Fin 4 → Fin 3 → Fin 4) i

set_option maxRecDepth 8000 in
def minor3 {K : Type*} [CommRing K] (A : Matrix (Fin 4) (Fin 4) K) (i j : Fin 4) : K :=
  (A.submatrix (otherIndices i) (otherIndices j)).det

set_option maxRecDepth 8000 in
private theorem minor3_expand {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) (i j : Fin 4) :
    minor3 A i j =
      let z r s := A (otherIndices i r) (otherIndices j s)
      z 0 0 * z 1 1 * z 2 2 - z 0 0 * z 1 2 * z 2 1
      - z 0 1 * z 1 0 * z 2 2 + z 0 1 * z 1 2 * z 2 0
      + z 0 2 * z 1 0 * z 2 1 - z 0 2 * z 1 1 * z 2 0 :=
  Matrix.det_fin_three (A.submatrix (otherIndices i) (otherIndices j))

set_option maxRecDepth 8000 in
private def minorQuadrics {K : Type*} [CommRing K] (A : Matrix (Fin 4) (Fin 4) K) : Fin 14 → K :=
  let m := minor3 A
  ![A 0 1 * A 1 0 * A 2 3 * A 3 2 *
      (-A 0 0 * m 0 0 + A 1 0 * m 1 0 + A 1 2 * m 1 2 + A 3 1 * m 3 1),
    A 0 1 * A 1 0 * A 3 3 *
      (A 0 2 * A 2 1 * m 0 1 - A 0 2 * A 2 2 * m 0 2 - A 2 2 * A 2 3 * m 2 3 -
        A 2 1 * A 3 2 * m 3 1 + A 2 2 * A 3 3 * m 3 3),
    A 0 1 * A 1 0 * A 2 3 * A 3 2 *
      (A 0 0 * m 0 0 - A 0 1 * m 0 1 - A 1 3 * m 1 3 - A 2 1 * m 2 1),
    A 0 1 * A 1 0 * A 2 1 * A 3 2 * A 3 3 * m 3 1,
    A 0 1 * A 1 0 * A 1 2 * A 2 3 * A 3 3 * m 1 3,
    A 0 0 * A 2 3 * A 3 2 *
      (-A 1 1 * A 1 2 * m 1 2 - A 1 1 * A 2 0 * m 2 0 + A 1 2 * A 2 1 * m 2 2 -
        A 1 1 * A 3 2 * m 3 2 + A 1 1 * A 3 3 * m 3 3),
    A 0 0 * A 3 3 *
      (-A 0 2 * A 1 1 * A 2 1 * m 0 1 + A 0 2 * A 1 1 * A 2 2 * m 0 2 +
        (A 1 1 * A 2 2 - A 1 2 * A 2 1) * A 2 3 * m 2 3 + A 1 1 * A 2 1 * A 3 2 * m 3 1 -
        A 1 2 * A 2 1 * A 3 2 * m 3 2 - (A 1 1 * A 2 2 - A 1 2 * A 2 1) * A 3 3 * m 3 3),
    A 0 0 * A 1 0 * A 2 1 * A 2 3 * A 3 2 * m 2 0,
    -(A 0 0 * A 1 0 * A 2 1 * A 3 2 * A 3 3 * m 3 0),
    0,
    A 0 0 * A 0 1 * A 1 2 * A 2 3 * A 3 2 * m 0 2,
    0,
    0,
    -(A 0 0 * A 0 1 * A 1 2 * A 2 3 * A 3 3 * m 0 3)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8500000 in
private theorem hessian_coordinates_formula {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) (i : Fin 14) :
    (hessian (coordinates A) *ᵥ coordinates A) i = 2 * minorQuadrics A i := by
  fin_cases i <;>
    simp [hessian, coordinates, products, permutation, basisIndex, Matrix.mulVec, dotProduct,
      sum14, Fin.prod_univ_four, minorQuadrics, minor3_expand, otherIndices] <;> ring

set_option maxRecDepth 8000 in
theorem hessian_coordinates_of_minors {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) (hm : ∀ i j, minor3 A i j = 0) :
    hessian (coordinates A) *ᵥ coordinates A = 0 := by
  funext i
  rw [hessian_coordinates_formula]
  fin_cases i <;> simp [minorQuadrics, hm]

set_option maxRecDepth 8000 in
theorem minors_eq_zero_of_rank_le_two {K : Type*} [Field K]
    (A : Matrix (Fin 4) (Fin 4) K) (hr : A.rank ≤ 2) : ∀ i j, minor3 A i j = 0 := by
  intro i j
  by_contra h
  have hl := Matrix.rank_of_det_ne_zero h
  have hu := (Matrix.rank_submatrix_le A (otherIndices i) (otherIndices j)).trans hr
  rw [hl] at hu
  norm_num at hu

set_option maxRecDepth 8000 in
theorem hessian_coordinates_of_rank_le_two {K : Type*} [Field K]
    (A : Matrix (Fin 4) (Fin 4) K) (hr : A.rank ≤ 2) :
    hessian (coordinates A) *ᵥ coordinates A = 0 :=
  hessian_coordinates_of_minors A (minors_eq_zero_of_rank_le_two A hr)

set_option maxRecDepth 8000 in
def ones {K : Type*} [One K] : Fin 14 → K := fun _ => 1

set_option maxRecDepth 8000 in
def polar {K : Type*} [CommRing K] (u v w : Fin 14 → K) : K :=
  u ⬝ᵥ (hessian v *ᵥ w)

set_option maxRecDepth 8000 in
def cubic {K : Type*} [CommRing K] (x : Fin 14 → K) : K := polar x x x

set_option maxRecDepth 8000 in
def quadratic {K : Type*} [CommRing K] (x : Fin 14 → K) : K := polar x ones x

set_option maxRecDepth 8000 in
theorem hessian_transpose {K : Type*} [CommRing K] (x : Fin 14 → K) :
    (hessian x).transpose = hessian x := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxRecDepth 8000 in
theorem hessian_mulVec_swap {K : Type*} [CommRing K] (x y : Fin 14 → K) :
    hessian x *ᵥ y = hessian y *ᵥ x := by
  ext i
  fin_cases i <;> simp [hessian, mulVec, dotProduct, sum14] <;> ring

set_option maxRecDepth 8000 in
theorem hessian_add {K : Type*} [CommRing K] (x y : Fin 14 → K) :
    hessian (x + y) = hessian x + hessian y := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [hessian_mulVec_swap (x+y), mulVec_add, ← hessian_mulVec_swap x,
    ← hessian_mulVec_swap y, add_mulVec]

set_option maxRecDepth 8000 in
theorem hessian_smul {K : Type*} [CommRing K] (r : K) (x : Fin 14 → K) :
    hessian (r • x) = r • hessian x := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [hessian_mulVec_swap (r • x), mulVec_smul, ← hessian_mulVec_swap x, smul_mulVec]

set_option maxRecDepth 8000 in
theorem hessian_zero {K : Type*} [CommRing K] : hessian (0 : Fin 14 → K) = 0 := by
  simpa using hessian_smul (0 : K) (0 : Fin 14 → K)

set_option maxRecDepth 8000 in
theorem polar_exchange_outer {K : Type*} [CommRing K] (u v w : Fin 14 → K) :
    polar u v w = polar w v u := by
  unfold polar
  rw [dotProduct_mulVec, ← mulVec_transpose, hessian_transpose, dotProduct_comm]

set_option maxRecDepth 8000 in
theorem polar_exchange_last {K : Type*} [CommRing K] (u v w : Fin 14 → K) :
    polar u v w = polar u w v := by
  unfold polar
  rw [hessian_mulVec_swap v w]

set_option maxRecDepth 8000 in
theorem cubic_add_smul {K : Type*} [CommRing K] (x d : Fin 14 → K) (t : K) :
    cubic (x + t • d) = cubic x + 3*t*polar x d x + 3*t^2*polar d x d + t^3*cubic d := by
  have h₁ := polar_exchange_last x x d
  have h₂ : polar d x x = polar x d x := (polar_exchange_outer d x x).trans h₁
  have h₃ := polar_exchange_last d d x
  have h₄ : polar x d d = polar d x d := (polar_exchange_outer x d d).trans h₃
  unfold cubic at *
  simp only [polar, hessian_add, hessian_smul, add_mulVec, mulVec_add, smul_mulVec,
    mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul] at h₁ h₂ h₃ h₄ ⊢
  rw [h₁, h₂, h₃, h₄]
  ring

set_option maxRecDepth 8000 in
theorem hessian_ones_mulVec_ones {K : Type*} [CommRing K] :
    hessian (ones : Fin 14 → K) *ᵥ ones = 0 := by
  ext i
  fin_cases i <;> simp [hessian, ones, mulVec, dotProduct, sum14] <;> ring

set_option maxRecDepth 8000 in
theorem cubic_negShift {K : Type*} [CommRing K] (g : Fin 14 → K) (M : K) :
    cubic (M • ones - g) = 3*M*quadratic g - cubic g := by
  have hn : hessian (-g) = -hessian g := by
    simpa only [neg_one_smul] using hessian_smul (-1 : K) g
  have hc : cubic (-g) = -cubic g := by simp [cubic, polar, hn, neg_mulVec_neg]
  have hk : polar (-g) ones (-g) = quadratic g := by
    simp only [quadratic, polar, mulVec_neg, neg_dotProduct_neg]
  have hcoeff : polar ones (-g) ones = 0 := by
    rw [polar_exchange_last, polar_exchange_outer]
    simp [polar, hessian_ones_mulVec_ones]
  have hu : cubic (ones : Fin 14 → K) = 0 := by
    simp [cubic, polar, hessian_ones_mulVec_ones]
  rw [sub_eq_add_neg, add_comm, cubic_add_smul, hc, hk, hcoeff, hu]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_imag_quadrics (z : Fin 14 → ℂ) (hz : hessian z *ᵥ z = 0) :
    let x := fun i => (z i).re
    let y := fun i => (z i).im
    hessian x *ᵥ y = 0 ∧ hessian x *ᵥ x = hessian y *ᵥ y := by
  dsimp only
  constructor
  · ext i
    have h := congrArg Complex.im (congrFun hz i)
    fin_cases i <;>
      simp [hessian, mulVec, dotProduct, sum14, Complex.mul_re, Complex.add_re,
        Complex.sub_re, Complex.neg_re, Complex.mul_im, Complex.add_im,
        Complex.sub_im, Complex.neg_im] at h ⊢ <;> linarith only [h]
  · ext i
    have h := congrArg Complex.re (congrFun hz i)
    fin_cases i <;>
      simp [hessian, mulVec, dotProduct, sum14, Complex.mul_re, Complex.add_re,
        Complex.sub_re, Complex.neg_re, Complex.mul_im, Complex.add_im,
        Complex.sub_im, Complex.neg_im] at h ⊢ <;> linarith only [h]

set_option maxRecDepth 8000 in
theorem polar_eq_of_quadrics (x y : Fin 14 → ℝ)
    (h : hessian x *ᵥ x = hessian y *ᵥ y) (u : Fin 14 → ℝ) :
    polar x u x = polar y u y := by
  have hx : polar x u x = polar u x x :=
    (polar_exchange_last x u x).trans (polar_exchange_outer x x u)
  have hy : polar y u y = polar u y y :=
    (polar_exchange_last y u y).trans (polar_exchange_outer y y u)
  rw [hx, hy]
  unfold polar
  rw [h]

set_option maxRecDepth 8000 in
theorem real_constraints_of_rank_le_two (A : Matrix (Fin 4) (Fin 4) ℂ) (hr : A.rank ≤ 2) :
    let x := fun i => (coordinates A i).re
    cubic x = 0 ∧ (hessian x).det = 0 := by
  let x := fun i => (coordinates A i).re
  let y := fun i => (coordinates A i).im
  obtain ⟨hk, hq⟩ : hessian x *ᵥ y = 0 ∧ hessian x *ᵥ x = hessian y *ᵥ y :=
    real_imag_quadrics _ (hessian_coordinates_of_rank_le_two A hr)
  change cubic x = 0 ∧ (hessian x).det = 0
  constructor
  · rw [cubic, polar_eq_of_quadrics x y hq x]
    simp [polar, hk]
  · by_contra hdet
    have hy : y = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hk
    have hx : x = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet (by simpa [hy] using hq)
    simp [hx, hessian_zero] at hdet

set_option maxRecDepth 8000 in
def interpolate {K : Type*} [CommRing K] (x : Fin 14 → K) : Fin 24 → K :=
  ![x 0, x 1, x 2, x 3, x 4, x 0 - x 1 - x 2 + x 3 + x 4,
    x 5, x 6, x 7, x 8, x 9, x 5 - x 6 - x 7 + x 8 + x 9,
    x 10, x 11, x 0 - x 2 - x 5 + x 7 + x 10, x 1 - x 3 - x 6 + x 8 + x 11,
    x 12, -x 0 + x 1 + x 2 - x 3 + x 5 - x 6 - x 7 + x 8 + x 12,
    x 13, x 5 - x 6 - x 10 + x 11 + x 13, x 1 - x 4 - x 6 + x 9 + x 13,
    x 1 + x 2 - x 3 - x 4 + x 5 - 2*x 6 - x 7 + x 8 + x 9 - x 10 + x 11 + x 13,
    -x 0 + x 1 + x 2 - x 4 + x 5 - x 6 - x 10 + x 12 + x 13,
    -x 0 + x 1 + 2*x 2 - x 3 - x 4 + x 5 - x 6 - x 7 + x 8 - x 10 + x 12 + x 13]

set_option maxRecDepth 8000 in
private def interpolationMinors {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) : Fin 24 → K :=
  let m i j := A i j * minor3 A i j
  ![0, 0, 0, 0, 0, -m 0 0, 0, 0, 0, 0, 0, -m 0 1, 0, 0, -m 3 3, -m 2 3,
    0, -m 0 2 - m 2 3 + m 3 3, 0, -m 1 0, -m 3 2,
    m 0 3 - m 1 0 - m 1 2 - m 3 2, -m 2 0 - m 3 2 + m 3 3,
    m 0 0 - m 1 0 - m 1 2 - m 3 1]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem products_interpolation_formula {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) (p : Fin 24) :
    products A p - interpolate (coordinates A) p = interpolationMinors A p := by
  fin_cases p <;>
    simp [interpolate, coordinates, products, permutation, basisIndex, Fin.prod_univ_four,
      interpolationMinors, minor3_expand, otherIndices] <;> ring

set_option maxRecDepth 8000 in
theorem interpolate_coordinates_of_rank_le_two {K : Type*} [Field K]
    (A : Matrix (Fin 4) (Fin 4) K) (hr : A.rank ≤ 2) : interpolate (coordinates A) = products A := by
  have hm := minors_eq_zero_of_rank_le_two A hr
  funext p
  symm
  apply sub_eq_zero.mp
  rw [products_interpolation_formula]
  fin_cases p <;> simp [interpolationMinors, hm]

end OMA.MDO4.SpectralCubic

namespace OMA.MDO4

open scoped BigOperators ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def weight (U : unitary (Matrix n n ℂ)) (σ : Equiv.Perm n) : ℝ :=
  (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ r, U.val r (σ r)) * (star U.val).det).re

end OMA.MDO4

namespace OMA.MDO4

open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def blockMass (w : Equiv.Perm n → ℝ) (I J : Finset n) : ℝ :=
  ∑ σ : Equiv.Perm n, if I.image σ = J then w σ else 0

end OMA.MDO4

namespace OMA.MDO4.SpectralOrbit

open scoped BigOperators Matrix Quaternion

abbrev Perm := Equiv.Perm (Fin 4)

abbrev Unitary4 := unitary (Matrix (Fin 4) (Fin 4) ℂ)

end OMA.MDO4.SpectralOrbit

namespace OMA.MDO4.BlockGapCoordinates

open scoped BigOperators Matrix

open RelaxedOrders (permutation)

open SpectralMatching (basisIndex)

open SpectralCubic (interpolate)

set_option maxRecDepth 8192 in
def blockSets : Fin 13 → Finset (Fin 4) × Finset (Fin 4) :=
  ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]

set_option maxRecDepth 8192 in
def blockIndicatorInt (I J : Finset (Fin 4)) (p : Fin 24) : ℤ :=
  if I.image (permutation p) = J then 1 else 0

set_option maxRecDepth 8192 in
def exceptionalInt : Fin 24 → ℤ :=
  ![2,1,1,1,0,1,1,0,0,0,0,1,1,0,1,0,0,0,0,0,1,1,0,0]

set_option maxRecDepth 8192 in
def ordinaryInt : Fin 13 → Fin 24 → ℤ :=
  ![
    ![1,1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![1,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0],
    ![1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1],
    ![1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![1,1,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,1,1,0,0],
    ![1,0,0,0,0,1,1,0,0,0,0,1,0,0,0,0,0,0,0,1,0,1,0,0],
    ![1,0,1,0,0,0,1,0,1,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0],
    ![0,0,1,1,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,1,1,0,0],
    ![0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0],
    ![0,0,0,0,0,0,1,0,0,0,0,1,1,0,0,0,0,1,0,0,0,0,0,0],
    ![0,0,0,1,0,1,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,1,0,1,0,0,0]]

set_option maxRecDepth 8192 in
def exceptional (p : Fin 24) : ℝ := exceptionalInt p

set_option maxRecDepth 8192 in
def ordinary (i : Fin 13) (p : Fin 24) : ℝ := ordinaryInt i p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem ordinaryInt_eq_blockIndicator (i : Fin 13) (p : Fin 24) :
    ordinaryInt i p = blockIndicatorInt (blockSets i).1 (blockSets i).2 p := by
  revert i p
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem exceptionalInt_eq_blocks (p : Fin 24) :
    2 * exceptionalInt p =
      (∑ i : Fin 4, blockIndicatorInt {i} {i} p) +
      blockIndicatorInt {0,1} {0,2} p + blockIndicatorInt {0,1} {1,3} p -
      blockIndicatorInt {0,2} {0,1} p - blockIndicatorInt {0,2} {2,3} p := by
  revert p
  decide +kernel

set_option maxRecDepth 8192 in
noncomputable def expectation (w : SpectralOrbit.Perm → ℝ) :
    (Fin 24 → ℝ) →ₗ[ℝ] ℝ where
  toFun g := ∑ p, g p * w (permutation p)
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a x := by simp [mul_assoc, Finset.mul_sum]

set_option maxRecDepth 8192 in
noncomputable def ordinaryCost (w : SpectralOrbit.Perm → ℝ) (i : Fin 13) : ℝ :=
  blockMass w (blockSets i).1 (blockSets i).2

end OMA.MDO4.BlockGapCoordinates

namespace OMA.MDO4.BlockGapRelabel

open scoped BigOperators Matrix

open SpectralOrbit (Perm Unitary4)

open RelaxedOrders (permutation)

open BlockGapCoordinates (expectation exceptional ordinary ordinaryCost)

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

def relabelPerm (row col : Perm) : Perm ≃ Perm where
  toFun σ := col * σ * row⁻¹
  invFun σ := col⁻¹ * σ * row
  left_inv σ := by group
  right_inv σ := by group

theorem prod_submatrix (A : Mat) (row col σ : Perm) :
    (∏ i, (A.submatrix row col) i (σ i)) = ∏ i, A i (relabelPerm row col σ i) := by
  simpa [relabelPerm, Equiv.Perm.mul_apply] using
    Equiv.prod_comp row (fun i => A i ((col * σ * row⁻¹) i))

set_option maxHeartbeats 12000000 in
private theorem permutation_bijective : Function.Bijective permutation := by decide +kernel

noncomputable def permutationEquiv : Fin 24 ≃ Perm := Equiv.ofBijective permutation permutation_bijective

noncomputable def rankTwoGap (A : Mat) (M : ℝ) (p : Fin 24) : ℝ :=
  M - (SpectralCubic.products A p).re

end OMA.MDO4.BlockGapRelabel

namespace OMA.MDO4.RankTwoSupport

open scoped BigOperators Matrix

theorem exists_two_factors (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2) :
    ∃ (L : Matrix (Fin 4) (Fin 2) ℂ) (R : Matrix (Fin 2) (Fin 4) ℂ), A = L * R := by
  classical
  let W := LinearMap.range A.mulVecLin
  let B : Module.Basis (Fin A.rank) ℂ W := Module.finBasis ℂ W
  let v (j : Fin 4) : W := ⟨A.col j, by
    change A.col j ∈ LinearMap.range A.mulVecLin
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩⟩
  let L : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of fun i k =>
    if hk : k.val < A.rank then (B ⟨k.val, hk⟩).val i else 0
  let R : Matrix (Fin 2) (Fin 4) ℂ := Matrix.of fun k j =>
    if hk : k.val < A.rank then B.repr (v j) ⟨k.val, hk⟩ else 0
  let e := Fin.castLEEmb hA
  refine ⟨L, R, ?_⟩
  ext i j
  have hs : (∑ k : Fin A.rank, (B k).val i * B.repr (v j) k) = A i j := by
    have h := congrArg (fun x : W => x.val i) (B.sum_repr (v j))
    change ((↑(∑ k, B.repr (v j) k • B k) : Fin 4 → ℂ) i) = A i j at h
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at h
    exact (Finset.sum_congr rfl (fun k _ => mul_comm ((B k).val i) _)).trans h
  calc
    A i j = ∑ k : Fin A.rank, (B k).val i * B.repr (v j) k := hs.symm
    _ = ∑ k ∈ Finset.univ.map e, L i k * R k j := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro k _
      simp [L, R, e, Fin.castLEEmb]
    _ = (L * R) i j := by
      rw [Matrix.mul_apply]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have h : ¬ k.val < A.rank := by
        intro hlt
        exact hk (Finset.mem_map.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [L, h]

end OMA.MDO4.RankTwoSupport

namespace OMA.MDO4.SevenContactTarget

open scoped BigOperators

open BlockGapCoordinates (expectation exceptional ordinary ordinaryCost)

open BlockGapRelabel (Mat rankTwoGap permutationEquiv)

open MvPolynomial (aeval)

open SpectralOrbit (Perm Unitary4)

noncomputable def positiveSupport (x : Fin 13 → ℝ) : Finset (Fin 13) := by
  classical
  exact Finset.univ.filter fun i => 0 < x i

end OMA.MDO4.SevenContactTarget

namespace OMA.MDO4.BudgetSymmetry

open scoped Matrix BigOperators

open SpectralOrbit (Perm Unitary4)

open BlockGapRelabel (Mat rankTwoGap relabelPerm)

open BlockGapCoordinates (expectation exceptional ordinary ordinaryCost)

open SevenContactTarget (positiveSupport)

open RelaxedOrders (permutation)

section Transport

variable {q : Perm} {flip : Bool} {v : Fin 24 ≃ Fin 24} {a : Fin 13 ≃ Fin 13}

end Transport

def BudgetOn (S : Finset (Fin 13)) : Prop :=
  ∀ (U : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 → 0 < μ → (∀ i, 0 ≤ x i) →
    (∀ p, rankTwoGap A M p = μ * (exceptional p + ∑ i, x i * ordinary i p)) →
    positiveSupport x = S → expectation (weight U) exceptional < 0 →
      -expectation (weight U) exceptional ≤ ∑ i, x i * ordinaryCost (weight U) i

end OMA.MDO4.BudgetSymmetry

namespace OMA.MDO4.CanonicalContactNormalization

open scoped BigOperators Matrix

open BlockGapCoordinates (blockSets blockIndicatorInt exceptional exceptionalInt ordinary ordinaryCost expectation)

open BlockGapRelabel (Mat permutationEquiv rankTwoGap)

open RelaxedOrders (permutation)

open SpectralOrbit (Perm Unitary4)

def indicator (I J : Finset (Fin 4)) (s : Perm) : ℝ :=
  if I.image s = J then 1 else 0

noncomputable def ray (s : Perm) : ℝ :=
  ((∑ i, indicator {i} {i} s) + indicator {0,1} {0,2} s + indicator {0,1} {1,3} s
    - indicator {0,2} {0,1} s - indicator {0,2} {2,3} s) / 2

def axis (i : Fin 13) := indicator (blockSets i).1 (blockSets i).2

private theorem indicator_at (q : Fin 24) (I J : Finset (Fin 4)) :
    (blockIndicatorInt I J q : ℝ) = indicator I J (permutation q) := by
  unfold blockIndicatorInt indicator
  split <;> norm_num

theorem ordinary_at (i : Fin 13) (q : Fin 24) : ordinary i q = axis i (permutation q) := by
  unfold ordinary axis
  rw [BlockGapCoordinates.ordinaryInt_eq_blockIndicator]
  exact indicator_at q _ _

theorem exceptional_at (q : Fin 24) : exceptional q = ray (permutation q) := by
  have h := congrArg (fun a : ℤ => (a : ℝ)) (BlockGapCoordinates.exceptionalInt_eq_blocks q)
  push_cast at h
  simp only [indicator_at] at h
  unfold exceptional ray
  linarith only [h]

theorem mean_ray (V : Unitary4) :
    expectation (weight V) exceptional = ∑ s, ray s * weight V s := by
  change (∑ q, exceptional q * weight V (permutation q)) = _
  simp_rw [exceptional_at]
  exact Equiv.sum_comp permutationEquiv (fun s => ray s * weight V s)

end OMA.MDO4.CanonicalContactNormalization

namespace OMA.MDO4.PrincipalPairClosed

open scoped BigOperators Matrix

open BlockGapCoordinates (ordinary exceptional expectation ordinaryCost)

open BlockGapRelabel (Mat rankTwoGap permutationEquiv)

open SpectralOrbit (Perm Unitary4)

open RelaxedOrders (permutation)

open SevenContactTarget (positiveSupport)

open CanonicalContactNormalization (ray axis ordinary_at exceptional_at mean_ray)

open BudgetSymmetry (BudgetOn)

def RawGap (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ) : Prop :=
  ∀ s : Perm, M - (∏ r, A r (s r)).re = μ * (ray s + ∑ i, x i * axis i s)

theorem rawGap_iff (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ) :
    RawGap A M μ x ↔ ∀ p, rankTwoGap A M p = μ * (exceptional p + ∑ i, x i * ordinary i p) := by
  constructor
  · intro h p
    have hp := h (permutation p)
    change rankTwoGap A M p = μ * (ray (permutation p) + ∑ i, x i * axis i (permutation p)) at hp
    simpa only [← exceptional_at, ← ordinary_at] using hp
  · intro h s
    obtain ⟨p, rfl⟩ := permutationEquiv.surjective s
    have hp := h p
    rw [exceptional_at] at hp
    simp_rw [ordinary_at] at hp
    exact hp

end OMA.MDO4.PrincipalPairClosed

namespace OMA.MDO4.PairedMatchingDiscriminant

variable {ι : Type*}

abbrev Four (ι : Type*) := Fin 4 → ι

def bracket {K : Type*} [CommRing K] (P : ι → Fin 2 → K) (i j : ι) : K :=
  P i 0 * P j 1 - P i 1 * P j 0

def firstPair {K : Type*} [CommRing K] (P : ι → Fin 2 → K) (I : Four ι) : K :=
  bracket P (I 0) (I 1) * bracket P (I 2) (I 3)

def secondPair {K : Type*} [CommRing K] (P : ι → Fin 2 → K) (I : Four ι) : K :=
  bracket P (I 0) (I 2) * bracket P (I 1) (I 3)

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

def pairedDiscriminant (t : Four ι → Four ι → ℝ) (s₀ s₁ t₀ t₁ a b c d : ι) : ℝ :=
  discriminant
    (t (diamond s₀ s₁ a b) (diamond t₀ t₁ c d) * t (diamond s₀ s₁ c d) (diamond t₀ t₁ a b))
    (t (diamond s₀ s₁ a c) (diamond t₀ t₁ b d) * t (diamond s₀ s₁ b d) (diamond t₀ t₁ a c))
    (t (diamond s₀ s₁ a d) (diamond t₀ t₁ b c) * t (diamond s₀ s₁ b c) (diamond t₀ t₁ a d))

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

namespace OMA.MDO4.GaleMatchingCoordinates

open scoped BigOperators

open Matrix

open PairedMatchingDiscriminant (bracket)

open RelaxedOrders (permutation)

abbrev Edge := Fin 8 × Fin 8

abbrev Matching := List Edge

private inductive Law where
  | leaf (p : Fin 24)
  | split (a b c d : Fin 8) (plus minus : Fin 105)

private def matchingCodes : Fin 105 → ℕ := ![
  0xfac688, 0xf74688, 0xd7c688, 0xfab888, 0xf73888, 0xd7b888, 0xfa3a88, 0xf33a88, 0xd3ba88, 0xf63c88,
  0xf2bc88, 0xb3bc88, 0xd63e88, 0xd2be88, 0xb33e88, 0xfac650, 0xf74650, 0xd7c650, 0xfab850, 0xf73850,
  0xd7b850, 0xfa3a50, 0xf33a50, 0xd3ba50, 0xf63c50, 0xf2bc50, 0xb3bc50, 0xd63e50, 0xd2be50, 0xb33e50,
  0xfac458, 0xf74458, 0xd7c458, 0xfaa858, 0xf72858, 0xd7a858, 0xfa2a58, 0xf32a58, 0xd3aa58, 0xf62c58,
  0xf2ac58, 0xb3ac58, 0xd62e58, 0xd2ae58, 0xb32e58, 0xfab460, 0xf73460, 0xd7b460, 0xfaa660, 0xf72660,
  0xd7a660, 0xf9aa60, 0xef2a60, 0xcfaa60, 0xf5ac60, 0xeeac60, 0xafac60, 0xd5ae60, 0xceae60, 0xaf2e60,
  0xfa3468, 0xf33468, 0xd3b468, 0xfa2668, 0xf32668, 0xd3a668, 0xf9a868, 0xef2868, 0xcfa868, 0xf1ac68,
  0xee2c68, 0x8fac68, 0xd1ae68, 0xce2e68, 0x8f2e68, 0xf63470, 0xf2b470, 0xb3b470, 0xf62670, 0xf2a670,
  0xb3a670, 0xf5a870, 0xeea870, 0xafa870, 0xf1aa70, 0xee2a70, 0x8faa70, 0xb1ae70, 0xae2e70, 0x8eae70,
  0xd63478, 0xd2b478, 0xb33478, 0xd62678, 0xd2a678, 0xb32678, 0xd5a878, 0xcea878, 0xaf2878, 0xd1aa78,
  0xce2a78, 0x8f2a78, 0xb1ac78, 0xae2c78, 0x8eac78
]

private def linearCodes : Fin 105 → ℕ := ![
  0x124924ca48b, 0x126524922d2, 0x1265245a2d9, 0xa4d24cb44b, 0xa4924d348a, 0x1245249a4d1, 0xa4d2493452, 0xa492493492,
  0x124524924d2, 0xa2d24d364a, 0xa2d24cb64b, 0x1249248a493, 0x122924d268a, 0x12292492692, 0x1249245249a, 0x1249a2914d2,
  0x13452299319, 0x1344a49a2d9, 0xa4d24ca492, 0xa4924d2492, 0x1245249a492, 0xa4ca6cb452, 0xa48a4d3492, 0x1245229a4d2,
  0x94d26cb60b, 0x94d24cb64b, 0x124922924d2, 0x1149a49264b, 0x1149249364b, 0x1248a493492, 0x1249a2594d9, 0x132922994d9,
  0x1328a4d2492, 0xa4d2492492, 0xa2d24d2492, 0x122924d2492, 0xa4ca6cb44b, 0xa2c970b64b, 0x122914d2692, 0x94d26cb44b,
  0x94d16cb64b, 0x12491492692, 0x1149a492492, 0x114916cb64b, 0x124896cb64b, 0x124924914d9, 0x1249249149a, 0x12492492453,
  0x124924914d2, 0x124924912da, 0x1249249229a, 0x1249249248b, 0x12492492493, 0x1249249249a, 0x124924922d2, 0x124924924d2,
  0x12492492692, 0x124924922d9, 0x12492493492, 0x1249249364b, 0x1248a6ca492, 0x1248a4d2492, 0x1249229a492, 0x1248a692492,
  0x124896d2492, 0x124914d2492, 0x1249245a492, 0x1249249a492, 0x124924d2492, 0x12491692492, 0x12492692492, 0x12493492492,
  0x124916ca492, 0x1249a492492, 0x1249b25a492, 0x1169268a453, 0x11692492492, 0x1249229a4d1, 0x114d268a453, 0x114d16ca64b,
  0x124914d268a, 0x122d2492492, 0x124d2492492, 0x12692492492, 0x122d16ca64b, 0x124d268a453, 0x1269345229a, 0x124916ca64b,
  0x13492492492, 0x1349325a2d9, 0x1169a452453, 0x1169249344b, 0x1248a4d348a, 0x114da48a453, 0x114d16cb60b, 0x124896d364a,
  0x122d24ca492, 0x1a492492492, 0x1a65245a492, 0x122d16ca652, 0x1a49a45149a, 0x1a65b2192da, 0x12491692652, 0x1b4524594d9,
  0x1b453259319
]

private def laws : Fin 105 → Law := ![
  .split 0 1 4 5 51 66, .split 0 1 4 6 54 81, .split 0 1 4 7 57 96, .split 0 1 6 7 88 103,
  .split 0 1 5 7 73 100, .split 0 1 5 6 70 85, .split 0 1 6 7 89 104, .split 0 1 4 7 58 97,
  .split 0 1 4 6 55 82, .split 0 1 5 7 74 101, .split 0 1 4 7 59 98, .split 0 1 4 5 52 67,
  .split 0 1 5 6 71 86, .split 0 1 4 6 56 83, .split 0 1 4 5 53 68, .split 0 2 4 5 48 63,
  .split 0 2 4 6 49 78, .split 0 2 4 7 50 93, .split 0 2 6 7 83 98, .split 0 2 5 7 68 97,
  .split 0 2 5 6 67 82, .split 0 2 6 7 86 101, .split 0 2 4 7 53 100, .split 0 2 4 6 52 85,
  .split 0 2 5 7 71 104, .split 0 2 4 7 56 103, .split 0 2 4 5 55 70, .split 0 2 5 6 74 89,
  .split 0 2 4 6 59 88, .split 0 2 4 5 58 73, .split 0 3 4 5 45 60, .split 0 3 4 6 46 75,
  .split 0 3 4 7 47 90, .split 0 3 6 7 82 97, .split 0 3 5 7 67 98, .split 0 3 5 6 68 83,
  .split 0 3 6 7 85 100, .split 0 3 4 7 52 101, .split 0 3 4 6 53 86, .split 0 3 5 7 70 103,
  .split 0 3 4 7 55 104, .split 0 3 4 5 56 71, .split 0 3 5 6 73 88, .split 0 3 4 6 58 89,
  .split 0 3 4 5 59 74, .split 1 2 6 7 56 59, .split 1 2 5 7 53 58, .split 1 2 5 6 52 55,
  .split 1 3 6 7 55 58, .split 1 3 5 7 52 59, .split 1 3 5 6 53 56, .split 2 3 6 7 52 53,
  .leaf 0, .leaf 1, .split 2 3 5 7 55 56, .leaf 2,
  .leaf 3, .split 2 3 5 6 58 59, .leaf 4, .leaf 5,
  .split 1 2 6 7 71 74, .split 1 2 4 7 68 73, .split 1 2 4 6 67 70, .split 1 3 6 7 70 73,
  .split 1 3 4 7 67 74, .split 1 3 4 6 68 71, .split 2 3 6 7 67 68, .leaf 6,
  .leaf 7, .split 2 3 4 7 70 71, .leaf 8, .leaf 9,
  .split 2 3 4 6 73 74, .leaf 10, .leaf 11, .split 1 2 5 7 86 89,
  .split 1 2 4 7 83 88, .split 1 2 4 5 82 85, .split 1 3 5 7 85 88, .split 1 3 4 7 82 89,
  .split 1 3 4 5 83 86, .split 2 3 5 7 82 83, .leaf 12, .leaf 13,
  .split 2 3 4 7 85 86, .leaf 14, .leaf 15, .split 2 3 4 5 88 89,
  .leaf 16, .leaf 17, .split 1 2 5 6 101 104, .split 1 2 4 6 98 103,
  .split 1 2 4 5 97 100, .split 1 3 5 6 100 103, .split 1 3 4 6 97 104, .split 1 3 4 5 98 101,
  .split 2 3 5 6 97 98, .leaf 18, .leaf 19, .split 2 3 4 6 100 101,
  .leaf 20, .leaf 21, .split 2 3 4 5 103 104, .leaf 22,
  .leaf 23
]

private def vertex (code i : ℕ) : Fin 8 :=
  ⟨(code >>> (3*i)) % 8, Nat.mod_lt _ (by decide)⟩

def matching (j : Fin 105) : Matching :=
  List.ofFn fun i : Fin 4 => (vertex (matchingCodes j) (2*i.val), vertex (matchingCodes j) (2*i.val+1))

def linear (j : Fin 105) (i : Fin 14) : ℤ :=
  (((linearCodes j >>> (3*i.val)) % 8 : ℕ) : ℤ) - 2

def extend {K : Type*} [CommRing K] (x : Fin 14 → K) (j : Fin 105) : K :=
  ∑ i, (linear j i : K) * x i

def bracketProduct {K : Type*} [CommRing K] (P : Fin 8 → Fin 2 → K) (m : Matching) : K :=
  (m.map fun e => bracket P e.1 e.2).prod

private def left (i : Fin 4) : Fin 8 := Fin.castAdd 4 i

private def right (i : Fin 4) : Fin 8 := Fin.natAdd 4 i

private def bipartite (p : Fin 24) : Matching :=
  List.ofFn fun i : Fin 4 => (left i, right (permutation p i))

private def basisVector {K : Type*} [Zero K] [One K] (i : Fin 14) : Fin 14 → K :=
  fun k => if k = i then 1 else 0

private def observed (p : Fin 24) (i : Fin 14) : ℤ :=
  SpectralCubic.interpolate (basisVector i) p

set_option maxHeartbeats 12000000 in
private def interpolation {K : Type*} [CommRing K] (p : Fin 24) : (Fin 14 → K) →ₗ[K] K where
  toFun x := SpectralCubic.interpolate x p
  map_add' x y := by
    fin_cases p <;>
      simp only [SpectralCubic.interpolate, Matrix.cons_val_zero', Matrix.cons_val_succ',
        Pi.add_apply] <;> ring
  map_smul' a x := by
    fin_cases p <;>
      simp only [SpectralCubic.interpolate, Matrix.cons_val_zero', Matrix.cons_val_succ',
        Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

set_option maxHeartbeats 12000000 in
private theorem interpolate_basisVector {K : Type*} [CommRing K] (p : Fin 24) (i : Fin 14) :
    SpectralCubic.interpolate (basisVector (K := K) i) p = (observed p i : K) := by
  fin_cases p <;> simp [observed, basisVector, SpectralCubic.interpolate, Matrix.cons_val,
    apply_ite (fun z : ℤ => (z : K))]

private theorem interpolate_eq_sum {K : Type*} [CommRing K] (x : Fin 14 → K) (p : Fin 24) :
    SpectralCubic.interpolate x p = ∑ i, (observed p i : K) * x i := by
  have hx : (∑ i, x i • basisVector i) = x := by
    ext k
    simp [basisVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  change interpolation p x = _
  conv_lhs => rw [← hx, map_sum]
  simp only [map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change x i * SpectralCubic.interpolate (basisVector i) p = (observed p i : K) * x i
  rw [interpolate_basisVector, mul_comm]

private def level (j : Fin 105) : ℕ :=
  ((matching j).filter fun e => e.1.val < 4 && e.2.val < 4).length

private def rest (j : Fin 105) (a b c d : Fin 8) : Matching :=
  ((matching j).erase (a,b)).erase (c,d)

private def valid (j : Fin 105) : Prop :=
  match laws j with
  | .leaf p => (matching j).Perm (bipartite p) ∧ ∀ i, linear j i = observed p i
  | .split a b c d plus minus =>
    let tail := rest j a b c d
    (matching j).Perm ((a,b)::(c,d)::tail) ∧
    (matching plus).Perm ((a,c)::(b,d)::tail) ∧
    (matching minus).Perm ((a,d)::(b,c)::tail) ∧
    level plus < level j ∧ level minus < level j ∧
    ∀ i, linear j i = linear plus i - linear minus i

private instance (j : Fin 105) : Decidable (valid j) := by
  unfold valid
  split <;> infer_instance

set_option maxRecDepth 32000 in
set_option maxHeartbeats 200000000 in
private theorem valid_table (j : Fin 105) : valid j := by
  fin_cases j <;> decide +kernel

theorem bracketProduct_perm {K : Type*} [CommRing K] (P : Fin 8 → Fin 2 → K)
    {m n : Matching} (h : m.Perm n) : bracketProduct P m = bracketProduct P n :=
  (h.map fun e : Edge => bracket P e.1 e.2).prod_eq

private theorem bracketProduct_split {K : Type*} [CommRing K] (P : Fin 8 → Fin 2 → K)
    (a b c d : Fin 8) (tail : Matching) :
    bracketProduct P ((a,b)::(c,d)::tail) =
      bracketProduct P ((a,c)::(b,d)::tail) - bracketProduct P ((a,d)::(b,c)::tail) := by
  have h : bracket P a b * bracket P c d =
      bracket P a c * bracket P b d - bracket P a d * bracket P b c := by
    unfold bracket
    ring
  simp only [bracketProduct, List.map_cons, List.prod_cons, ← mul_assoc, h, sub_mul]

private theorem bracketProduct_eq_extend {K : Type*} [CommRing K]
    (P : Fin 8 → Fin 2 → K) (x : Fin 14 → K)
    (hLeaf : ∀ p, bracketProduct P (bipartite p) = SpectralCubic.interpolate x p)
    (j : Fin 105) : bracketProduct P (matching j) = extend x j := by
  suffices aux : ∀ n (r : Fin 105), level r = n → bracketProduct P (matching r) = extend x r from
    aux (level j) j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r hlevel
    have hr := valid_table r
    cases hlaw : laws r with
    | leaf p =>
      rw [valid, hlaw] at hr
      rw [bracketProduct_perm P hr.1, hLeaf, interpolate_eq_sum]
      simp only [extend, hr.2]
    | split a b c d plus minus =>
      rw [valid, hlaw] at hr
      obtain ⟨hm, hp, hn, hplus, hminus, hcoeff⟩ := hr
      rw [bracketProduct_perm P hm, bracketProduct_split, ← bracketProduct_perm P hp,
        ← bracketProduct_perm P hn, ih _ (hlevel ▸ hplus) plus rfl, ih _ (hlevel ▸ hminus) minus rfl]
      simp only [extend, hcoeff, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

private def factorPoints (L : Matrix (Fin 4) (Fin 2) ℂ) (R : Matrix (Fin 2) (Fin 4) ℂ) :
    Fin 8 → Fin 2 → ℂ :=
  Fin.append L (fun j => ![-R 1 j,R 0 j])

private theorem factorPoints_bracket (L : Matrix (Fin 4) (Fin 2) ℂ)
    (R : Matrix (Fin 2) (Fin 4) ℂ) (i j : Fin 4) :
    bracket (factorPoints L R) (left i) (right j) = (L*R) i j := by
  have hleft : factorPoints L R (left i) = L i :=
    Fin.append_left (n := 4) L (fun j => ![-R 1 j,R 0 j]) i
  have hright : factorPoints L R (right j) = ![-R 1 j,R 0 j] :=
    Fin.append_right (m := 4) L (fun j => ![-R 1 j,R 0 j]) j
  rw [bracket, hleft, hright]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem exists_bracket_products_complex (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2) :
    ∃ P : Fin 8 → Fin 2 → ℂ, ∀ j, bracketProduct P (matching j) = extend (SpectralCubic.coordinates A) j := by
  obtain ⟨L,R,rfl⟩ := RankTwoSupport.exists_two_factors A hA
  refine ⟨factorPoints L R, bracketProduct_eq_extend _ _ ?_⟩
  intro p
  rw [SpectralCubic.interpolate_coordinates_of_rank_le_two _ hA]
  simp [bracketProduct, bipartite, factorPoints_bracket, SpectralCubic.products, Fin.prod_univ_four,
    mul_assoc]

theorem extend_re (x : Fin 14 → ℂ) (j : Fin 105) :
    (extend x j).re = extend (fun i => (x i).re) j := by
  simp only [extend, Complex.re_sum, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    zero_mul, sub_zero]

theorem exists_bracket_products (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2) :
    ∃ P : Fin 8 → Fin 2 → ℂ, ∀ j,
      (bracketProduct P (matching j)).re = extend (fun i => (SpectralCubic.coordinates A i).re) j := by
  obtain ⟨P, hP⟩ := exists_bracket_products_complex A hA
  exact ⟨P, fun j => by rw [hP, extend_re]⟩

end OMA.MDO4.GaleMatchingCoordinates

namespace OMA.MDO4.GaleScoreRectangle

open GaleMatchingCoordinates (Edge Matching matching extend bracketProduct bracketProduct_perm)

open PairedMatchingDiscriminant (Four bracket firstPair secondPair rectangle)

private def orient (e : Edge) : Edge := if e.1 ≤ e.2 then e else e.swap

private def edgeSign (e : Edge) : ℤ := if e.1 ≤ e.2 then 1 else -1

private def direction (m : Matching) : ℤ := (m.map edgeSign).prod

private def edgeVertices (e : Edge) : List (Fin 8) := [e.1, e.2]

private def endpoints (m : Matching) : List (Fin 8) := m.flatMap edgeVertices

private theorem orient_order (e : Edge) : (orient e).1 ≤ (orient e).2 := by
  unfold orient
  split
  · assumption
  · exact le_of_lt (lt_of_not_ge ‹_›)

private theorem orient_endpoints (m : Matching) : (endpoints (m.map orient)).Perm (endpoints m) := by
  simp only [endpoints, List.flatMap_map]
  apply List.Perm.flatMap_left
  intro e _
  rcases e with ⟨a,b⟩
  by_cases h : a ≤ b
  · simp [orient, h]
  · simpa [orient, h, edgeVertices] using (List.Perm.swap a b [] : [b,a].Perm [a,b])

private def enumerate : ℕ → List (Fin 8) → List Matching
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, a :: tail =>
    tail.flatMap fun b => (enumerate n (tail.erase b)).map fun m => (a,b) :: m

private theorem exists_enumerated (n : ℕ) (l : List (Fin 8)) (m : Matching)
    (hs : l.Pairwise (· ≤ ·)) (hord : ∀ e ∈ m, e.1 ≤ e.2)
    (hlen : m.length = n) (hm : (endpoints m).Perm l) :
    ∃ k ∈ enumerate n l, m.Perm k := by
  induction n generalizing l m with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hlen
    exact ⟨[], by simp [enumerate], List.Perm.refl _⟩
  | succ n ih =>
    cases l with
    | nil =>
      cases m with
      | nil => simp at hlen
      | cons e ms =>
        have h : e.1 ∈ endpoints (e :: ms) := by simp [endpoints, edgeVertices]
        exact False.elim (by simpa using hm.mem_iff.mp h)
    | cons a tail =>
      obtain ⟨e, he, ha⟩ := List.mem_flatMap.mp (hm.mem_iff.mpr (List.mem_cons_self (a := a)))
      have hfirstMem : e.1 ∈ a :: tail :=
        hm.mem_iff.mp (List.mem_flatMap.mpr ⟨e, he, by simp [edgeVertices]⟩)
      have hle : a ≤ e.1 := by
        rcases List.mem_cons.mp hfirstMem with h | h
        · exact h.ge
        · exact (List.pairwise_cons.mp hs).1 _ h
      have hfirst : e.1 = a := by
        have ha' : a = e.1 ∨ a = e.2 := by simpa [edgeVertices] using ha
        rcases ha' with h | h
        · exact h.symm
        · exact le_antisymm (by rw [h]; exact hord e he) hle
      let ms := m.erase e
      have hremove : m.Perm (e :: ms) := List.perm_cons_erase he
      have htail : (e.2 :: endpoints ms).Perm tail := by
        apply List.Perm.cons_inv (a := a)
        simpa [endpoints, edgeVertices, hfirst] using (hremove.flatMap_right edgeVertices).symm.trans hm
      have hb : e.2 ∈ tail := htail.mem_iff.mp List.mem_cons_self
      have hremainder : (endpoints ms).Perm (tail.erase e.2) :=
        List.Perm.cons_inv (htail.trans (List.perm_cons_erase hb))
      have hlen' : ms.length = n := by
        have heq := hremove.length_eq
        simp only [List.length_cons, hlen] at heq
        omega
      have hord' : ∀ f ∈ ms, f.1 ≤ f.2 := fun f hf => hord f (List.erase_sublist.subset hf)
      obtain ⟨k,hk,hperm⟩ := ih _ ms
        ((List.pairwise_cons.mp hs).2.sublist List.erase_sublist) hord' hlen' hremainder
      refine ⟨(a,e.2) :: k, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨e.2, hb, List.mem_map.mpr ⟨k, hk, rfl⟩⟩
      · rw [← (show e = (a,e.2) from Prod.ext hfirst rfl)]
        exact hremove.trans (hperm.cons _)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 40000000 in
private theorem enumerate_matchings : enumerate 4 (List.finRange 8) = List.ofFn matching := by
  decide +kernel

private theorem matching_of_cover (m : Matching) (hlen : m.length = 4)
    (hm : (endpoints m).Perm (List.finRange 8)) :
    ∃ j, (m.map orient).Perm (matching j) := by
  have hord : ∀ e ∈ m.map orient, e.1 ≤ e.2 := by
    intro e he
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp he
    exact orient_order f
  have hs : (List.finRange 8).Pairwise (· ≤ ·) := by decide +kernel
  obtain ⟨k,hk,hperm⟩ := exists_enumerated 4 _ _ hs hord (by simp [hlen]) ((orient_endpoints m).trans hm)
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (enumerate_matchings ▸ hk)
  exact ⟨j,hperm⟩

private def matchingIndex (m : Matching) : Option (Fin 105) :=
  (List.finRange 105).find? fun j => (m.map orient).isPerm (matching j)

def scoreProduct {K : Type*} [CommRing K] (x : Fin 14 → K) (m : Matching) : K :=
  (direction m : K) * ((matchingIndex m).map (extend x)).getD 0

private theorem bracket_orient {K : Type*} [CommRing K] (P : Fin 8 → Fin 2 → K) (e : Edge) :
    bracket P e.1 e.2 = (edgeSign e : K) * bracket P (orient e).1 (orient e).2 := by
  rcases e with ⟨a,b⟩
  by_cases h : a ≤ b
  · simp [edgeSign, orient, h]
  · simp [edgeSign, orient, h, bracket]
    ring

private theorem bracketProduct_orient {K : Type*} [CommRing K] (P : Fin 8 → Fin 2 → K) (m : Matching) :
    bracketProduct P m = (direction m : K) * bracketProduct P (m.map orient) := by
  induction m with
  | nil => simp [direction, bracketProduct]
  | cons e m ih =>
    change bracket P e.1 e.2 * bracketProduct P m =
      ((edgeSign e * direction m : ℤ) : K) *
        (bracket P (orient e).1 (orient e).2 * bracketProduct P (m.map orient))
    rw [bracket_orient P e, ih, Int.cast_mul]
    ring

private theorem scoreProduct_eq (x : Fin 14 → ℝ) (P : Fin 8 → Fin 2 → ℂ)
    (hP : ∀ j, (bracketProduct P (matching j)).re = extend x j)
    (m : Matching) (hlen : m.length = 4) (hm : (endpoints m).Perm (List.finRange 8)) :
    scoreProduct x m = (bracketProduct P m).re := by
  obtain ⟨j0, hj0⟩ := matching_of_cover m hlen hm
  have hsome : (matchingIndex m).isSome :=
    List.find?_isSome.mpr ⟨j0, List.mem_finRange _, List.isPerm_iff.mpr hj0⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
  have htest := List.find?_some (p := fun k : Fin 105 => (m.map orient).isPerm (matching k)) hj
  have hperm : (m.map orient).Perm (matching j) := List.isPerm_iff.mp htest
  rw [scoreProduct, hj, bracketProduct_orient, bracketProduct_perm P hperm]
  simp only [Option.map_some, Option.getD_some, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, hP j]

private def pairs (I : Four (Fin 8)) (second : Bool) : Matching :=
  if second then [(I 0,I 2),(I 1,I 3)] else [(I 0,I 1),(I 2,I 3)]

private def edges (I J : Four (Fin 8)) (s t : Bool) : Matching := pairs I s ++ pairs J t

private theorem pairs_permutation (I : Four (Fin 8)) (s : Bool) :
    (endpoints (pairs I s)).Perm (List.ofFn I) := by
  cases s
  · simp [endpoints, edgeVertices, pairs, List.ofFn_succ]
  · simpa [endpoints, edgeVertices, pairs, List.ofFn_succ] using
      (List.Perm.swap (I 1) (I 2) [I 3]).cons (I 0)

private theorem edges_cover (I J : Four (Fin 8)) (h : Function.Surjective (Fin.append I J))
    (s t : Bool) : (endpoints (edges I J s t)).Perm (List.finRange 8) := by
  have h0 : (List.ofFn (Fin.append I J)).Perm (List.finRange 8) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr
      (Finite.injective_iff_surjective.mpr h)) (List.nodup_finRange _)).mpr ?_
    intro i
    simpa only [List.mem_ofFn, List.mem_finRange, iff_true] using h i
  have happ : List.ofFn (Fin.append I J) = List.ofFn I ++ List.ofFn J := by
    simp only [List.ofFn_add, Fin.append_left', Fin.append_right]
  rw [happ] at h0
  simpa only [endpoints, edges, List.flatMap_append] using
    ((pairs_permutation I s).append (pairs_permutation J t)).trans h0

private theorem bracketProduct_edges (P : Fin 8 → Fin 2 → ℂ) (I J : Four (Fin 8)) (s t : Bool) :
    bracketProduct P (edges I J s t) =
      (if s then secondPair P I else firstPair P I) *
        (if t then secondPair P J else firstPair P J) := by
  cases s <;> cases t <;> simp [bracketProduct, edges, pairs, firstPair, secondPair, mul_assoc]

def scoreRectangle {K : Type*} [CommRing K] (x : Fin 14 → K) (I J : Four (Fin 8)) : K :=
  scoreProduct x (edges I J false true) * scoreProduct x (edges I J true false) -
    scoreProduct x (edges I J false false) * scoreProduct x (edges I J true true)

theorem exists_score_rectangles (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2)
    {x : Fin 14 → ℝ} (hx : (fun i => (SpectralCubic.coordinates A i).re) = x) :
    ∃ P : Fin 8 → Fin 2 → ℂ, ∀ I J : Four (Fin 8), Function.Surjective (Fin.append I J) →
      scoreRectangle x I J = rectangle P I J := by
  obtain ⟨P, hP⟩ := GaleMatchingCoordinates.exists_bracket_products A hA
  rw [hx] at hP
  refine ⟨P, fun I J h => ?_⟩
  have hs (s t : Bool) : scoreProduct x (edges I J s t) =
      ((if s then secondPair P I else firstPair P I) *
        (if t then secondPair P J else firstPair P J)).re := by
    rw [scoreProduct_eq x P hP _ (by cases s <;> cases t <;> rfl) (edges_cover I J h s t),
      bracketProduct_edges]
  simp [scoreRectangle, rectangle, hs]

end OMA.MDO4.GaleScoreRectangle

namespace OMA.MDO4.GaleVolumeQuartic

open scoped BigOperators Matrix

section Algebra

variable {R : Type*} [CommRing R]

private def bit (b : Bool) : R := if b then 1 else 0

private def diff (f : Bool → R) : R := f false - f true

def alternate (f : Bool → Bool → Bool → Bool → R) : R :=
  diff fun a => diff fun b => diff fun c => diff fun d => f a b c d

private theorem alternate_add (f g : Bool → Bool → Bool → Bool → R) :
    alternate (fun a b c d => f a b c d + g a b c d) =
      alternate f + alternate g := by
  simp only [alternate, diff]
  ring

private def affine (v : Fin 5 → R) (a b c d : Bool) : R :=
  v 0 + bit a * v 1 + bit b * v 2 + bit c * v 3 + bit d * v 4

private theorem alternating_square (v : Fin 5 → R) (ac ad bc bd : R) :
    alternate (fun a b c d =>
      (affine v a b c d + bit a * bit c * ac + bit a * bit d * ad +
        bit b * bit c * bc + bit b * bit d * bd)^2) = 2 * (ac*bd + ad*bc) := by
  simp [alternate, diff, affine, bit]
  ring

private theorem alternate_middle (f : Bool → Bool → Bool → Bool → R) :
    alternate (fun a b c d => f a c b d) = alternate f := by
  simp only [alternate, diff]
  ring

private theorem alternate_last (f : Bool → Bool → Bool → Bool → R) :
    alternate (fun a b c d => f a d b c) = alternate f := by
  simp only [alternate, diff]
  ring

private theorem alternating_three_squares (u v w : Fin 5 → R) (ab ac ad bc bd cd : R) :
    alternate (fun a b c d =>
      (affine u a b c d + bit a * bit c * ac - bit a * bit d * ad -
        bit b * bit c * bc + bit b * bit d * bd)^2 +
      (affine v a c b d + bit a * bit b * ab - bit a * bit d * ad +
        bit c * bit b * bc + bit c * bit d * cd)^2 +
      (affine w a d b c + bit a * bit b * ab - bit a * bit c * ac +
        bit d * bit b * bd - bit d * bit c * cd)^2) = 0 := by
  let F (a b c d : Bool) :=
    (affine u a b c d + bit a * bit c * ac - bit a * bit d * ad -
      bit b * bit c * bc + bit b * bit d * bd)^2
  let G (a b c d : Bool) :=
    (affine v a b c d + bit a * bit c * ab - bit a * bit d * ad +
      bit b * bit c * bc + bit b * bit d * cd)^2
  let H (a b c d : Bool) :=
    (affine w a b c d + bit a * bit c * ab - bit a * bit d * ac +
      bit b * bit c * bd - bit b * bit d * cd)^2
  have hu : alternate F = 2 * (ac*bd + (-ad)*(-bc)) := by
    simpa only [F, mul_neg, ← sub_eq_add_neg] using alternating_square u ac (-ad) (-bc) bd
  have hv : alternate G = 2 * (ab*cd + (-ad)*bc) := by
    simpa only [G, mul_neg, ← sub_eq_add_neg] using alternating_square v ab (-ad) bc cd
  have hw : alternate H = 2 * (ab*(-cd) + (-ac)*bd) := by
    simpa only [H, mul_neg, ← sub_eq_add_neg] using alternating_square w ab (-ac) bd (-cd)
  change alternate (fun a b c d => F a b c d + G a c b d + H a d b c) = 0
  rw [alternate_add, alternate_add, alternate_middle G, alternate_last H, hu, hv, hw]
  ring

abbrev Slot := Fin 4 × Bool

abbrev PairForm (R : Type*) := Slot → Slot → Slot → Slot → R

private theorem expand_first (W : PairForm R)
    (hadd : ∀ a b c d e, [a,b,c,d,e].Nodup → W a b d e + W b c d e = W a c d e)
    (i j : Fin 4) (k l : Slot) (hij : i ≠ j) (hkl : k ≠ l)
    (hki : k.1 ≠ i) (hkj : k.1 ≠ j) (hli : l.1 ≠ i) (hlj : l.1 ≠ j)
    (a b : Bool) :
    W (i,a) (j,b) k l =
      W (i,false) (j,false) k l +
        bit a * W (i,true) (i,false) k l - bit b * W (j,true) (j,false) k l := by
  have h₁ := hadd (i,true) (i,false) (j,b) k l (by
    rcases k with ⟨k,k'⟩
    rcases l with ⟨l,l'⟩
    change k ≠ i at hki
    change k ≠ j at hkj
    change l ≠ i at hli
    change l ≠ j at hlj
    simp [hij,hkl,hki.symm,hkj.symm,hli.symm,hlj.symm])
  have h₂ := hadd (i,false) (j,true) (j,false) k l (by
    rcases k with ⟨k,k'⟩
    rcases l with ⟨l,l'⟩
    change k ≠ i at hki
    change k ≠ j at hkj
    change l ≠ i at hli
    change l ≠ j at hlj
    simp [hij,hkl,hki.symm,hkj.symm,hli.symm,hlj.symm])
  cases a <;> cases b <;> simp [bit] at h₁ h₂ ⊢
  · linear_combination h₂
  · linear_combination -h₁
  · linear_combination h₂ - h₁

private theorem expand_second (W : PairForm R)
    (hadd : ∀ a b c d e, [a,b,c,d,e].Nodup → W a b d e + W b c d e = W a c d e)
    (hswap : ∀ a b c d, W c d a b = -W a b c d)
    (i j : Fin 4) (k l : Slot) (hij : i ≠ j) (hkl : k ≠ l)
    (hki : k.1 ≠ i) (hkj : k.1 ≠ j) (hli : l.1 ≠ i) (hlj : l.1 ≠ j)
    (a b : Bool) :
    W k l (i,a) (j,b) =
      W k l (i,false) (j,false) +
        bit a * W k l (i,true) (i,false) - bit b * W k l (j,true) (j,false) := by
  rw [hswap (i,a) (j,b), expand_first W hadd i j k l hij hkl hki hkj hli hlj,
    hswap (i,false) (j,false), hswap (i,true) (i,false), hswap (j,true) (j,false)]
  ring

private def affinePart (W : PairForm R) (i j k l : Fin 4) : Fin 5 → R :=
  ![W (i,false) (j,false) (k,false) (l,false),
    W (i,true) (i,false) (k,false) (l,false),
    -W (j,true) (j,false) (k,false) (l,false),
    W (i,false) (j,false) (k,true) (k,false),
    -W (i,false) (j,false) (l,true) (l,false)]

private def secondDifference (W : PairForm R) (i j : Fin 4) : R :=
  W (i,true) (i,false) (j,true) (j,false)

private theorem expand_four (W : PairForm R)
    (hadd : ∀ a b c d e, [a,b,c,d,e].Nodup → W a b d e + W b c d e = W a c d e)
    (hswap : ∀ a b c d, W c d a b = -W a b c d)
    (i j k l : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
      (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (a b c d : Bool) :
    W (i,a) (j,b) (k,c) (l,d) =
      affine (affinePart W i j k l) a b c d +
        bit a * bit c * secondDifference W i k - bit a * bit d * secondDifference W i l -
        bit b * bit c * secondDifference W j k + bit b * bit d * secondDifference W j l := by
  have hxy : (i,false) ≠ (j,false) := fun h => hij (congrArg Prod.fst h)
  have hkld : (k,c) ≠ (l,d) := fun h => hkl (congrArg Prod.fst h)
  have he₀ := expand_second W hadd hswap k l (i,false) (j,false)
    hkl hxy hik hil hjk hjl c d
  have he₁ := expand_second W hadd hswap k l (i,true) (i,false)
    hkl (by simp) hik hil hik hil c d
  have he₂ := expand_second W hadd hswap k l (j,true) (j,false)
    hkl (by simp) hjk hjl hjk hjl c d
  rw [expand_first W hadd i j (k,c) (l,d) hij hkld hik.symm hjk.symm hil.symm hjl.symm,
    he₀, he₁, he₂]
  simp only [affine, affinePart, secondDifference, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons]
  ring

set_option maxHeartbeats 1500000 in
theorem alternate_pairForm (W : PairForm R)
    (hadd : ∀ a b c d e, [a,b,c,d,e].Nodup → W a b d e + W b c d e = W a c d e)
    (hswap : ∀ a b c d, W c d a b = -W a b c d) :
    alternate (fun a b c d =>
      W (0,a) (1,b) (2,c) (3,d)^2 + W (0,a) (2,c) (1,b) (3,d)^2 +
        W (0,a) (3,d) (1,b) (2,c)^2) = 0 := by
  simp_rw [expand_four W hadd hswap 0 1 2 3 (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide),
    expand_four W hadd hswap 0 2 1 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
    expand_four W hadd hswap 0 3 1 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
  have hs (i j : Fin 4) : secondDifference W i j = -secondDifference W j i :=
    hswap (j,true) (j,false) (i,true) (i,false)
  simp only [hs 2 1, hs 3 1, hs 3 2, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  exact alternating_three_squares _ _ _ _ _ _ _ _ _

def matching : Slot → Fin 8 := fun i =>
  ![![0,1],![2,3],![4,7],![5,6]] i.1 (if i.2 then 1 else 0)

open PairedMatchingDiscriminant (Four pairedDiscriminant)

def quartic (t : Four (Fin 8) → Four (Fin 8) → ℝ) : ℝ :=
  alternate fun a b c d =>
    let i := matching (0,a)
    let j := matching (1,b)
    let k := matching (2,c)
    let l := matching (3,d)
    let e := matching (0,!a)
    let f := matching (1,!b)
    let g := matching (2,!c)
    let h := matching (3,!d)
    pairedDiscriminant t i j k l e f g h + pairedDiscriminant t i k j l e f g h +
      pairedDiscriminant t i l j k e f g h

end Algebra

section Volume

variable {R ι : Type*} [CommRing R]

private def wedge2 (v w : Fin 4 → R) (i j : Fin 4) : R := v i * w j - v j * w i

def volume (P : ι → Fin 4 → R) (a b c d : ι) : R :=
  wedge2 (P a) (P b) 0 1 * wedge2 (P c) (P d) 2 3 -
  wedge2 (P a) (P b) 0 2 * wedge2 (P c) (P d) 1 3 +
  wedge2 (P a) (P b) 0 3 * wedge2 (P c) (P d) 1 2 +
  wedge2 (P a) (P b) 1 2 * wedge2 (P c) (P d) 0 3 -
  wedge2 (P a) (P b) 1 3 * wedge2 (P c) (P d) 0 2 +
  wedge2 (P a) (P b) 2 3 * wedge2 (P c) (P d) 0 1

theorem volume_swap_first (P : ι → Fin 4 → R) (a b c d : ι) :
    volume P b a c d = -volume P a b c d := by
  simp only [volume, wedge2]
  ring

theorem volume_swap_middle (P : ι → Fin 4 → R) (a b c d : ι) :
    volume P a c b d = -volume P a b c d := by
  simp only [volume, wedge2]
  ring

theorem volume_swap_last (P : ι → Fin 4 → R) (a b c d : ι) :
    volume P a b d c = -volume P a b c d := by
  simp only [volume, wedge2]
  ring

set_option maxHeartbeats 30000000 in
theorem volume_plucker (P : ι → Fin 4 → R) (i j a b c d : ι) :
    volume P i j a b * volume P i j c d - volume P i j a c * volume P i j b d +
      volume P i j a d * volume P i j b c = 0 := by
  simp only [volume, wedge2]
  ring

set_option maxHeartbeats 40000000 in
theorem volume_cyclic (P : ι → Fin 4 → R) (i j k l m a c : ι) :
    volume P k l a c * volume P i j m a + volume P l m a c * volume P i j k a +
      volume P m k a c * volume P i j l a =
        volume P k l m a * volume P i j a c := by
  simp only [volume, wedge2]
  ring

private theorem volume_rotate (P : ι → Fin 4 → R) (k l m a : ι) :
    volume P l m k a = volume P k l m a := by
  rw [volume_swap_middle P l k m a, volume_swap_first P k l m a, neg_neg]

private def raw (P : ι → Fin 4 → R) (i j k l : ι) (v : Fin 4 → ι) : R :=
  volume P i j (v 0) (v 1) * volume P i j (v 2) (v 3) *
    volume P k l (v 0) (v 2) * volume P k l (v 1) (v 3) -
  volume P i j (v 0) (v 2) * volume P i j (v 1) (v 3) *
    volume P k l (v 0) (v 1) * volume P k l (v 2) (v 3)

private theorem raw_first (P : ι → Fin 4 → R) (i j k l : ι) (v : Fin 4 → ι) :
    raw P j i k l v = raw P i j k l v := by
  unfold raw
  simp only [volume_swap_first P i j, neg_mul_neg]

private theorem raw_exchange (P : ι → Fin 4 → R) (i j k l : ι) (v : Fin 4 → ι) :
    raw P k l i j v = -raw P i j k l v := by
  unfold raw
  ring

private theorem raw_tail01 (P : ι → Fin 4 → R) (i j k l : ι) (v : Fin 4 → ι) :
    raw P i j k l (![v 1,v 0,v 2,v 3]) = -raw P i j k l v := by
  simp only [raw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    volume_swap_last P _ _ (v 0) (v 1)]
  linear_combination
    -(volume P i j (v 0) (v 1) * volume P i j (v 2) (v 3)) *
      volume_plucker P k l (v 0) (v 1) (v 2) (v 3) +
    (volume P k l (v 0) (v 1) * volume P k l (v 2) (v 3)) *
      volume_plucker P i j (v 0) (v 1) (v 2) (v 3)

private theorem raw_tail12 (P : ι → Fin 4 → R) (i j k l : ι) (v : Fin 4 → ι) :
    raw P i j k l (![v 0,v 2,v 1,v 3]) = -raw P i j k l v := by
  simp only [raw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem raw_tail23 (P : ι → Fin 4 → R) (i j k l : ι) (v : Fin 4 → ι) :
    raw P i j k l (![v 0,v 1,v 3,v 2]) = -raw P i j k l v := by
  simp only [raw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    volume_swap_last P _ _ (v 2) (v 3)]
  linear_combination
    -(volume P i j (v 0) (v 1) * volume P i j (v 2) (v 3)) *
      volume_plucker P k l (v 0) (v 1) (v 2) (v 3) +
    (volume P k l (v 0) (v 1) * volume P k l (v 2) (v 3)) *
      volume_plucker P i j (v 0) (v 1) (v 2) (v 3)

private theorem raw_cycle (P : ι → Fin 4 → R) (i j k l m a b c : ι) :
    raw P i j k l ![m,a,b,c] + raw P i j l m ![k,a,b,c] +
      raw P i j m k ![l,a,b,c] = 0 := by
  simp only [raw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    volume_rotate P k l m, volume_rotate P l m k]
  linear_combination
    (volume P i j b c * volume P k l m b) * volume_cyclic P i j k l m a c -
    (volume P i j a c * volume P k l m a) * volume_cyclic P i j k l m b c

end Volume

section Orientation

open Equiv

private abbrev Sign {n : ℕ} (σ : Perm (Fin n)) : ℝ :=
  ((Equiv.Perm.sign σ : ℤ) : ℝ)

private theorem sign_mul {n : ℕ} (σ τ : Perm (Fin n)) :
    Sign (σ * τ) = Sign σ * Sign τ := by
  simp [Sign, Equiv.Perm.sign_mul]

private theorem sign_one {n : ℕ} : Sign (1 : Perm (Fin n)) = 1 := by
  simp [Sign]

private theorem sign_swap {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    Sign (swap a b) = -1 := by
  norm_num [Sign, Equiv.Perm.sign_swap h]

private theorem sign_sq {n : ℕ} (σ : Perm (Fin n)) : (Sign σ)^2 = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> norm_num [Sign,h]

private theorem raw_tail (P : Fin 8 → Fin 4 → ℝ) (i j k l : Fin 8)
    (π : Perm (Fin 4)) (v : Fin 4 → Fin 8) :
    raw P i j k l (v ∘ π) = Sign π * raw P i j k l v := by
  revert v
  have hp : π ∈ Submonoid.closure (Set.range fun t : Fin 3 => swap t.castSucc t.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hp using Submonoid.closure_induction with
  | mem t ht =>
    obtain ⟨s,rfl⟩ := ht
    have hs : s.castSucc ≠ s.succ := by
      intro he
      have he' := congrArg Fin.val he
      simp at he'
    intro v
    rw [sign_swap s.castSucc s.succ hs, neg_one_mul]
    fin_cases s
    · have he : v ∘ swap (0 : Fin 4) 1 = ![v 1,v 0,v 2,v 3] := by
        funext t
        fin_cases t <;> rfl
      change raw P i j k l (v ∘ swap (0 : Fin 4) 1) = _
      rw [he]
      exact raw_tail01 P i j k l v
    · have he : v ∘ swap (1 : Fin 4) 2 = ![v 0,v 2,v 1,v 3] := by
        funext t
        fin_cases t <;> rfl
      change raw P i j k l (v ∘ swap (1 : Fin 4) 2) = _
      rw [he]
      exact raw_tail12 P i j k l v
    · have he : v ∘ swap (2 : Fin 4) 3 = ![v 0,v 1,v 3,v 2] := by
        funext t
        fin_cases t <;> rfl
      change raw P i j k l (v ∘ swap (2 : Fin 4) 3) = _
      rw [he]
      exact raw_tail23 P i j k l v
  | one => intro v; rw [sign_one, one_mul]; rfl
  | mul x y hx hy hx' hy' =>
    intro v
    change raw P i j k l ((v ∘ x) ∘ y) = _
    rw [hy', hx', sign_mul]
    ring

private abbrev split8 : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv

private def tailPerm (π : Perm (Fin 4)) : Perm (Fin 8) :=
  split8.permCongr (Equiv.sumCongr (Equiv.refl (Fin 4)) π)

private theorem tail_left (π : Perm (Fin 4)) (i : Fin 4) :
    tailPerm π (Fin.castAdd 4 i) = Fin.castAdd 4 i := by
  change split8 (Sum.map id π (split8.symm (split8 (Sum.inl i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem tail_right (π : Perm (Fin 4)) (i : Fin 4) :
    tailPerm π (Fin.natAdd 4 i) = Fin.natAdd 4 (π i) := by
  change split8 (Sum.map id π (split8.symm (split8 (Sum.inr i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem sign_tail (π : Perm (Fin 4)) : Sign (tailPerm π) = Sign π := by
  simp [Sign, tailPerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private theorem tail_exists (σ : Perm (Fin 8))
    (h : ∀ i : Fin 4, σ (Fin.castAdd 4 i) = Fin.castAdd 4 i) :
    ∃ π : Perm (Fin 4), σ = tailPerm π := by
  let s := split8.symm.permCongr σ
  have hleft (i : Fin 4) : s (Sum.inl i) = Sum.inl i := by
    change split8.symm (σ (Fin.castAdd 4 i)) = _
    rw [h]
    exact finSumFinEquiv_symm_apply_castAdd i
  have hright (i : Fin 4) : ∃ j : Fin 4, s (Sum.inr i) = Sum.inr j := by
    cases hh : s (Sum.inr i) with
    | inl j =>
      have he := s.injective (hh.trans (hleft j).symm)
      cases he
    | inr j => exact ⟨j,rfl⟩
  let p : Fin 4 → Fin 4 := fun i => (hright i).choose
  have hp (i : Fin 4) : s (Sum.inr i) = Sum.inr (p i) := (hright i).choose_spec
  have hi : Function.Injective p := by
    intro i j he
    exact Sum.inr.inj (s.injective ((hp i).trans ((congrArg Sum.inr he).trans (hp j).symm)))
  let π := Equiv.ofBijective p ⟨hi,Finite.surjective_of_injective hi⟩
  refine ⟨π,?_⟩
  apply Equiv.ext
  intro i
  obtain ⟨i,rfl⟩ := split8.surjective i
  cases i with
  | inl i =>
    change σ (Fin.castAdd 4 i) = tailPerm π (Fin.castAdd 4 i)
    rw [tail_left]
    exact h i
  | inr i =>
    have he := congrArg split8 (hp i)
    change split8 (split8.symm (σ (Fin.natAdd 4 i))) = Fin.natAdd 4 (p i) at he
    rw [Equiv.apply_symm_apply] at he
    change σ (Fin.natAdd 4 i) = tailPerm π (Fin.natAdd 4 i)
    rw [tail_right]
    exact he

private def oriented (P : Fin 8 → Fin 4 → ℝ) (σ : Perm (Fin 8)) : ℝ :=
  Sign σ * raw P (σ 0) (σ 1) (σ 2) (σ 3) (σ ∘ Fin.natAdd 4)

private theorem oriented_tail (P : Fin 8 → Fin 4 → ℝ) (σ : Perm (Fin 8)) (π : Perm (Fin 4)) :
    oriented P (σ * tailPerm π) = oriented P σ := by
  have h (i : Fin 4) : (σ * tailPerm π) (Fin.castAdd 4 i) = σ (Fin.castAdd 4 i) := by
    simp [Equiv.Perm.mul_apply,tail_left]
  have h₀ : (σ * tailPerm π) 0 = σ 0 := h 0
  have h₁ : (σ * tailPerm π) 1 = σ 1 := h 1
  have h₂ : (σ * tailPerm π) 2 = σ 2 := h 2
  have h₃ : (σ * tailPerm π) 3 = σ 3 := h 3
  have ht : (σ * tailPerm π) ∘ Fin.natAdd 4 = (σ ∘ Fin.natAdd 4) ∘ π := by
    funext i
    change σ (tailPerm π (Fin.natAdd 4 i)) = σ (Fin.natAdd 4 (π i))
    rw [tail_right]
  rw [oriented, h₀, h₁, h₂, h₃, ht, raw_tail, sign_mul, sign_tail]
  unfold oriented
  linear_combination Sign σ * raw P (σ 0) (σ 1) (σ 2) (σ 3) (σ ∘ Fin.natAdd 4) * sign_sq π

private theorem oriented_agree (P : Fin 8 → Fin 4 → ℝ) (σ τ : Perm (Fin 8))
    (h₀ : σ 0 = τ 0) (h₁ : σ 1 = τ 1) (h₂ : σ 2 = τ 2) (h₃ : σ 3 = τ 3) :
    oriented P σ = oriented P τ := by
  have he (i : Fin 4) : (σ⁻¹ * τ) (Fin.castAdd 4 i) = Fin.castAdd 4 i := by
    have hh (j : Fin 8) (h : σ j = τ j) : (σ⁻¹ * τ) j = j := by
      rw [Equiv.Perm.mul_apply, ← h]
      exact σ.symm_apply_apply _
    fin_cases i
    · exact hh 0 h₀
    · exact hh 1 h₁
    · exact hh 2 h₂
    · exact hh 3 h₃
  obtain ⟨π,hπ⟩ := tail_exists (σ⁻¹ * τ) he
  have hc : σ * tailPerm π = τ := by rw [← hπ, mul_inv_cancel_left]
  rw [← hc, oriented_tail]

private def Extends (σ : Perm (Fin 8)) (i j k l : Fin 8) : Prop :=
  σ 0 = i ∧ σ 1 = j ∧ σ 2 = k ∧ σ 3 = l

private noncomputable def pairVolume (P : Fin 8 → Fin 4 → ℝ) (i j k l : Fin 8) : ℝ :=
  open Classical in
  if h : ∃ σ, Extends σ i j k l then oriented P h.choose else 0

private theorem pairVolume_eval (P : Fin 8 → Fin 4 → ℝ) (σ : Perm (Fin 8)) :
    pairVolume P (σ 0) (σ 1) (σ 2) (σ 3) = oriented P σ := by
  classical
  have h : ∃ τ, Extends τ (σ 0) (σ 1) (σ 2) (σ 3) := ⟨σ,rfl,rfl,rfl,rfl⟩
  rw [pairVolume,dif_pos h]
  exact oriented_agree P _ σ h.choose_spec.1 h.choose_spec.2.1
    h.choose_spec.2.2.1 h.choose_spec.2.2.2

private def exchange : Perm (Fin 8) := swap 0 2 * swap 1 3

private theorem oriented_first (P : Fin 8 → Fin 4 → ℝ) (σ : Perm (Fin 8)) :
    oriented P (σ * swap 0 1) = -oriented P σ := by
  have ht : (σ * swap (0 : Fin 8) 1).toFun ∘ (Fin.natAdd 4 : Fin 4 → Fin 8) =
      σ.toFun ∘ Fin.natAdd 4 := by
    funext i
    fin_cases i <;> rfl
  change Sign (σ * swap 0 1) * raw P (σ 1) (σ 0) (σ 2) (σ 3)
    ((σ * swap (0 : Fin 8) 1).toFun ∘ Fin.natAdd 4) = _
  rw [ht, raw_first, sign_mul, sign_swap _ _ (by decide : (0 : Fin 8) ≠ 1),
    mul_neg, mul_one, neg_mul, oriented]
  rfl

private theorem oriented_exchange (P : Fin 8 → Fin 4 → ℝ) (σ : Perm (Fin 8)) :
    oriented P (σ * exchange) = -oriented P σ := by
  have ht : (σ * exchange).toFun ∘ (Fin.natAdd 4 : Fin 4 → Fin 8) =
      σ.toFun ∘ Fin.natAdd 4 := by
    funext i
    fin_cases i <;> rfl
  have hs : Sign exchange = 1 := by
    unfold exchange
    rw [sign_mul]
    rw [sign_swap _ _ (by decide : (0 : Fin 8) ≠ 2), sign_swap _ _ (by decide : (1 : Fin 8) ≠ 3)]
    norm_num
  change Sign (σ * exchange) * raw P (σ 2) (σ 3) (σ 0) (σ 1)
    ((σ * exchange).toFun ∘ Fin.natAdd 4) = _
  rw [ht, raw_exchange, sign_mul, hs, mul_one, mul_neg, oriented]
  rfl

private theorem pairVolume_first (P : Fin 8 → Fin 4 → ℝ) (i j k l : Fin 8) :
    pairVolume P j i k l = -pairVolume P i j k l := by
  classical
  by_cases h : ∃ σ, Extends σ i j k l
  · obtain ⟨σ,rfl,rfl,rfl,rfl⟩ := h
    rw [pairVolume_eval P σ, show pairVolume P (σ 1) (σ 0) (σ 2) (σ 3) =
      oriented P (σ * swap 0 1) from pairVolume_eval P (σ * swap 0 1), oriented_first]
  · have h' : ¬∃ σ, Extends σ j i k l := by
      rintro ⟨σ,h0,h1,h2,h3⟩
      exact h ⟨σ * swap 0 1,h1,h0,h2,h3⟩
    simp [pairVolume,h,h']

private theorem pairVolume_exchange (P : Fin 8 → Fin 4 → ℝ) (i j k l : Fin 8) :
    pairVolume P k l i j = -pairVolume P i j k l := by
  classical
  by_cases h : ∃ σ, Extends σ i j k l
  · obtain ⟨σ,rfl,rfl,rfl,rfl⟩ := h
    rw [pairVolume_eval P σ, show pairVolume P (σ 2) (σ 3) (σ 0) (σ 1) =
      oriented P (σ * exchange) from pairVolume_eval P (σ * exchange), oriented_exchange]
  · have h' : ¬∃ σ, Extends σ k l i j := by
      rintro ⟨σ,h0,h1,h2,h3⟩
      exact h ⟨σ * exchange,h2,h3,h0,h1⟩
    simp [pairVolume,h,h']

private theorem extend_five (i j k l m : Fin 8) (h : [i,j,k,l,m].Nodup) :
    ∃ σ : Perm (Fin 8), σ 0 = i ∧ σ 1 = j ∧ σ 2 = k ∧ σ 3 = l ∧ σ 4 = m := by
  let first := [i,j,k,l,m]
  let tail := (List.finRange 8).filter fun x => decide (x ∉ first)
  let whole := first ++ tail
  have htail : tail.Nodup := (List.nodup_finRange 8).filter _
  have hd : whole.Nodup := h.append htail (by
    intro x hx ht
    exact (of_decide_eq_true (List.mem_filter.mp ht).2) hx)
  have hm (x : Fin 8) : x ∈ whole := by
    by_cases hs : x ∈ first <;> simp [whole,tail,hs]
  have hp : whole.Perm (List.finRange 8) := by
    apply (List.perm_ext_iff_of_nodup hd (List.nodup_finRange 8)).mpr
    intro x
    simp [hm]
  have hn : whole.length = 8 := by simpa using hp.length_eq
  let f : Fin 8 → Fin 8 := fun x => whole.get (Fin.cast hn.symm x)
  have hi : Function.Injective f := (List.nodup_iff_injective_get.mp hd).comp (Fin.cast_injective _)
  let σ := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
  exact ⟨σ,rfl,rfl,rfl,rfl,rfl⟩

private def cycle : Perm (Fin 8) := swap 2 3 * swap 3 4

private theorem sign_cycle : Sign cycle = 1 := by
  unfold cycle
  rw [sign_mul, sign_swap _ _ (by decide : (2 : Fin 8) ≠ 3),
    sign_swap _ _ (by decide : (3 : Fin 8) ≠ 4)]
  norm_num

private theorem pairVolume_cycle (P : Fin 8 → Fin 4 → ℝ) (i j k l m : Fin 8)
    (h : [i,j,k,l,m].Nodup) :
    pairVolume P i j k l + pairVolume P i j l m + pairVolume P i j m k = 0 := by
  obtain ⟨σ,rfl,rfl,rfl,rfl,rfl⟩ := extend_five i j k l m h
  have h₁ : pairVolume P (σ 0) (σ 1) (σ 3) (σ 4) = oriented P (σ * cycle) :=
    pairVolume_eval P (σ * cycle)
  have h₂ : pairVolume P (σ 0) (σ 1) (σ 4) (σ 2) = oriented P (σ * (cycle * cycle)) :=
    pairVolume_eval P (σ * (cycle * cycle))
  rw [pairVolume_eval P σ,h₁,h₂]
  have ht : σ ∘ Fin.natAdd 4 = ![σ 4,σ 5,σ 6,σ 7] := by
    funext i
    fin_cases i <;> rfl
  have ht₁ : (σ * cycle) ∘ Fin.natAdd 4 = ![σ 2,σ 5,σ 6,σ 7] := by
    funext i
    fin_cases i <;> rfl
  have ht₂ : (σ * (cycle * cycle)) ∘ Fin.natAdd 4 = ![σ 3,σ 5,σ 6,σ 7] := by
    funext i
    fin_cases i <;> rfl
  change Sign σ * raw P (σ 0) (σ 1) (σ 2) (σ 3) _ +
      Sign (σ * cycle) * raw P (σ 0) (σ 1) (σ 3) (σ 4) _ +
      Sign (σ * (cycle * cycle)) * raw P (σ 0) (σ 1) (σ 4) (σ 2) _ = 0
  rw [ht,ht₁,ht₂,sign_mul σ cycle,sign_mul σ (cycle*cycle),sign_mul cycle cycle,
    sign_cycle,mul_one,mul_one,mul_one]
  linear_combination Sign σ * raw_cycle P (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7)

private theorem pairVolume_add (P : Fin 8 → Fin 4 → ℝ) (i j k l m : Fin 8)
    (h : [i,j,k,l,m].Nodup) :
    pairVolume P i j l m + pairVolume P j k l m = pairVolume P i k l m := by
  have hc := pairVolume_cycle P l m i j k (by
    simpa [List.nodup_cons,ne_comm,and_assoc,and_left_comm,and_comm] using h)
  rw [pairVolume_exchange P i j l m,pairVolume_exchange P j k l m,
    pairVolume_exchange P k i l m,pairVolume_first P i k l m] at hc
  linear_combination -hc

end Orientation

open PairedMatchingDiscriminant (Four diamond pairedDiscriminant product_discriminant)

def volumeRectangle (P : Fin 8 → Fin 4 → ℝ) (I J : Four (Fin 8)) : ℝ :=
  volume P (I 0) (I 1) (I 2) (I 3) * volume P (J 0) (J 1) (J 2) (J 3)

private theorem paired_oriented (P : Fin 8 → Fin 4 → ℝ) (σ : Equiv.Perm (Fin 8)) :
    pairedDiscriminant (volumeRectangle P) (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) =
      (oriented P σ)^2 := by
  have hp (s t u v : Fin 8) :
      volumeRectangle P (diamond (σ 0) (σ 1) s t) (diamond (σ 2) (σ 3) u v) *
        volumeRectangle P (diamond (σ 0) (σ 1) u v) (diamond (σ 2) (σ 3) s t) =
      (volume P (σ 0) (σ 1) s t * volume P (σ 0) (σ 1) u v) *
        (volume P (σ 2) (σ 3) s t * volume P (σ 2) (σ 3) u v) := by
    simp only [volumeRectangle, diamond, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [pairedDiscriminant, hp,hp,hp,
    product_discriminant (volume_plucker P (σ 0) (σ 1) (σ 4) (σ 5) (σ 6) (σ 7))
      (volume_plucker P (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7))]
  have ht : σ ∘ Fin.natAdd 4 = ![σ 4,σ 5,σ 6,σ 7] := by
    funext i
    fin_cases i <;> rfl
  rw [oriented,ht,mul_pow,sign_sq,one_mul]
  simp only [raw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem paired_square (P : Fin 8 → Fin 4 → ℝ) (i j k l a b c d : Fin 8)
    (h : Function.Injective (![i,j,k,l,a,b,c,d] : Fin 8 → Fin 8)) :
    pairedDiscriminant (volumeRectangle P) i j k l a b c d = (pairVolume P i j k l)^2 := by
  let σ := Equiv.ofBijective ![i,j,k,l,a,b,c,d] ⟨h,Finite.surjective_of_injective h⟩
  exact (paired_oriented P σ).trans (congrArg (fun x : ℝ => x^2) (pairVolume_eval P σ).symm)

private theorem matching_injective : Function.Injective matching := by decide +kernel

private theorem pair_sq₁ (P : Fin 8 → Fin 4 → ℝ) (a b c d : Bool) :
    pairedDiscriminant (volumeRectangle P) (matching (0,a)) (matching (1,b))
      (matching (2,c)) (matching (3,d)) (matching (0,!a)) (matching (1,!b))
      (matching (2,!c)) (matching (3,!d)) =
    pairVolume P (matching (0,a)) (matching (1,b)) (matching (2,c)) (matching (3,d))^2 := by
  apply paired_square
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private theorem pair_sq₂ (P : Fin 8 → Fin 4 → ℝ) (a b c d : Bool) :
    pairedDiscriminant (volumeRectangle P) (matching (0,a)) (matching (2,c))
      (matching (1,b)) (matching (3,d)) (matching (0,!a)) (matching (1,!b))
      (matching (2,!c)) (matching (3,!d)) =
    pairVolume P (matching (0,a)) (matching (2,c)) (matching (1,b)) (matching (3,d))^2 := by
  apply paired_square
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private theorem pair_sq₃ (P : Fin 8 → Fin 4 → ℝ) (a b c d : Bool) :
    pairedDiscriminant (volumeRectangle P) (matching (0,a)) (matching (3,d))
      (matching (1,b)) (matching (2,c)) (matching (0,!a)) (matching (1,!b))
      (matching (2,!c)) (matching (3,!d)) =
    pairVolume P (matching (0,a)) (matching (3,d)) (matching (1,b)) (matching (2,c))^2 := by
  apply paired_square
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem quartic_volume_zero (P : Fin 8 → Fin 4 → ℝ) :
    quartic (volumeRectangle P) = 0 := by
  simp only [quartic, pair_sq₁, pair_sq₂, pair_sq₃]
  let W : PairForm ℝ := fun a b c d => pairVolume P (matching a) (matching b) (matching c) (matching d)
  exact alternate_pairForm W
    (fun a b c d e h => pairVolume_add P _ _ _ _ _ (h.map matching_injective))
    (fun a b c d => pairVolume_exchange P (matching a) (matching b) (matching c) (matching d))

private def realPoint (P : Fin 8 → Fin 2 → ℂ) (i : Fin 8) : Fin 4 → ℝ :=
  ![(P i 0 * star (P i 0)).re, (P i 0 * star (P i 1)).re,
    (P i 0 * star (P i 1)).im, (P i 1 * star (P i 1)).re]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private theorem volume_realPoint (P : Fin 8 → Fin 2 → ℂ) (I : Four (Fin 8)) :
    volume (realPoint P) (I 0) (I 1) (I 2) (I 3) = PairedMatchingDiscriminant.volume P I := by
  simp only [volume, wedge2, realPoint, PairedMatchingDiscriminant.volume,
    PairedMatchingDiscriminant.firstPair, PairedMatchingDiscriminant.secondPair,
    PairedMatchingDiscriminant.bracket, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem quartic_rectangle_zero (P : Fin 8 → Fin 2 → ℂ) :
    quartic (PairedMatchingDiscriminant.rectangle P) = 0 := by
  have h : PairedMatchingDiscriminant.rectangle P = volumeRectangle (realPoint P) := by
    funext I J
    rw [PairedMatchingDiscriminant.rectangle_eq_volume, volumeRectangle,
      volume_realPoint P I, volume_realPoint P J]
  rw [h,quartic_volume_zero]

end OMA.MDO4.GaleVolumeQuartic

namespace OMA.MDO4.GaleIndexedQuartic

open scoped BigOperators

open GaleMatchingCoordinates (Edge Matching matching extend linear)

open GaleScoreRectangle (scoreProduct scoreRectangle)

open PairedMatchingDiscriminant (Four diamond pairedDiscriminant)

private def cellCodes : Fin 35 → ℕ := ![
  0x201e0200, 0x26240806, 0x2c2a0e0c, 0x32301412, 0x38361a18, 0x4442120c, 0x4a481406,
  0x504e0e08, 0x5654100a, 0x68661600, 0x6e6c1002, 0x74720e04, 0x8c8a0a04, 0x92900802,
  0xb0ae0600, 0x4e48302a, 0x50423224, 0x4a442c26, 0x4c462e28, 0x6e60341e, 0x68622e20,
  0x6a642c22, 0x86802822, 0x88822620, 0xa6a0241e, 0x705a523c, 0x6a5c4c3e, 0x685e4a40,
  0x887a4640, 0x867c443e, 0xa49a423c, 0x827c645e, 0x807a625c, 0x9e98605a, 0x9c967e78
]

private def termCodes : Fin 48 → ℕ := ![
  0x888906c00, 0xd16d9508a, 0xe1ae9910c, 0x808904b81, 0xc96d9300b, 0xe1cf1910f,
  0x786882a01, 0xc98e12f8d, 0xd9cf17091, 0x784802980, 0xd18e14f8e, 0xd9ae97010,
  0x89090ef01, 0xa16a95083, 0xb1ab99105, 0x81090ce80, 0x996a93002, 0xb1cc19106,
  0x78e88ad00, 0x998b12f84, 0xa9cc17088, 0x78c80ac81, 0xa18b14f87, 0xa9ab97009,
  0x1008f86c81, 0xb96b1480b, 0xa9aa1878d, 0x1088f84d00, 0xc16b1288a, 0xa9c99878e,
  0x1107002e80, 0xc18a9290c, 0xb1c996810, 0x1105082f01, 0xb98a9490f, 0xb1aa16891,
  0x1010f8e980, 0xe96e14802, 0xd9ad18784, 0x1090f8ca01, 0xf16e12883, 0xd9cc98787,
  0x110f00ab81, 0xf18d92905, 0xe1cc96809, 0x110d08ac00, 0xe98d94906, 0xe1ad16888
]

private def transferCodes : Fin 48 → ℕ := ![
  0x11d48a4d12098b189a074558273a4432386e742712f8947d88200910f80, 0x105417db9b81083637143f565d746a081ce4e85adaf16d8610c8632308b,
  0xfd39f631d820545461841547b9272041121246ad2e9e5fe20d83413f8d, 0x11930a0b928688159705435625384030346c70230af09c8578281919081,
  0x1012979a1b000b3334123d585b76660a28e6ec5ee2f9758e00c0932b18a, 0xf5226ea9e8285d45519405599b070000d5d6072d6ee5e7628e84504e8f,
  0x1553cdcc4f0b099a188658453a27461612524e0dd98ce08548281919081, 0x10146d741b0006e6e81c3d43b8c27a0a1f81845d6d86daf218588dd5e11,
  0xf54de2399828c45c71940467a8870003b0b10497991f209f030dbfc10c, 0x15124d8acf88069715845643382542140e504a09d184e87d38200910f80,
  0x1052ed329b8109e3e51a3f45b6c476082b838859758ee2fa0850bdddf10, 0xfd365ab1a820cd4d618414798a6720437474c517d966a81f840eced00e,
  0xa4d11d492848e27a90f273a455846162caab0470ae10cf5e8280201e81, 0x8cc995c15818d36b81521386376520a28e6ec5ef2d9856e185832f2d83,
  0x84c20e397828c45c719233681945a062523286eead1fde6288863e3c85, 0xa0b919312038d24a60d25384356421420a8ac4312d914fdd8201209f80,
  0x88b191a95008e33b5131f3a61744e081ce4e85afae18d76085042fae82, 0x7caa86b18820cd4d61822379fb25802195f6476eed6765e20b894d4b87,
  0xdcc5553cf8e04a9278e3a2758454432268e8a2dd17558fda8201209f80, 0x88ceef3950083e6671d1f25bec462082b838859856ef2da10c8dda5b09,
  0x7cd5fa31382054546182228808658022f090c4d917a09f1f8608bcbe04, 0xd8ad5124f0d03a6248c3825564340301a8c8629d96d60f598280201e81,
  0x8cb6eb2158184e3641b2127bcc25e0a1f81845d8d76fae200c0edadc08, 0x84be72a948285d4551923299ea45a0623454855957e8269f090bcbcd06,
  0x196817e69f090bcbcd0663be5db880303b6b7021d9616cf598280201e81, 0x8e78a69168188d1521521bc27c25e0a1f81845ce158950d00c06a3218a,
  0x8670bea948285d4551923ba2dc85606138d906cd950ad24f0d03a6248c, 0x1920979f1f8608bcbe0461bc5bb6843237696c25d15974fda8201209f80,
  0x8a00a2196008bc243131fbe25c462082b838858e9609d1510c89a3a28b, 0x7df8d6313820545461822bb33ce54020f999c74dd54c53cf8e04a9278e,
  0x2ee76d65e20b894d4b87be63b85d821410beba0b1116d8fdd8201209f80, 0x8a7cdec96008657d91d1f613a744e081ce4e858950ce159085082a2b10,
  0x7e84aab18820cd4d61822642c6a540238ced44ca118b9312038d24a60d, 0x2e9fed1e6288863e3c85bc61b65b86160cbcb60f090ee0f5e8280201e81,
  0x8e04da516818948ca1b21633876520a28e6ec5c9d14e9611858b2aac11, 0x860cc2397828c45c71923653270560634dae054a51cd1492848e27a90f,
  0x17e699681f840eced00e5db863be82142f777c41d0e9847d38200910f80, 0x106611e99c810dd1d3143fb645c476082b83885958e10c9508503941282,
  0xfe5936b1a820cd4d61841b44bca6e04278f946950d924acf8806971584, 0x179f19209f030dbfc10c5bb661bc861623757845d8e18c8548281919081,
  0x101e91a21c000ec2c4123db843c27a0a1f81845d60e9149d18584949383, 0xf5e14e399828c45c71940b551d06c001b9ba07154dd3cc4f0b099a1886,
  0x2d65eee7628e84504e8fb85dbe63803024cac62b089ef08578281919081, 0x1026556c1c000357581c3d5b5876660a28e6ec5d0c9558e100c0d1b1c08,
  0xf66d22a9e8285d45519405e4a686c002cccd04918a130b928688159705, 0x2d1e6e9fe20d83413f8db65bbc61843218c8c22f1096f87d88200910f80,
  0x105ed5249c810448491a3f5d56746a081ce4e859149d60e910c8e1b9d09, 0xfdf53a31d8205454618415f506e6e0420d8dc511ca548d12098b189a07
]

private def termNumber : Fin 48 → Fin 48 := ![
  0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10, 12, 13, 14, 15,
  16, 17, 18, 20, 19, 21, 23, 22, 24, 25, 26, 27, 28, 29, 30, 32,
  31, 33, 35, 34, 36, 37, 38, 39, 40, 41, 42, 44, 43, 45, 47, 46
]

private def digit (n width i : ℕ) : ℕ := (n >>> (width*i)) % 2^width

private def toFin (n : ℕ) (h : 0 < n) (a : ℕ) : Fin n := ⟨a % n, Nat.mod_lt _ h⟩

private abbrev Code := Bool × Fin 105

private def decodeCell (n : ℕ) : Code := (n.testBit 0, toFin 105 (by decide) (n/2))

private def canonicalCodes (j : Fin 35) (i : Fin 4) : Code := decodeCell (digit (cellCodes j) 8 i.val)

def cells (j : Fin 35) (i : Fin 4) : Fin 105 := (canonicalCodes j i).2

private def sign (negative : Bool) : ℤ := if negative then -1 else 1

def termSign (r : Fin 48) : ℤ := sign ((termCodes r).testBit 0)

def termIndices (r : Fin 48) (i : Fin 6) : Fin 35 :=
  toFin 35 (by decide) (digit (termCodes r / 2) 6 i.val)

def rectangleValues {K : Type*} [CommRing K] (x : Fin 14 → K) (j : Fin 35) : K :=
  let y := fun i => extend x (cells j i)
  y 1 * y 2 - y 0 * y 3

private def discriminant {K : Type*} [CommRing K] (a b c : K) : K :=
  (a-b-c)^2 - 4*b*c

private def triple {K : Type*} [CommRing K] (f : Fin 6 → K) : K :=
  discriminant (f 0*f 1) (f 2*f 3) (f 4*f 5)

private def indexedTerm {K : Type*} [CommRing K] (v : Fin 35 → K) (r : Fin 48) : K :=
  (termSign r : K) * triple (v ∘ termIndices r)

def indexedQuartic {K : Type*} [CommRing K] (x : Fin 14 → K) : K :=
  ∑ r, indexedTerm (rectangleValues x) r

private def orient (e : Edge) : Edge := if e.1 ≤ e.2 then e else e.swap

private def edgeSign (e : Edge) : ℤ := if e.1 ≤ e.2 then 1 else -1

private def direction (m : Matching) : ℤ := (m.map edgeSign).prod

private def lookup (m : Matching) : Option (Fin 105) :=
  (List.finRange 105).find? fun j => (m.map orient).isPerm (matching j)

private def encodeCell (m : Matching) : Option Code :=
  (lookup m).map fun j => (direction m == -1, j)

private def cellValue {K : Type*} [CommRing K] (x : Fin 14 → K) (c : Code) : K :=
  (sign c.1 : K) * extend x c.2

private theorem direction_sign (m : Matching) : direction m = 1 ∨ direction m = -1 := by
  induction m with
  | nil => simp [direction]
  | cons e m ih =>
    change edgeSign e * direction m = 1 ∨ edgeSign e * direction m = -1
    by_cases he : e.1 ≤ e.2 <;> rcases ih with h | h <;> simp [edgeSign, he, h]

private theorem scoreProduct_eq_cell {K : Type*} [CommRing K] (x : Fin 14 → K)
    (m : Matching) (c : Code) (h : encodeCell m = some c) :
    scoreProduct x m = cellValue x c := by
  change (direction m : K) * ((lookup m).map (extend x)).getD 0 = _
  cases hm : lookup m with
  | none => simp [encodeCell, hm] at h
  | some j =>
    have hc : (direction m == -1, j) = c := by simpa [encodeCell, hm] using h
    subst c
    rcases direction_sign m with s | s <;> simp [cellValue, sign, s]

private def pairs (I : Four (Fin 8)) (second : Bool) : Matching :=
  if second then [(I 0,I 2),(I 1,I 3)] else [(I 0,I 1),(I 2,I 3)]

private def edges (I J : Four (Fin 8)) (s t : Bool) : Matching := pairs I s ++ pairs J t

private def encodeRectangle (I J : Four (Fin 8)) (i : Fin 4) : Option Code :=
  encodeCell (edges I J (i.val.testBit 1) (i.val.testBit 0))

private def evalRectangle {K : Type*} [CommRing K] (x : Fin 14 → K) (c : Fin 4 → Code) : K :=
  cellValue x (c 1) * cellValue x (c 2) - cellValue x (c 0) * cellValue x (c 3)

private theorem scoreRectangle_eq_code {K : Type*} [CommRing K] (x : Fin 14 → K)
    (I J : Four (Fin 8)) (c : Fin 4 → Code) (hc : ∀ i, encodeRectangle I J i = some (c i)) :
    scoreRectangle x I J = evalRectangle x c := by
  change scoreProduct x (edges I J false true) * scoreProduct x (edges I J true false) -
    scoreProduct x (edges I J false false) * scoreProduct x (edges I J true true) = _
  have h (i : Fin 4) :
      scoreProduct x (edges I J (i.val.testBit 1) (i.val.testBit 0)) = cellValue x (c i) :=
    scoreProduct_eq_cell x _ _ (hc i)
  exact congrArg₂ (· - ·) (congrArg₂ (· * ·) (h 1) (h 2)) (congrArg₂ (· * ·) (h 0) (h 3))

private theorem canonical_positive (j : Fin 35) (i : Fin 4) : (canonicalCodes j i).1 = false := by
  revert j i
  decide +kernel

private theorem canonical_eq_eval {K : Type*} [CommRing K] (x : Fin 14 → K) (j : Fin 35) :
    rectangleValues x j = evalRectangle x (canonicalCodes j) := by
  simp [rectangleValues, evalRectangle, cellValue, sign, cells, canonical_positive]

private def coefficient (c : Code) (i : Fin 14) : ℤ := sign c.1 * linear c.2 i

private def bilinear (c : Fin 4 → Code) (i j : Fin 14) : ℤ :=
  coefficient (c 1) i * coefficient (c 2) j - coefficient (c 0) i * coefficient (c 3) j

private def symmetric (c : Fin 4 → Code) (i j : Fin 14) : ℤ := bilinear c i j + bilinear c j i

private theorem cellValue_eq_sum {K : Type*} [CommRing K] (x : Fin 14 → K) (c : Code) :
    cellValue x c = ∑ i, (coefficient c i : K) * x i := by
  simp [cellValue, coefficient, extend, Finset.mul_sum, mul_assoc]

private theorem product_linear {K : Type*} [CommRing K] (x : Fin 14 → K) (a b : Fin 14 → ℤ) :
    (∑ i, (a i : K) * x i) * (∑ j, (b j : K) * x j) =
      ∑ i, ∑ j, (↑(a i * b j) : K) * x i * x j := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem evalRectangle_eq_sum {K : Type*} [CommRing K] (x : Fin 14 → K) (c : Fin 4 → Code) :
    evalRectangle x c = ∑ i, ∑ j, (bilinear c i j : K) * x i * x j := by
  simp only [evalRectangle, cellValue_eq_sum, product_linear, ← Finset.sum_sub_distrib,
    bilinear, Int.cast_sub, sub_mul]

private theorem twice_evalRectangle {K : Type*} [CommRing K] (x : Fin 14 → K) (c : Fin 4 → Code) :
    2 * evalRectangle x c = ∑ i, ∑ j, (symmetric c i j : K) * x i * x j := by
  have reverse : evalRectangle x c = ∑ i, ∑ j, (bilinear c j i : K) * x i * x j := by
    rw [evalRectangle_eq_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ = evalRectangle x c + evalRectangle x c := two_mul _
    _ = _ := by
      nth_rw 1 [evalRectangle_eq_sum]
      rw [reverse]
      simp only [symmetric, Int.cast_add, add_mul, Finset.sum_add_distrib]

private def ordered (i : Fin 3) (v : Four (Fin 8)) : Four (Fin 8) :=
  (![v, ![v 0,v 2,v 1,v 3], ![v 0,v 3,v 1,v 2]] : Fin 3 → Four (Fin 8)) i

private def chosen (r : Fin 48) (i : Fin 4) : Bool := (r.val / 3).testBit (3-i.val)

private def pairing (r : Fin 48) : Fin 3 := toFin 3 (by decide) r.val

private def rawSign (r : Fin 48) : ℤ := sign (chosen r 0) * sign (chosen r 1) * sign (chosen r 2) * sign (chosen r 3)

private def selected (r : Fin 48) : Four (Fin 8) :=
  ordered (pairing r) (fun i => GaleVolumeQuartic.matching (i, chosen r i))

private def other (r : Fin 48) : Four (Fin 8) :=
  fun i => GaleVolumeQuartic.matching (i, !chosen r i)

private def query (r : Fin 48) (k : Fin 6) : Four (Fin 8) × Four (Fin 8) :=
  let u := selected r
  let v := ordered (toFin 3 (by decide) (k.val/2)) (other r)
  if k.val.testBit 0 then (diamond (u 0) (u 1) (v 2) (v 3), diamond (u 2) (u 3) (v 0) (v 1))
  else (diamond (u 0) (u 1) (v 0) (v 1), diamond (u 2) (u 3) (v 2) (v 3))

private def canonicalIndex (r : Fin 48) (i : Fin 6) : Fin 35 :=
  toFin 35 (by decide) (digit (transferCodes r) 39 i.val / 2 % 64)

private def orientation (r : Fin 48) (i : Fin 6) : ℤ :=
  sign ((digit (transferCodes r) 39 i.val).testBit 0)

private def rawCodes (r : Fin 48) (i : Fin 6) (j : Fin 4) : Code :=
  decodeCell (digit (digit (transferCodes r) 39 i.val / 128) 8 j.val)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 200000000 in
private theorem raw_lookup (r : Fin 48) (i : Fin 6) (j : Fin 4) :
    encodeRectangle (query r i).1 (query r i).2 j = some (rawCodes r i j) := by
  revert i j
  fin_cases r <;> decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 200000000 in
private theorem raw_coefficients (r : Fin 48) (i : Fin 6) (p q : Fin 14) :
    symmetric (rawCodes r i) p q = orientation r i * symmetric (canonicalCodes (canonicalIndex r i)) p q := by
  revert i p q
  fin_cases r <;> decide +kernel

private theorem raw_rectangle (x : Fin 14 → ℝ) (r : Fin 48) (i : Fin 6) :
    scoreRectangle x (query r i).1 (query r i).2 =
      (orientation r i : ℝ) * rectangleValues x (canonicalIndex r i) := by
  rw [scoreRectangle_eq_code x _ _ _ (raw_lookup r i), canonical_eq_eval]
  have htarget : 2 * evalRectangle x (rawCodes r i) =
      (orientation r i : ℝ) * (2 * evalRectangle x (canonicalCodes (canonicalIndex r i))) := by
    rw [twice_evalRectangle, twice_evalRectangle]
    simp only [raw_coefficients, Int.cast_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  linarith only [htarget]

private def rawTerm (f : Four (Fin 8) → Four (Fin 8) → ℝ) (r : Fin 48) : ℝ :=
  triple (fun i => f (query r i).1 (query r i).2)

private theorem rawTerm_eq_paired (f : Four (Fin 8) → Four (Fin 8) → ℝ) (r : Fin 48) :
    rawTerm f r = pairedDiscriminant f (selected r 0) (selected r 1) (selected r 2) (selected r 3)
      (other r 0) (other r 1) (other r 2) (other r 3) := by
  simp [rawTerm, triple, query, ordered, toFin, pairedDiscriminant, discriminant,
    PairedMatchingDiscriminant.discriminant, Matrix.cons_val]
  ring

private def diff (f : Bool → ℝ) : ℝ := f false - f true

private theorem diff_eq_sum (f : Bool → ℝ) : diff f = ∑ b : Bool, (sign b : ℝ) * f b := by
  simp [diff, sign, sub_eq_add_neg, add_comm]

private abbrev Label := Bool × Bool × Bool × Bool × Fin 3

private def bit (b : Bool) : ℕ := if b then 1 else 0

private def labelIndex (v : Label) : Fin 48 :=
  toFin 48 (by decide) (24 * bit v.1 + 12 * bit v.2.1 + 6 * bit v.2.2.1 +
    3 * bit v.2.2.2.1 + v.2.2.2.2.val)

private theorem labelIndex_bijective : Function.Bijective labelIndex := by decide +kernel

private theorem labelIndex_data (v : Label) :
    chosen (labelIndex v) 0 = v.1 ∧ chosen (labelIndex v) 1 = v.2.1 ∧
    chosen (labelIndex v) 2 = v.2.2.1 ∧ chosen (labelIndex v) 3 = v.2.2.2.1 ∧
    pairing (labelIndex v) = v.2.2.2.2 := by
  revert v
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 15000000 in
private theorem alternate_indexed (f : Bool → Bool → Bool → Bool → Fin 3 → ℝ) :
    GaleVolumeQuartic.alternate (fun a b c d => f a b c d 0 + f a b c d 1 + f a b c d 2) =
      ∑ r : Fin 48, (rawSign r : ℝ) * f (chosen r 0) (chosen r 1) (chosen r 2) (chosen r 3) (pairing r) := by
  change (diff fun a => diff fun b => diff fun c => diff fun d =>
    f a b c d 0 + f a b c d 1 + f a b c d 2) = _
  let term (r : Fin 48) := (rawSign r : ℝ) *
    f (chosen r 0) (chosen r 1) (chosen r 2) (chosen r 3) (pairing r)
  have ht (v : Label) : term (labelIndex v) =
      ((sign v.1 * sign v.2.1 * sign v.2.2.1 * sign v.2.2.2.1 : ℤ) : ℝ) *
        f v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 := by
    obtain ⟨h0,h1,h2,h3,h4⟩ := labelIndex_data v
    simp only [term, rawSign, h0, h1, h2, h3, h4]
  let term' (v : Label) :=
    ((sign v.1 * sign v.2.1 * sign v.2.2.1 * sign v.2.2.2.1 : ℤ) : ℝ) *
      f v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2
  change _ = ∑ r, term r
  calc
    _ = ∑ v, term' v := by
      simp only [term', Fintype.sum_prod_type]
      simp_rw [diff_eq_sum, ← Fin.sum_univ_three, Finset.mul_sum]
      simp only [Int.cast_mul, mul_assoc]
    _ = ∑ v : Label, term (labelIndex v) := Finset.sum_congr rfl fun v _ => (ht v).symm
    _ = _ := (Equiv.ofBijective labelIndex labelIndex_bijective).sum_comp term

private theorem quartic_as_raw (f : Four (Fin 8) → Four (Fin 8) → ℝ) :
    GaleVolumeQuartic.quartic f = ∑ r, (rawSign r : ℝ) * rawTerm f r := by
  let g (a b c d : Bool) (p : Fin 3) :=
    let u := ordered p (fun i => GaleVolumeQuartic.matching (i, (![a,b,c,d] : Fin 4 → Bool) i))
    let v := fun i => GaleVolumeQuartic.matching (i, ! (![a,b,c,d] : Fin 4 → Bool) i)
    pairedDiscriminant f (u 0) (u 1) (u 2) (u 3) (v 0) (v 1) (v 2) (v 3)
  change GaleVolumeQuartic.alternate (fun a b c d => g a b c d 0 + g a b c d 1 + g a b c d 2) = _
  rw [alternate_indexed]
  apply Finset.sum_congr rfl
  intro r _
  rw [rawTerm_eq_paired]
  have hchoice : (![chosen r 0, chosen r 1, chosen r 2, chosen r 3] : Fin 4 → Bool) = chosen r := by
    funext i
    fin_cases i <;> rfl
  simp only [g, hchoice, selected, other]

private def canonicalPair (a b : Fin 35) : Fin 35 × Fin 35 := (min a b,max a b)

private def products (f : Fin 6 → Fin 35) : List (Fin 35 × Fin 35) :=
  [canonicalPair (f 0) (f 1), canonicalPair (f 2) (f 3), canonicalPair (f 4) (f 5)]

private def discList (v : List ℝ) : ℝ := 2 * (v.map fun a => a^2).sum - v.sum^2

private theorem discList_perm {v w : List ℝ} (h : v.Perm w) : discList v = discList w := by
  rw [discList, discList, h.sum_eq, (h.map fun a => a^2).sum_eq]

private theorem evalPair_minmax (v : Fin 35 → ℝ) (a b : Fin 35) :
    v (min a b) * v (max a b) = v a * v b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, mul_comm]

private theorem triple_eq_products (v : Fin 35 → ℝ) (i : Fin 6 → Fin 35) :
    triple (v ∘ i) = discList ((products i).map fun ab => v ab.1 * v ab.2) := by
  simp only [triple, discriminant, Function.comp_apply, discList, products, canonicalPair, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, evalPair_minmax]
  ring

private theorem product_indices (r : Fin 48) :
    (products (canonicalIndex r)).Perm (products (termIndices (termNumber r))) := by
  revert r
  decide +kernel

private theorem raw_directions (r : Fin 48) :
    let e := orientation r 0*orientation r 1
    orientation r 2*orientation r 3 = e ∧ orientation r 4*orientation r 5 = e ∧ e^2 = 1 := by
  revert r
  decide +kernel

private theorem raw_sign_eq (r : Fin 48) : rawSign r = termSign (termNumber r) := by
  revert r
  decide +kernel

private theorem termNumber_bijective : Function.Bijective termNumber := by decide +kernel

private theorem triple_eq_of_products_perm (v : Fin 35 → ℝ) (k l : Fin 6 → Fin 35)
    (h : (products k).Perm (products l)) : triple (v ∘ k) = triple (v ∘ l) := by
  rw [triple_eq_products v k, triple_eq_products v l]
  exact discList_perm (h.map (fun ab => v ab.1 * v ab.2))

private theorem discriminant_scaled (e a b c : ℝ) :
    discriminant (e*a) (e*b) (e*c) = e^2 * discriminant a b c := by
  unfold discriminant
  ring

set_option maxHeartbeats 2000000 in
private theorem rawTerm_eq_indexed (x : Fin 14 → ℝ) (r : Fin 48) :
    rawTerm (scoreRectangle x) r = triple (rectangleValues x ∘ termIndices (termNumber r)) := by
  have product_perm := triple_eq_of_products_perm (rectangleValues x) _ _ (product_indices r)
  rw [← product_perm]
  obtain ⟨h₁,h₂,hs⟩ := raw_directions r
  let e : ℤ := orientation r 0 * orientation r 1
  have he : (e : ℝ)^2 = 1 := by exact_mod_cast hs
  have h (a b : Fin 6) (hab : orientation r a * orientation r b = e) :
      scoreRectangle x (query r a).1 (query r a).2 * scoreRectangle x (query r b).1 (query r b).2 =
        (e : ℝ) * (rectangleValues x (canonicalIndex r a) * rectangleValues x (canonicalIndex r b)) := by
    simp only [raw_rectangle]
    rw [← hab, Int.cast_mul]
    ring
  simp only [rawTerm, triple, h 0 1 rfl, h 2 3 h₁, h 4 5 h₂, Function.comp_apply,
    discriminant_scaled, he, one_mul]

theorem indexedQuartic_eq_quartic (x : Fin 14 → ℝ) :
    indexedQuartic x = GaleVolumeQuartic.quartic (scoreRectangle x) := by
  rw [quartic_as_raw]
  simp only [raw_sign_eq, rawTerm_eq_indexed, indexedQuartic]
  exact ((Equiv.ofBijective termNumber termNumber_bijective).sum_comp (indexedTerm (rectangleValues x))).symm

end OMA.MDO4.GaleIndexedQuartic

namespace OMA.MDO4.GaleQuarticHeight

open Matrix SpectralCubic

open scoped Matrix

def pairCoefficients {R : Type*} [CommRing R] (a b c d : R) : Fin 3 → R :=
  ![a*c, a*d+b*c, b*d]

theorem pair_eval {R : Type*} [CommRing R] (a b c d m : R) :
    let v := pairCoefficients a b c d
    (a+m*b)*(c+m*d) = v 0 + m*v 1 + m^2*v 2 := by
  dsimp [pairCoefficients]
  ring

def discriminantCoefficients {R : Type*} [CommRing R] (x y z : Fin 3 → R) : Fin 5 → R :=
  let s := fun i => x i - y i - z i
  ![s 0 ^ 2 - 4*y 0*z 0,
    2*s 0*s 1 - 4*(y 0*z 1+y 1*z 0),
    s 1 ^ 2 + 2*s 0*s 2 - 4*(y 0*z 2+y 1*z 1+y 2*z 0),
    2*s 1*s 2 - 4*(y 1*z 2+y 2*z 1),
    s 2 ^ 2 - 4*y 2*z 2]

theorem discriminant_eval {R : Type*} [CommRing R] (x y z : Fin 3 → R) (m : R) :
    let atHeight := fun v : Fin 3 → R => v 0 + m*v 1 + m^2*v 2
    let c := discriminantCoefficients x y z
    (atHeight x - atHeight y - atHeight z)^2 - 4*atHeight y*atHeight z =
      c 0 + m*c 1 + m^2*c 2 + m^3*c 3 + m^4*c 4 := by
  dsimp [discriminantCoefficients]
  ring

theorem height_of_rank_two (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2)
    (g : Fin 14 → ℝ) (m : ℝ)
    (hs : (fun i => (coordinates A i).re) = m • ones - g) :
    cubic g / 6 = (quadratic g / 2) * m := by
  have hc := (real_constraints_of_rank_le_two A hA).1
  change cubic (fun i => (coordinates A i).re) = 0 at hc
  rw [hs, cubic_negShift] at hc
  linarith only [hc, mul_comm m (quadratic g)]

end OMA.MDO4.GaleQuarticHeight

namespace OMA.MDO4.GaleCubicHeight

open GaleIndexedQuartic (termSign termIndices)

open scoped BigOperators Matrix

private def termIndexTable : Fin 48 → Fin 6 → Fin 35 :=
![
  ![0,24,3,18,4,17],
  ![5,33,10,27,11,26],
  ![6,34,12,29,13,28],
  ![0,23,2,18,4,16],
  ![5,32,9,27,11,25],
  ![7,34,12,30,14,28],
  ![0,20,1,17,3,15],
  ![6,31,9,28,12,25],
  ![8,33,11,30,14,27],
  ![0,19,1,16,2,15],
  ![7,31,10,28,12,26],
  ![8,32,11,29,13,27],
  ![0,30,7,18,8,17],
  ![1,33,10,21,11,20],
  ![2,34,12,23,13,22],
  ![0,29,6,18,8,16],
  ![1,32,9,21,11,19],
  ![3,34,12,24,14,22],
  ![0,26,5,17,7,15],
  ![2,31,9,22,12,19],
  ![4,33,11,24,14,21],
  ![0,25,5,16,6,15],
  ![3,31,10,22,12,20],
  ![4,32,11,23,13,21],
  ![0,25,3,31,4,32],
  ![5,16,10,22,11,23],
  ![6,15,12,20,13,21],
  ![0,26,2,31,4,33],
  ![5,17,9,22,11,24],
  ![7,15,12,19,14,21],
  ![0,29,1,32,3,34],
  ![6,18,9,21,12,24],
  ![8,16,11,19,14,22],
  ![0,30,1,33,2,34],
  ![7,18,10,21,12,23],
  ![8,17,11,20,13,22],
  ![0,19,7,31,8,32],
  ![1,16,10,28,11,29],
  ![2,15,12,26,13,27],
  ![0,20,6,31,8,33],
  ![1,17,9,28,11,30],
  ![3,15,12,25,14,27],
  ![0,23,5,32,7,34],
  ![2,18,9,27,12,30],
  ![4,16,11,25,14,28],
  ![0,24,5,33,6,34],
  ![3,18,10,27,12,29],
  ![4,17,11,26,13,28]]

private def termSignTable : Fin 48 → ℤ := ![1,1,1,-1,-1,-1,-1,-1,-1,1,1,1,-1,-1,-1,1,1,1,1,1,1,-1,-1,-1,-1,-1,-1,1,1,1,1,1,1,-1,-1,-1,1,1,1,-1,-1,-1,-1,-1,-1,1,1,1]

set_option maxHeartbeats 8000000 in
private theorem termIndices_eq (r : Fin 48) (i : Fin 6) :
    termIndices r i = termIndexTable r i := by
  revert r i
  decide +kernel

private theorem termSign_eq (r : Fin 48) : termSign r = termSignTable r := by
  revert r
  decide +kernel

variable {R : Type*} [CommRing R]

def slopes (a b c d : R) : Fin 35 → R :=
  ![0,0,0,0,0,0,0,0,0, 2*(a+c+d),2*(d-b),-2*(a+b+c),-2*(a+b+c),2*(d-b),2*(a+c+d),
    0,0,0,0, 2*(a+b+d),2*(a-c),-2*(b+c+d),-2*(b+c+d),2*(a-c),2*(a+b+d),
    2*(b-c),2*(a+b-c-d),2*(a-d),2*(a-d),2*(a+b-c-d),2*(b-c), 0,0,0,0]

def weight : Fin 35 → ℤ :=
  ![0,0,0,0,0,0,0,0,0,-1,1,-1,-1,1,-1,0,0,0,0,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,0,0,0,0]

def κ (a b c d : R) : R :=
  a^2+a*b+b^2-c^2-c*d-d^2

def addConst (u : Fin 35 → R) : R :=
  ∑ i, (weight i : R) * u i

private def at3 (u v : Fin 6 → R) : R :=
  let t := fun i j => u i*v j+v i*u j
  let r := fun i j => v i*v j
  2*(t 0 1-t 2 3-t 4 5)*(r 0 1-r 2 3-r 4 5)
    -4*(t 2 3*r 4 5+r 2 3*t 4 5)

def cubicCoefficient (u v : Fin 35 → R) : R :=
  ∑ j, (termSign j : R) * at3 (u ∘ termIndices j) (v ∘ termIndices j)

def fourthCoefficient (v : Fin 35 → R) : R :=
  ∑ j, let w := v ∘ termIndices j
       (termSign j : R)*((w 0*w 1-w 2*w 3-w 4*w 5)^2-4*(w 2*w 3)*(w 4*w 5))

open GaleQuarticHeight (pairCoefficients discriminantCoefficients)

private def pairAt (u v : Fin 35 → R) (i j : Fin 35) : Fin 3 → R :=
  pairCoefficients (u i) (v i) (u j) (v j)

private def atHeight (u v : Fin 35 → R) (r : Fin 48) : Fin 5 → R :=
  let index := termIndices r
  discriminantCoefficients (pairAt u v (index 0) (index 1))
    (pairAt u v (index 2) (index 3)) (pairAt u v (index 4) (index 5))

def heightCoefficient (u v : Fin 35 → R) (i : Fin 5) : R :=
  ∑ r, (termSign r : R)*atHeight u v r i

theorem heightCoefficient_three (u v : Fin 35 → R) :
    heightCoefficient u v 3 = cubicCoefficient u v := by
  rfl

theorem heightCoefficient_four (u v : Fin 35 → R) :
    heightCoefficient u v 4 = fourthCoefficient v := by
  rfl

theorem indexedQuartic_affine (x : Fin 14 → R) (u v : Fin 35 → R) (t : R)
    (h : ∀ i, GaleIndexedQuartic.rectangleValues x i = u i+t*v i) :
    GaleIndexedQuartic.indexedQuartic x =
      heightCoefficient u v 0 + t*heightCoefficient u v 1 +
      t^2*heightCoefficient u v 2 + t^3*heightCoefficient u v 3 +
      t^4*heightCoefficient u v 4 := by
  let Y (r : Fin 48) (i : Fin 6) := GaleIndexedQuartic.rectangleValues x (termIndices r i)
  let c := atHeight u v
  have hp (i j : Fin 35) : (u i+t*v i)*(u j+t*v j) =
      pairAt u v i j 0+t*pairAt u v i j 1+t^2*pairAt u v i j 2 :=
    GaleQuarticHeight.pair_eval (u i) (v i) (u j) (v j) t
  change (∑ r, (termSign r : R) *
    ((Y r 0*Y r 1-Y r 2*Y r 3-Y r 4*Y r 5)^2-4*(Y r 2*Y r 3)*(Y r 4*Y r 5))) = _
  calc
    _ = ∑ r, (termSign r : R)*(c r 0+t*c r 1+t^2*c r 2+t^3*c r 3+t^4*c r 4) := by
      apply Finset.sum_congr rfl
      intro r _
      simp only [Y, h, hp]
      exact congrArg (fun z : R => (termSign r : R) * z)
        (GaleQuarticHeight.discriminant_eval _ _ _ t)
    _ = ∑ r, ((termSign r : R)*c r 0+t*((termSign r : R)*c r 1)+
        t^2*((termSign r : R)*c r 2)+t^3*((termSign r : R)*c r 3)+t^4*((termSign r : R)*c r 4)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp only [heightCoefficient, c, Finset.sum_add_distrib, ← Finset.mul_sum]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem fourth_from_slopes (a b c d : R) :
    fourthCoefficient (slopes a b c d) = 0 := by
  simp only [fourthCoefficient, Fin.sum_univ_succ, Fin.sum_univ_zero, Function.comp_apply, termSign_eq, termIndices_eq,
    termSignTable, termIndexTable, slopes, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val,
    Int.cast_one, Int.cast_neg, one_mul, zero_mul, mul_zero, add_zero, sub_zero, zero_sub]
  ring!

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem cubic_from_slopes (u : Fin 35 → R) (a b c d : R) :
    cubicCoefficient u (slopes a b c d) = 64*(a+b+c)*κ a b c d*addConst u := by
  simp only [cubicCoefficient, addConst, Fin.sum_univ_succ, Fin.sum_univ_zero, at3, Function.comp_apply,
    termSign_eq, termIndices_eq, termSignTable, termIndexTable, weight, slopes, κ, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val,
    Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, zero_mul, mul_zero,
    add_zero, zero_add, sub_zero, zero_sub]
  ring!

end OMA.MDO4.GaleCubicHeight

namespace OMA.MDO4.KroneckerCertificate

open scoped BigOperators Polynomial

open Polynomial

theorem polynomial_eq_zero_of_eval_zero (p : ℤ[X]) {b : ℤ} (hb : 0 < b)
    (hc : ∀ j, |p.coeff j| < b) (he : p.eval b = 0) : p = 0 := by
  have hmain : ∀ n : ℕ, ∀ q : ℤ[X], q.natDegree ≤ n →
      (∀ j, |q.coeff j| < b) → q.eval b = 0 → q = 0 := by
    intro n
    induction n with
    | zero =>
      intro q hd _ hv
      have hq := Polynomial.eq_C_of_natDegree_le_zero hd
      rw [hq, Polynomial.eval_C] at hv
      rw [hq, hv, map_zero]
    | succ n ih =>
      intro q hd hq hv
      have hsplit : b * q.divX.eval b + q.coeff 0 = 0 := by
        simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, hv] using
          congrArg (Polynomial.eval b) (Polynomial.X_mul_divX_add q)
      have hdvd : b ∣ q.coeff 0 := by
        refine ⟨-(q.divX.eval b), ?_⟩
        rw [mul_neg]
        exact eq_neg_of_add_eq_zero_right hsplit
      have hsmall : (q.coeff 0).natAbs < b.natAbs := by
        have hcast : ((q.coeff 0).natAbs : ℤ) < (b.natAbs : ℤ) := by
          rw [← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs, abs_of_pos hb]
          exact hq 0
        exact_mod_cast hcast
      have hz : q.coeff 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hsmall
      have heval : q.divX.eval b = 0 := by
        rw [hz, add_zero] at hsplit
        exact (mul_eq_zero.mp hsplit).resolve_left hb.ne'
      have hdeg : q.divX.natDegree ≤ n := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
        omega
      have htail := ih q.divX hdeg (fun j => by simpa only [Polynomial.coeff_divX] using hq (j+1)) heval
      rw [← Polynomial.X_mul_divX_add q, hz, htail, mul_zero, map_zero, add_zero]
  exact hmain p.natDegree p le_rfl hc he

private def digitsValue {s : ℕ} (r : ℕ) (f : Fin s → ℕ) : ℕ :=
  ∑ i, f i * r^i.val

private theorem digitsValue_cons {s : ℕ} (r : ℕ) (f : Fin (s+1) → ℕ) :
    digitsValue r f = f 0 + r * digitsValue r (f ∘ Fin.succ) := by
  unfold digitsValue
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Function.comp_apply, Fin.val_succ, pow_succ,
    Nat.mul_left_comm, Nat.mul_comm]

private theorem digitsValue_injective {s r : ℕ} (hr : 0 < r) {f g : Fin s → ℕ}
    (hf : ∀ i, f i < r) (hg : ∀ i, g i < r) (he : digitsValue r f = digitsValue r g) : f = g := by
  induction s with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ s ih =>
    rw [digitsValue_cons, digitsValue_cons] at he
    have hhead : f 0 = g 0 := by
      have h := congrArg (· % r) he
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] using h
    have htail : digitsValue r (f ∘ Fin.succ) = digitsValue r (g ∘ Fin.succ) := by
      rw [hhead] at he
      exact Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel he)
    have ht := ih (fun i => hf i.succ) (fun i => hg i.succ) htail
    funext i
    exact Fin.cases hhead (fun j => congrFun ht j) i

def exponent {s : ℕ} (d : ℕ) (m : Fin s →₀ ℕ) : ℕ :=
  digitsValue (d+1) m

theorem exponent_injective {s d : ℕ} {m n : Fin s →₀ ℕ}
    (hm : ∀ i, m i ≤ d) (hn : ∀ i, n i ≤ d) (he : exponent d m = exponent d n) : m = n := by
  apply DFunLike.coe_injective
  exact digitsValue_injective (Nat.succ_pos d) (fun i => Nat.lt_succ_of_le (hm i))
    (fun i => Nat.lt_succ_of_le (hn i)) he

noncomputable def encode {s : ℕ} (d : ℕ) : MvPolynomial (Fin s) ℤ →+* ℤ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => X ^ ((d+1)^i.val))

private theorem encode_monomial {s : ℕ} (d : ℕ) (m : Fin s →₀ ℕ) (c : ℤ) :
    encode d (MvPolynomial.monomial m c) = Polynomial.monomial (exponent d m) c := by
  rw [encode, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, exponent, digitsValue, Nat.mul_comm,
    Polynomial.C_mul_X_pow_eq_monomial]

private theorem encode_sum {s : ℕ} (d : ℕ) (p : MvPolynomial (Fin s) ℤ) :
    encode d p = ∑ m ∈ p.support, Polynomial.monomial (exponent d m) (p.coeff m) := by
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [encode_monomial]

theorem coeff_encode {s : ℕ} (d : ℕ) (p : MvPolynomial (Fin s) ℤ)
    (hd : ∀ i, p.degreeOf i ≤ d) {m : Fin s →₀ ℕ} (hm : m ∈ p.support) :
    (encode d p).coeff (exponent d m) = p.coeff m := by
  rw [encode_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
  · exact Polynomial.coeff_monomial_same _ _
  · intro n hn hnm
    apply Polynomial.coeff_monomial_of_ne
    exact fun he => hnm (exponent_injective (fun i => (MvPolynomial.degreeOf_le_iff.mp (hd i)) n hn)
      (fun i => (MvPolynomial.degreeOf_le_iff.mp (hd i)) m hm) he.symm)
  · exact fun hn => False.elim (hn hm)

theorem eval_encode {s : ℕ} (d : ℕ) (b : ℤ) (p : MvPolynomial (Fin s) ℤ) :
    (encode d p).eval b = MvPolynomial.eval (fun i => b^((d+1)^i.val)) p := by
  rw [encode_sum, Polynomial.eval_finsetSum, MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro m _
  simp only [Polynomial.eval_monomial, exponent, digitsValue, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, Nat.mul_comm]

theorem coeff_encode_bound {s : ℕ} (d : ℕ) (p : MvPolynomial (Fin s) ℤ) {b : ℤ}
    (hb : 0 < b) (hd : ∀ i, p.degreeOf i ≤ d) (hc : ∀ m, |p.coeff m| < b) (j : ℕ) :
    |(encode d p).coeff j| < b := by
  by_cases h : ∃ m ∈ p.support, exponent d m = j
  · obtain ⟨m, hm, hj⟩ := h
    rw [← hj, coeff_encode d p hd hm]
    exact hc m
  · have hz : (encode d p).coeff j = 0 := by
      rw [encode_sum, Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro m hm
      exact Polynomial.coeff_monomial_of_ne _ (fun h' => h ⟨m, hm, h'.symm⟩)
    simpa only [hz, abs_zero] using hb

theorem eq_zero_of_encode_eq_zero {s : ℕ} (d : ℕ) (p : MvPolynomial (Fin s) ℤ)
    (hd : ∀ i, p.degreeOf i ≤ d) (henc : encode d p = 0) : p = 0 := by
  by_contra hn
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hn
  have h := coeff_encode d p hd hm
  rw [henc, Polynomial.coeff_zero] at h
  exact (MvPolynomial.mem_support_iff.mp hm) h.symm

theorem eq_zero_of_kronecker_eval_zero {s : ℕ} (d : ℕ) (p : MvPolynomial (Fin s) ℤ)
    {b : ℤ} (hb : 0 < b) (hd : ∀ i, p.degreeOf i ≤ d) (hc : ∀ m, |p.coeff m| < b)
    (he : MvPolynomial.eval (fun i => b^((d+1)^i.val)) p = 0) : p = 0 :=
  eq_zero_of_encode_eq_zero d p hd (polynomial_eq_zero_of_eval_zero _ hb
    (coeff_encode_bound d p hb hd hc) ((eval_encode d b p).trans he))

theorem eq_of_kronecker_eval_eq {s : ℕ} (d : ℕ) (p q : MvPolynomial (Fin s) ℤ)
    {b : ℤ} (hb : 0 < b) (hp : ∀ i, p.degreeOf i ≤ d) (hq : ∀ i, q.degreeOf i ≤ d)
    (hc : ∀ m, |p.coeff m - q.coeff m| < b)
    (he : MvPolynomial.eval (fun i => b^((d+1)^i.val)) p =
      MvPolynomial.eval (fun i => b^((d+1)^i.val)) q) : p = q := by
  apply sub_eq_zero.mp
  apply eq_zero_of_kronecker_eval_zero d _ hb
  · exact fun i => (MvPolynomial.degreeOf_sub_le i p q).trans (max_le (hp i) (hq i))
  · intro m
    simpa only [MvPolynomial.coeff_sub] using hc m
  · rw [map_sub, sub_eq_zero]
    exact he

section FourCycleExample

open scoped Matrix

open Matrix SpectralCubic SpectralMatching

end FourCycleExample

end OMA.MDO4.KroneckerCertificate

namespace OMA.MDO4.GalePackedHomogeneous

open scoped BigOperators Polynomial

variable {n d e : ℕ} {R : Type*} [CommRing R]
variable {w : Fin n → ℕ}

inductive Expr (n : ℕ) : ℕ → Type
  | zero (d : ℕ) : Expr n d
  | constant : ℤ → Expr n 0
  | var : Fin n → Expr n 1
  | add {k : ℕ} : Expr n k → Expr n k → Expr n k
  | scale {k : ℕ} : ℤ → Expr n k → Expr n k
  | mul {k l : ℕ} : Expr n k → Expr n l → Expr n (k+l)

namespace Expr

instance : Add (Expr n d) := ⟨.add⟩

instance : Zero (Expr n d) := ⟨.zero d⟩

instance : Sub (Expr n d) := ⟨fun a b => .add a (.scale (-1) b)⟩

instance : SMul ℤ (Expr n d) := ⟨.scale⟩

def eval (x : Fin n → R) : {k : ℕ} → Expr n k → R
  | _, .zero _ => 0
  | _, .constant c => c
  | _, .var i => x i
  | _, .add a b => a.eval x+b.eval x
  | _, .scale c a => (c : R)*a.eval x
  | _, .mul a b => a.eval x*b.eval x

@[simp] theorem eval_zero (x : Fin n → R) : (0 : Expr n d).eval x = 0 := rfl
@[simp] theorem eval_constant (x : Fin n → R) (c : ℤ) :
    (Expr.constant (n := n) c).eval x = (c : R) := rfl
@[simp] theorem eval_var (x : Fin n → R) (i : Fin n) : (Expr.var i).eval x = x i := rfl
@[simp] theorem eval_add (x : Fin n → R) (a b : Expr n d) :
    (a+b).eval x = a.eval x+b.eval x := rfl
@[simp] theorem eval_sub (x : Fin n → R) (a b : Expr n d) :
    (a-b).eval x = a.eval x-b.eval x := by
  change a.eval x + ((-1:ℤ) : R)*b.eval x = _
  simp [sub_eq_add_neg]
@[simp] theorem eval_scale (x : Fin n → R) (c : ℤ) (a : Expr n d) :
    (c • a).eval x = (c : R)*a.eval x := rfl
@[simp] theorem eval_mul (x : Fin n → R) (a : Expr n d) (b : Expr n e) :
    (a.mul b).eval x = a.eval x*b.eval x := rfl

@[simp] theorem eval_listSum (x : Fin n → R) (p : List (Expr n d)) :
    p.sum.eval x = (p.map (eval x)).sum := by
  induction p with
  | nil => exact eval_zero x
  | cons a p ih => simp only [List.sum_cons, List.map_cons, eval_add, ih]

def mass : {k : ℕ} → Expr n k → ℕ
  | _, .zero _ => 0
  | _, .constant c => c.natAbs
  | _, .var _ => 1
  | _, .add a b => a.mass+b.mass
  | _, .scale c a => c.natAbs*a.mass
  | _, .mul a b => a.mass*b.mass

end Expr

private structure Term (n : ℕ) where
  coefficient : ℤ
  word : List (Fin n)

private def Term.scale (c : ℤ) (t : Term n) : Term n := ⟨c*t.coefficient,t.word⟩

private def Term.mul (a b : Term n) : Term n :=
  ⟨a.coefficient*b.coefficient,a.word++b.word⟩

private def terms : {k : ℕ} → Expr n k → List (Term n)
  | _, .zero _ => []
  | _, .constant c => [⟨c,[]⟩]
  | _, .var i => [⟨1,[i]⟩]
  | _, .add a b => terms a ++ terms b
  | _, .scale c a => (terms a).map (Term.scale c)
  | _, .mul a b => (terms a).flatMap fun t => (terms b).map (Term.mul t)

private theorem word_length (e : Expr n d) (t : Term n) (ht : t ∈ terms e) :
    t.word.length = d := by
  induction e generalizing t with
  | zero => simp [terms] at ht
  | constant =>
    have h := List.mem_singleton.mp ht
    rw [h]
    rfl
  | var =>
    have h := List.mem_singleton.mp ht
    rw [h]
    rfl
  | add a b ha hb =>
    rcases List.mem_append.mp ht with h | h
    · exact ha _ h
    · exact hb _ h
  | scale c a ha =>
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact ha s hs
  | mul a b ha hb =>
    obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    simp only [Term.mul, List.length_append, ha _ hp, hb _ hq]

private def sumTerms {A : Type*} [AddMonoid A] (f : Term n → A) (l : List (Term n)) : A :=
  (l.map f).sum

private theorem sumTerms_map_mul {A : Type*} [Semiring A] (f : Term n → A)
    (hf : ∀ a b, f (a.mul b) = f a*f b) (a : Term n) (l : List (Term n)) :
    sumTerms f (l.map (a.mul ·)) = f a*sumTerms f l := by
  induction l with
  | nil => simp [sumTerms]
  | cons b l ih =>
    change f (a.mul b)+sumTerms f (l.map (a.mul ·)) = f a*(f b+sumTerms f l)
    rw [hf, ih, mul_add]

private theorem sumTerms_append {A : Type*} [AddMonoid A] (f : Term n → A)
    (p q : List (Term n)) :
    sumTerms f (p++q) = sumTerms f p + sumTerms f q := by
  simp [sumTerms]

private theorem sumTerms_mul {A : Type*} [Semiring A] (f : Term n → A)
    (hf : ∀ a b, f (a.mul b) = f a*f b) (p q : List (Term n)) :
    sumTerms f (p.flatMap fun a => q.map (a.mul ·)) = sumTerms f p*sumTerms f q := by
  induction p with
  | nil => simp [sumTerms]
  | cons a p ih =>
    rw [List.flatMap_cons, sumTerms_append, sumTerms_map_mul f hf, ih]
    simp [sumTerms, add_mul]

private theorem sumTerms_scale {A : Type*} [Semiring A] (f : Term n → A) (c : ℤ) (y : A)
    (hf : ∀ a, f (a.scale c) = y*f a) (p : List (Term n)) :
    sumTerms f (p.map (Term.scale c)) = y*sumTerms f p := by
  induction p with
  | nil => simp [sumTerms]
  | cons a p ih =>
    change f (a.scale c)+sumTerms f (p.map (Term.scale c)) = y*(f a+sumTerms f p)
    rw [hf, ih, mul_add]

private def termValue (x : Fin n → R) (t : Term n) : R :=
  (t.coefficient : R)*(t.word.map x).prod

private theorem eval_terms (e : Expr n d) (x : Fin n → R) :
    sumTerms (termValue x) (terms e) = e.eval x := by
  induction e with
  | zero => rfl
  | constant | var => simp [terms, sumTerms, termValue, Expr.eval]
  | add a b ha hb => rw [terms, sumTerms_append, ha, hb, Expr.eval]
  | scale c a ha =>
    rw [terms, sumTerms_scale (termValue x) c (c : R), ha, Expr.eval]
    intro t
    simp only [termValue, Term.scale, Int.cast_mul, mul_assoc]
  | mul a b ha hb =>
    rw [terms, sumTerms_mul, ha, hb, Expr.eval]
    intro r s
    simp only [termValue, Term.mul, Int.cast_mul, List.map_append, List.prod_append]
    ring

private def termMass (t : Term n) : ℕ := t.coefficient.natAbs

private theorem mass_terms (e : Expr n d) : sumTerms termMass (terms e) = e.mass := by
  induction e with
  | zero => rfl
  | constant | var => simp [terms, sumTerms, termMass, Expr.mass]
  | add a b ha hb => rw [terms, sumTerms_append, ha, hb, Expr.mass]
  | scale c a ha =>
    rw [terms, sumTerms_scale termMass c c.natAbs, ha, Expr.mass]
    intro t
    exact Int.natAbs_mul _ _
  | mul a b ha hb =>
    rw [terms, sumTerms_mul, ha, hb, Expr.mass]
    intro a b
    exact Int.natAbs_mul _ _

def wordIndex (w : Fin n → ℕ) (l : List (Fin n)) : ℕ := (l.map w).sum

def Separates (w : Fin n → ℕ) (d : ℕ) : Prop :=
  ∀ p q : List (Fin n), p.length=d → q.length=d → wordIndex w p=wordIndex w q → p.Perm q

private noncomputable def poly (w : Fin n → ℕ) (e : Expr n d) : ℤ[X] :=
  sumTerms (fun t => Polynomial.monomial (wordIndex w t.word) t.coefficient) (terms e)

private theorem product_packed (w : Fin n → ℕ) (b : ℤ) (l : List (Fin n)) :
    (l.map (fun i => b^w i)).prod = b^wordIndex w l := by
  induction l with
  | nil => simp [wordIndex]
  | cons i l ih =>
    simp only [wordIndex, List.map_cons, List.sum_cons, List.prod_cons, pow_add] at ih ⊢
    rw [ih]

private theorem eval_poly (w : Fin n → ℕ) (b : ℤ) (e : Expr n d) :
    (poly w e).eval b = e.eval (fun i => b^w i) := by
  rw [← eval_terms]
  simp only [poly, sumTerms, Polynomial.eval_listSum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  change (Polynomial.monomial (wordIndex w t.word) t.coefficient).eval b =
    t.coefficient*(t.word.map (fun i => b^w i)).prod
  rw [Polynomial.eval_monomial, product_packed]

private theorem coeff_poly (w : Fin n → ℕ) (e : Expr n d) (k : ℕ) :
    (poly w e).coeff k =
      sumTerms (fun t => if wordIndex w t.word=k then t.coefficient else 0) (terms e) := by
  rw [← Polynomial.lcoeff_apply k (poly w e)]
  simp only [poly, sumTerms, map_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  change Polynomial.lcoeff ℤ k (Polynomial.monomial (wordIndex w t.word) t.coefficient) = _
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]

private theorem mass_bound (w : Fin n → ℕ) (e : Expr n d) (k : ℕ) :
    |(poly w e).coeff k| ≤ (e.mass : ℤ) := by
  rw [coeff_poly, ← mass_terms e]
  generalize terms e = l
  induction l with
  | nil => simp [sumTerms]
  | cons a p ih =>
    change |(if wordIndex w a.word = k then a.coefficient else 0) +
        sumTerms (fun t => if wordIndex w t.word=k then t.coefficient else 0) p| ≤
      ((termMass a+sumTerms termMass p : ℕ) : ℤ)
    rw [Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    by_cases h : wordIndex w a.word=k
    · rw [if_pos h, termMass, Int.abs_eq_natAbs]
    · simp [h, termMass]

private noncomputable def decoded (w : Fin n → ℕ) (x : Fin n → R) (d k : ℕ) : R :=
  open Classical in
  if h : ∃ p : List (Fin n), p.length=d ∧ wordIndex w p=k then (h.choose.map x).prod else 0

private theorem decoded_index (hs : Separates w d) (x : Fin n → R) (l : List (Fin n))
    (hl : l.length=d) : decoded w x d (wordIndex w l) = (l.map x).prod := by
  classical
  have h : ∃ p : List (Fin n), p.length=d ∧ wordIndex w p=wordIndex w l := ⟨l,hl,rfl⟩
  rw [decoded, dif_pos h]
  exact ((hs h.choose l h.choose_spec.1 hl h.choose_spec.2).map x).prod_eq

private noncomputable def decodeHom (w : Fin n → ℕ) (x : Fin n → R) (d : ℕ)
    (s : Finset ℕ) : ℤ[X] →+ R where
  toFun p := ∑ k ∈ s, (p.coeff k : R)*decoded w x d k
  map_zero' := by simp
  map_add' a b := by simp [Polynomial.coeff_add, Int.cast_add, add_mul, Finset.sum_add_distrib]

private theorem decode_poly (hs : Separates w d) (x : Fin n → R) (e : Expr n d)
    (s : Finset ℕ) (hc : ∀ t ∈ terms e, wordIndex w t.word ∈ s) :
    decodeHom w x d s (poly w e) = e.eval x := by
  rw [← eval_terms]
  simp only [poly, sumTerms, map_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  change (∑ k ∈ s, (((Polynomial.monomial (wordIndex w t.word)) t.coefficient).coeff k : R)*
    decoded w x d k) = termValue x t
  simp [Polynomial.coeff_monomial, apply_ite Int.cast, ite_mul, hc t ht,
    termValue, decoded_index hs x t.word (word_length e t ht)]

def check (w : Fin n → ℕ) (b : ℤ) (p q : Expr n d) : Bool :=
  decide (0 < b) && decide ((p.mass : ℤ)+(q.mass : ℤ) < b) &&
    decide (p.eval (fun i => b^w i) = q.eval (fun i => b^w i))

private theorem poly_eq_of_check (w : Fin n → ℕ) (b : ℤ) (p q : Expr n d)
    (h : check w b p q = true) : poly w p = poly w q := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hb, hm⟩, hv⟩ := h
  apply sub_eq_zero.mp
  exact KroneckerCertificate.polynomial_eq_zero_of_eval_zero _ hb
      (fun k => by
        rw [Polynomial.coeff_sub]
        exact ((abs_sub _ _).trans (add_le_add (mass_bound w p k) (mass_bound w q k))).trans_lt hm)
      (by simpa only [Polynomial.eval_sub, eval_poly] using sub_eq_zero.mpr hv)

theorem eval_eq_of_check (hs : Separates w d) (b : ℤ) (p q : Expr n d)
    (h : check w b p q = true) (x : Fin n → R) : p.eval x = q.eval x := by
  let s := ((terms p ++ terms q).map fun t => wordIndex w t.word).toFinset
  have hs₀ (t : Term n) (ht : t ∈ terms p) : wordIndex w t.word ∈ s :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,List.mem_append_left _ ht,rfl⟩)
  have hs₁ (t : Term n) (ht : t ∈ terms q) : wordIndex w t.word ∈ s :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,List.mem_append_right _ ht,rfl⟩)
  rw [← decode_poly hs x p s hs₀, ← decode_poly hs x q s hs₁, poly_eq_of_check w b p q h]

private def bucket (l : Multiset (Fin n)) (ts : List (Term n)) : ℤ :=
  sumTerms (fun t => if (t.word : Multiset (Fin n)) = l then t.coefficient else 0) ts

private theorem eval_buckets (x : Fin n → R) (s : Finset (Multiset (Fin n))) (ts : List (Term n))
    (hs : ∀ t ∈ ts, (t.word : Multiset (Fin n)) ∈ s) :
    sumTerms (termValue x) ts = ∑ l ∈ s, (bucket l ts : R)*(l.map x).prod := by
  classical
  induction ts with
  | nil => simp [bucket, sumTerms]
  | cons t ts ih =>
    have ht := hs t List.mem_cons_self
    have hrest := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    simp only [bucket, sumTerms, List.map_cons, List.sum_cons, Int.cast_add, add_mul,
      Finset.sum_add_distrib] at hrest ⊢
    rw [← hrest]
    simp [apply_ite Int.cast, ite_mul, ht, termValue]

def SeparatesSubsets {m : ℕ} (w : Fin m → Fin n → ℕ) (d : ℕ) : Prop :=
  ∀ S : Finset (Multiset (Fin n)), (∀ l ∈ S, l.card=d) → S.Nonempty →
    ∃ l ∈ S, ∃ j, ∀ u ∈ S, (u.map (w j)).sum = (l.map (w j)).sum → u=l

private theorem weighted_buckets (f : Multiset (Fin n) → ℤ) (s : Finset (Multiset (Fin n)))
    (ts : List (Term n)) (hs : ∀ t ∈ ts, (t.word : Multiset (Fin n)) ∈ s) :
    sumTerms (fun t => t.coefficient*f t.word) ts = ∑ l ∈ s, bucket l ts*f l := by
  classical
  induction ts with
  | nil => simp [bucket, sumTerms]
  | cons t ts ih =>
    have ht := hs t List.mem_cons_self
    have hrest := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    simp only [bucket, sumTerms, List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib] at hrest ⊢
    rw [← hrest]
    simp [ite_mul, ht]

private theorem coeff_buckets (w : Fin n → ℕ) (e : Expr n d) (k : ℕ) (s : Finset (Multiset (Fin n)))
    (hs : ∀ t ∈ terms e, (t.word : Multiset (Fin n)) ∈ s) :
    (poly w e).coeff k =
      ∑ l ∈ s, bucket l (terms e)*(if (l.map w).sum=k then 1 else 0) := by
  rw [coeff_poly, ← weighted_buckets _ s _ hs]
  apply congrArg (fun f : Term n → ℤ => sumTerms f (terms e))
  funext t
  change (if wordIndex w t.word=k then t.coefficient else 0) =
    t.coefficient*(if wordIndex w t.word=k then 1 else 0)
  by_cases hk : wordIndex w t.word=k <;> simp [hk]

theorem eval_eq_of_subset_checks {m : ℕ} {w : Fin m → Fin n → ℕ}
    (hs : SeparatesSubsets w d) (b : ℤ) (p q : Expr n d)
    (h : ∀ j, check (w j) b p q = true) (x : Fin n → R) : p.eval x = q.eval x := by
  classical
  let s := ((terms p ++ terms q).map fun t => (t.word : Multiset (Fin n))).toFinset
  have hp (t : Term n) (ht : t ∈ terms p) : (t.word : Multiset (Fin n)) ∈ s :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,List.mem_append_left _ ht,rfl⟩)
  have hq (t : Term n) (ht : t ∈ terms q) : (t.word : Multiset (Fin n)) ∈ s :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,List.mem_append_right _ ht,rfl⟩)
  let diff (l : Multiset (Fin n)) := bucket l (terms p)-bucket l (terms q)
  have cz (j : Fin m) (k : ℕ) :
      (∑ l ∈ s, diff l*(if (l.map (w j)).sum=k then 1 else 0)) = 0 := by
    simp only [diff, sub_mul, Finset.sum_sub_distrib, ← coeff_buckets _ _ _ s hp,
      ← coeff_buckets _ _ _ s hq, poly_eq_of_check _ b _ _ (h j), sub_self]
  have eq (l : Multiset (Fin n)) (hl : l ∈ s) : diff l = 0 := by
    by_contra ne
    let bad := s.filter fun u => diff u ≠ 0
    have hd (u : Multiset (Fin n)) (hu : u ∈ bad) : u.card=d := by
      have hm := (Finset.mem_filter.mp hu).1
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact (List.mem_append.mp ht).elim (word_length p t) (word_length q t)
    obtain ⟨v,hv,j,hiso⟩ := hs bad hd ⟨l,Finset.mem_filter.mpr ⟨hl,ne⟩⟩
    have hv' := Finset.mem_filter.mp hv
    have z := cz j (v.map (w j)).sum
    rw [Finset.sum_eq_single v] at z
    · exact hv'.2 (by simpa only [if_true, mul_one] using z)
    · intro u hu hne
      by_cases hb : diff u = 0
      · simp [hb]
      · have hk : (u.map (w j)).sum ≠ (v.map (w j)).sum :=
          fun hkey => hne (hiso u (Finset.mem_filter.mpr ⟨hu,hb⟩) hkey)
        simp [hk]
    · exact fun hn => False.elim (hn hv'.1)
  rw [← eval_terms, ← eval_terms, eval_buckets x s _ hp, eval_buckets x s _ hq]
  apply Finset.sum_congr rfl
  intro l hl
  rw [show bucket l (terms p) = bucket l (terms q) from sub_eq_zero.mp (eq l hl)]

end OMA.MDO4.GalePackedHomogeneous

namespace OMA.MDO4.GalePackedHomogeneous

def quadraticWeight (i : Fin 35) : ℕ := 74*i.val+i.val^2%37

private instance : Fact (Nat.Prime 37) := ⟨by decide⟩

private theorem cast_remainder (n : ℕ) : ((n%37 : ℕ) : ZMod 37) = (n : ZMod 37) := by
  rw [← ZMod.val_natCast 37 n, ZMod.natCast_zmod_val]

private theorem cast_injective (i j : Fin 35)
    (h : (i.val : ZMod 37) = (j.val : ZMod 37)) : i=j := by
  have hi : i.val < 37 := i.isLt.trans (by decide)
  have hj : j.val < 37 := j.isLt.trans (by decide)
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using congrArg ZMod.val h

theorem quadraticWeight_separates : Separates quadraticWeight 2 := by
  intro p q hp hq h
  obtain ⟨i,j,rfl⟩ := List.length_eq_two.mp hp
  obtain ⟨k,l,rfl⟩ := List.length_eq_two.mp hq
  simp only [wordIndex, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, quadraticWeight] at h
  have hsum : i.val+j.val = k.val+l.val := by
    have ha := Nat.mod_lt (i.val^2) (show 0 < 37 by decide)
    have hb := Nat.mod_lt (j.val^2) (show 0 < 37 by decide)
    have hc := Nat.mod_lt (k.val^2) (show 0 < 37 by decide)
    have hd := Nat.mod_lt (l.val^2) (show 0 < 37 by decide)
    omega
  have hres : i.val^2%37+j.val^2%37 = k.val^2%37+l.val^2%37 := by omega
  have hs : (i.val : ZMod 37)+(j.val : ZMod 37) =
      (k.val : ZMod 37)+(l.val : ZMod 37) := by
    simpa only [Nat.cast_add] using congrArg (fun a : ℕ => (a : ZMod 37)) hsum
  have hs₂ : (i.val : ZMod 37)^2+(j.val : ZMod 37)^2 =
      (k.val : ZMod 37)^2+(l.val : ZMod 37)^2 := by
    simpa only [Nat.cast_add, cast_remainder, Nat.cast_pow] using
      congrArg (fun a : ℕ => (a : ZMod 37)) hres
  have h₂ : 2*((i.val : ZMod 37)*(j.val : ZMod 37) -
      (k.val : ZMod 37)*(l.val : ZMod 37)) = 0 := by
    linear_combination ((i.val : ZMod 37)+(j.val : ZMod 37)+
      (k.val : ZMod 37)+(l.val : ZMod 37))*hs-hs₂
  have hprod := sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left (by decide : (2 : ZMod 37) ≠ 0))
  have hroot : ((i.val : ZMod 37)-(k.val : ZMod 37))*
      ((i.val : ZMod 37)-(l.val : ZMod 37)) = 0 := by
    linear_combination (i.val : ZMod 37)*hs-hprod
  rcases mul_eq_zero.mp hroot with hk | hl
  · have hik := cast_injective i k (sub_eq_zero.mp hk)
    have hjl : j=l := Fin.ext (by simpa only [hik, Nat.add_left_cancel_iff] using hsum)
    rw [hik, hjl]
  · have hil := cast_injective i l (sub_eq_zero.mp hl)
    have hjk : j=k := Fin.ext (by simpa only [hil, Nat.add_comm l.val j.val,
      Nat.add_right_cancel_iff] using hsum)
    rw [hil, hjk]
    exact List.Perm.swap _ _ _

end OMA.MDO4.GalePackedHomogeneous

namespace OMA.MDO4.GalePackedHomogeneous

private def sortedWords (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | d+1 =>
    let tail := sortedWords n d
    (List.finRange n).flatMap fun a =>
      (tail.filter fun t => t.all fun i => decide (a ≤ i)).map (a :: ·)

private theorem mem_sortedWords {n d : ℕ} (l : List (Fin n)) (hl : l.length = d)
    (hs : l.Pairwise (· ≤ ·)) : l ∈ sortedWords n d := by
  induction d generalizing l with
  | zero =>
    have hl' := List.length_eq_zero_iff.mp hl
    simp [hl', sortedWords]
  | succ d ih =>
    cases l with
    | nil => simp at hl
    | cons a t =>
      obtain ⟨h₀,h₁⟩ := List.pairwise_cons.mp hs
      have ht := ih t (Nat.succ.inj hl) h₁
      have htest : (t.all fun i => decide (a ≤ i)) = true :=
        List.all_eq_true.mpr fun i hi => decide_eq_true (h₀ i hi)
      exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
        List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht,htest⟩,rfl⟩⟩

private def noCollisions (used : ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks => !used.testBit k && noCollisions (used ||| 2^k) ks

private theorem noCollisions_spec (used : ℕ) (keys : List ℕ)
    (h : noCollisions used keys = true) :
    keys.Nodup ∧ ∀ k ∈ keys, used.testBit k = false := by
  induction keys generalizing used with
  | nil => simp
  | cons k ks ih =>
    have hk : (!used.testBit k) = true ∧ noCollisions (used ||| 2^k) ks = true := by
      simpa only [noCollisions, Bool.and_eq_true] using h
    have hfalse : used.testBit k = false := Bool.eq_false_of_not_eq_true' hk.1
    obtain ⟨hs, hm⟩ := ih _ hk.2
    refine ⟨List.nodup_cons.mpr ⟨?_,hs⟩,?_⟩
    · intro hmem
      have hbit := hm k hmem
      simp only [Nat.testBit_lor, Nat.testBit_two_pow_self, Bool.or_true] at hbit
      contradiction
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hmem
      · exact hfalse
      · have hbit := hm j hmem
        rw [Nat.testBit_lor, Bool.or_eq_false_iff] at hbit
        exact hbit.1

def separatesCheck {n : ℕ} (w : Fin n → ℕ) (d : ℕ) : Bool :=
  noCollisions 0 ((sortedWords n d).map (wordIndex w))

theorem separates_of_check {n : ℕ} (w : Fin n → ℕ) (d : ℕ)
    (h : separatesCheck w d = true) : Separates w d := by
  intro p q hp hq he
  let p' := p.mergeSort (fun a b => decide (a≤b))
  let q' := q.mergeSort (fun a b => decide (a≤b))
  have hp' : p'.Perm p := List.mergeSort_perm p _
  have hq' : q'.Perm q := List.mergeSort_perm q _
  have hmp : p' ∈ sortedWords n d :=
    mem_sortedWords p' (hp'.length_eq.trans hp) (List.pairwise_mergeSort' (·≤·) p)
  have hmq : q' ∈ sortedWords n d :=
    mem_sortedWords q' (hq'.length_eq.trans hq) (List.pairwise_mergeSort' (·≤·) q)
  have he' : wordIndex w p' = wordIndex w q' :=
    (hp'.map w).sum_eq.trans (he.trans (hq'.map w).sum_eq.symm)
  have hkeys := (noCollisions_spec 0 _ h).1
  have h' : p' = q' := List.inj_on_of_nodup_map hkeys hmp hmq he'
  exact hp'.symm.trans (by simpa only [h'] using hq')

def fourierQuarticWeight : Fin 13 → ℕ :=
  open scoped Matrix in
  ![0,1,5,21,55,153,368,856,1424,2603,4967,8194,13663]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem fourierQuarticWeight_separates : Separates fourierQuarticWeight 4 :=
  separates_of_check _ _ (by decide +kernel)

def checkShifted {n d : ℕ} (w : Fin n → ℕ) (bits : ℕ) (p q : Expr n d) : Bool :=
  let point : Fin n → ℤ := fun i => Nat.shiftLeft 1 (bits*w i)
  decide (p.mass+q.mass < 2^bits) && decide (p.eval point = q.eval point)

private theorem check_of_shifted {n d : ℕ} (w : Fin n → ℕ) (bits : ℕ) (p q : Expr n d)
    (h : checkShifted w bits p q = true) : check w ((2 : ℤ)^bits) p q = true := by
  simp only [checkShifted, Bool.and_eq_true, decide_eq_true_eq] at h
  have hpoint : (fun i => (((2 : ℤ)^bits)^w i)) =
      (fun i => ((Nat.shiftLeft 1 (bits*w i) : ℕ) : ℤ)) := by
    funext i
    change ((2 : ℤ)^bits)^w i = ((1 <<< (bits*w i) : ℕ) : ℤ)
    rw [Nat.shiftLeft_eq, one_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, hpoint]
  exact ⟨⟨pow_pos (by decide) _, by exact_mod_cast h.1⟩, h.2⟩

theorem eval_eq_of_shifted_check {n d : ℕ} {R : Type*} [CommRing R]
    {w : Fin n → ℕ} (hs : Separates w d) (bits : ℕ) (p q : Expr n d)
    (h : checkShifted w bits p q = true) (x : Fin n → R) : p.eval x = q.eval x :=
  eval_eq_of_check hs _ _ _ (check_of_shifted _ _ _ _ h) x

theorem eval_eq_of_shifted_subset_checks {m n d : ℕ} {R : Type*} [CommRing R]
    {w : Fin m → Fin n → ℕ} (hs : SeparatesSubsets w d) (bits : ℕ) (p q : Expr n d)
    (h : ∀ j, checkShifted (w j) bits p q = true) (x : Fin n → R) : p.eval x = q.eval x :=
  eval_eq_of_subset_checks hs _ _ _ (fun j => check_of_shifted _ _ _ _ (h j)) x

private def repeatedKeys (seen repeated : ℕ) : List ℕ → ℕ
  | [] => repeated
  | k :: ks => repeatedKeys (seen ||| (1 <<< k))
      (if seen.testBit k then repeated ||| (1 <<< k) else repeated) ks

private theorem clear_key (keys : List ℕ) (seen repeated k : ℕ)
    (h : (repeatedKeys seen repeated keys).testBit k = false) :
    repeated.testBit k = false ∧ keys.count k + (if seen.testBit k then 1 else 0) ≤ 1 := by
  induction keys generalizing seen repeated with
  | nil => cases hs : seen.testBit k <;> simp_all [repeatedKeys]
  | cons a l ih =>
    unfold repeatedKeys at h
    obtain ⟨hb,hn⟩ := ih _ _ h
    by_cases ha : a = k
    · subst a
      cases hs : seen.testBit k <;> simp_all [Nat.shiftLeft_eq]
    · have hz : (1 <<< a : ℕ).testBit k = false := by simp [Nat.shiftLeft_eq, ha]
      cases hs : seen.testBit a <;> simp_all

private theorem unique_preimage {α : Type*} (f : α → ℕ) (l : List α) (a c : α)
    (ha : a ∈ l) (hc : c ∈ l) (he : f c = f a) (hn : (l.map f).count (f a) ≤ 1) : c = a := by
  classical
  by_contra h
  obtain ⟨left,right,rfl⟩ := List.append_of_mem ha
  have hc' : c ∈ left ∨ c ∈ right := by simpa [h] using hc
  simp only [List.map_append, List.map_cons, List.count_append, List.count_cons_self] at hn
  rcases hc' with hm | hm
  · have hp := List.count_pos_iff.mpr (List.mem_map.mpr ⟨c,hm,he⟩ : f a ∈ left.map f)
    omega
  · have hp := List.count_pos_iff.mpr (List.mem_map.mpr ⟨c,hm,he⟩ : f a ∈ right.map f)
    omega

def listRepeated (xs : List ℕ) : ℕ := repeatedKeys 0 0 xs

theorem listRepeated_of_collision {α : Type*} (key : α → ℕ) (xs : List α) {a b : α}
    (ha : a ∈ xs) (hb : b ∈ xs) (hne : b ≠ a) (he : key b = key a) :
    (listRepeated (xs.map key)).testBit (key a) = true := by
  cases hbit : (listRepeated (xs.map key)).testBit (key a) with
  | true => rfl
  | false =>
    have hc := (clear_key _ _ _ _ hbit).2
    exact False.elim (hne (unique_preimage key xs a b ha hb he (by simpa using hc)))

end OMA.MDO4.GalePackedHomogeneous

namespace OMA.MDO4.GaleQuadraticPacked

open scoped BigOperators Matrix

open GaleCubicHeight (heightCoefficient slopes κ)

open GaleIndexedQuartic (termSign termIndices)

open GalePackedHomogeneous (Expr checkShifted eval_eq_of_shifted_check quadraticWeight quadraticWeight_separates)

variable {R : Type*} [CommRing R]

private structure Term where
  coefficient : ℤ
  left : Fin 35
  right : Fin 35

private def formTerms : Fin 5 → List Term :=
  ![
  [⟨4,1,16⟩, ⟨4,1,17⟩, ⟨4,1,32⟩, ⟨4,1,33⟩, ⟨4,2,15⟩, ⟨4,2,18⟩, ⟨4,2,31⟩, ⟨4,2,34⟩,
   ⟨4,3,15⟩, ⟨4,3,18⟩, ⟨4,3,31⟩, ⟨4,3,34⟩, ⟨4,4,16⟩, ⟨4,4,17⟩, ⟨4,4,32⟩, ⟨4,4,33⟩,
   ⟨4,5,16⟩, ⟨4,5,17⟩, ⟨4,5,32⟩, ⟨4,5,33⟩, ⟨4,6,15⟩, ⟨4,6,18⟩, ⟨4,6,31⟩, ⟨4,6,34⟩,
   ⟨4,7,15⟩, ⟨4,7,18⟩, ⟨4,7,31⟩, ⟨4,7,34⟩, ⟨4,8,16⟩, ⟨4,8,17⟩, ⟨4,8,32⟩, ⟨4,8,33⟩,
   ⟨-32,9,19⟩, ⟨-16,9,21⟩, ⟨-32,9,25⟩, ⟨-16,9,27⟩, ⟨32,10,20⟩, ⟨-16,10,21⟩, ⟨32,10,26⟩, ⟨-16,10,27⟩,
   ⟨-16,11,19⟩, ⟨-16,11,20⟩, ⟨-16,11,25⟩, ⟨-16,11,26⟩, ⟨32,19,19⟩, ⟨32,19,21⟩, ⟨-32,20,20⟩, ⟨32,20,21⟩,
   ⟨-32,25,25⟩, ⟨-32,25,27⟩, ⟨32,26,26⟩, ⟨-32,26,27⟩, ⟨32,24,24⟩, ⟨-32,23,23⟩, ⟨-32,30,30⟩, ⟨32,29,29⟩],
  [⟨4,1,16⟩, ⟨4,1,17⟩, ⟨-4,1,32⟩, ⟨-4,1,33⟩, ⟨4,2,15⟩, ⟨4,2,18⟩, ⟨-4,2,31⟩, ⟨-4,2,34⟩,
   ⟨4,3,15⟩, ⟨4,3,18⟩, ⟨-4,3,31⟩, ⟨-4,3,34⟩, ⟨4,4,16⟩, ⟨4,4,17⟩, ⟨-4,4,32⟩, ⟨-4,4,33⟩,
   ⟨-4,5,16⟩, ⟨-4,5,17⟩, ⟨4,5,32⟩, ⟨4,5,33⟩, ⟨-4,6,15⟩, ⟨-4,6,18⟩, ⟨4,6,31⟩, ⟨4,6,34⟩,
   ⟨-4,7,15⟩, ⟨-4,7,18⟩, ⟨4,7,31⟩, ⟨4,7,34⟩, ⟨-4,8,16⟩, ⟨-4,8,17⟩, ⟨4,8,32⟩, ⟨4,8,33⟩,
   ⟨-32,9,9⟩, ⟨-32,9,11⟩, ⟨32,9,19⟩, ⟨16,9,21⟩, ⟨-32,9,25⟩, ⟨-16,9,27⟩, ⟨32,10,10⟩, ⟨-32,10,11⟩,
   ⟨-32,10,20⟩, ⟨16,10,21⟩, ⟨32,10,26⟩, ⟨-16,10,27⟩, ⟨16,11,19⟩, ⟨16,11,20⟩, ⟨-16,11,25⟩, ⟨-16,11,26⟩,
   ⟨-32,14,14⟩, ⟨32,13,13⟩],
  [⟨-4,1,16⟩, ⟨4,1,17⟩, ⟨4,1,32⟩, ⟨-4,1,33⟩, ⟨-4,2,15⟩, ⟨4,2,18⟩, ⟨4,2,31⟩, ⟨-4,2,34⟩,
   ⟨4,3,15⟩, ⟨-4,3,18⟩, ⟨-4,3,31⟩, ⟨4,3,34⟩, ⟨4,4,16⟩, ⟨-4,4,17⟩, ⟨-4,4,32⟩, ⟨4,4,33⟩,
   ⟨-4,5,16⟩, ⟨4,5,17⟩, ⟨4,5,32⟩, ⟨-4,5,33⟩, ⟨-4,6,15⟩, ⟨4,6,18⟩, ⟨4,6,31⟩, ⟨-4,6,34⟩,
   ⟨4,7,15⟩, ⟨-4,7,18⟩, ⟨-4,7,31⟩, ⟨4,7,34⟩, ⟨4,8,16⟩, ⟨-4,8,17⟩, ⟨-4,8,32⟩, ⟨4,8,33⟩,
   ⟨-16,9,21⟩, ⟨-16,9,27⟩, ⟨16,10,21⟩, ⟨16,10,27⟩, ⟨-16,11,19⟩, ⟨16,11,20⟩, ⟨-32,11,21⟩, ⟨-16,11,25⟩,
   ⟨16,11,26⟩, ⟨-32,11,27⟩, ⟨32,19,21⟩, ⟨-32,20,21⟩, ⟨32,21,21⟩, ⟨-32,25,27⟩, ⟨32,26,27⟩, ⟨-32,27,27⟩,
   ⟨32,22,22⟩, ⟨-32,28,28⟩],
  [⟨16,0,0⟩, ⟨4,1,16⟩, ⟨-4,1,17⟩, ⟨4,1,32⟩, ⟨-4,1,33⟩, ⟨4,2,15⟩, ⟨-4,2,18⟩, ⟨4,2,31⟩,
   ⟨-4,2,34⟩, ⟨-4,3,15⟩, ⟨4,3,18⟩, ⟨-4,3,31⟩, ⟨4,3,34⟩, ⟨-4,4,16⟩, ⟨4,4,17⟩, ⟨-4,4,32⟩,
   ⟨4,4,33⟩, ⟨-4,5,16⟩, ⟨4,5,17⟩, ⟨-4,5,32⟩, ⟨4,5,33⟩, ⟨-4,6,15⟩, ⟨4,6,18⟩, ⟨-4,6,31⟩,
   ⟨4,6,34⟩, ⟨4,7,15⟩, ⟨-4,7,18⟩, ⟨4,7,31⟩, ⟨-4,7,34⟩, ⟨4,8,16⟩, ⟨-4,8,17⟩, ⟨4,8,32⟩,
   ⟨-4,8,33⟩, ⟨32,9,11⟩, ⟨-16,9,21⟩, ⟨16,9,27⟩, ⟨-32,10,11⟩, ⟨16,10,21⟩, ⟨-16,10,27⟩, ⟨32,11,11⟩,
   ⟨-16,11,19⟩, ⟨16,11,20⟩, ⟨-32,11,21⟩, ⟨16,11,25⟩, ⟨-16,11,26⟩, ⟨32,11,27⟩, ⟨32,12,12⟩],
  [⟨96,9,21⟩, ⟨-96,9,27⟩, ⟨-96,10,21⟩, ⟨96,10,27⟩, ⟨-96,11,19⟩, ⟨96,11,20⟩, ⟨96,11,25⟩, ⟨-96,11,26⟩]]

def expanded {S : Type*} [Add S] [Sub S] (x : Fin 35 → S) : Fin 35 → S :=
  ![x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9+x 14, x 10+x 13, x 11+x 12, x 11-x 12, x 10-x 13, x 9-x 14, x 15, x 16, x 17, x 18, x 19+x 24, x 20+x 23, x 21+x 22, x 21-x 22, x 20-x 23, x 19-x 24, x 25+x 30, x 26+x 29, x 27+x 28, x 27-x 28, x 26-x 29, x 25-x 30, x 31, x 32, x 33, x 34]

def form (i : Fin 5) (x : Fin 35 → R) : R :=
  ((formTerms i).map fun t => (t.coefficient : R)*(x t.left*x t.right)).sum

def formCode {n d : ℕ} (i : Fin 5) (u : Fin 35 → Expr n d) : Expr n (d+d) :=
  ((formTerms i).map fun t => t.coefficient • ((u t.left).mul (u t.right))).sum

@[simp] theorem formCode_eval {n d : ℕ} (i : Fin 5) (u : Fin 35 → Expr n d) (x : Fin n → R) :
    (formCode i u).eval x = form i (fun j => (u j).eval x) := by
  simp only [formCode, form, Expr.eval_listSum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, Expr.eval_scale, Expr.eval_mul]

def coefficientWeights (a b c d : R) : Fin 5 → R :=
  let l := a+b+c
  ![l^2, l*(a-b-c-2*d), l*(a-b+c+2*d),
     a^2+4*a*b+b^2-c^2+2*c*d+2*d^2, κ a b c d]

private def at2 (u v : Fin 6 → R) : R :=
  let m := fun i j => u i*u j
  let t := fun i j => u i*v j+v i*u j
  let r := fun i j => v i*v j
  (t 0 1-t 2 3-t 4 5)^2 + 2*(m 0 1-m 2 3-m 4 5)*(r 0 1-r 2 3-r 4 5) -
    4*(m 2 3*r 4 5+t 2 3*t 4 5+r 2 3*m 4 5)

private def quadraticCoefficient (u v : Fin 35 → R) : R :=
  ∑ r, (termSign r : R)*at2 (u ∘ termIndices r) (v ∘ termIndices r)

private theorem quadraticCoefficient_eq (u v : Fin 35 → R) :
    heightCoefficient u v 2 = quadraticCoefficient u v := rfl

theorem heightCoefficient_smul (u v : Fin 35 → R) (c : R) :
    heightCoefficient (c • u) v 2 = c^2 * heightCoefficient u v 2 := by
  simp only [quadraticCoefficient_eq, quadraticCoefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [at2, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  ring

private def scaled {n d : ℕ} (c : ℤ) (p : Expr n d) : Expr n d :=
  if c = 0 then 0 else c • p

@[simp] private theorem eval_scaled {n d : ℕ} (c : ℤ) (p : Expr n d) (x : Fin n → R) :
    (scaled c p).eval x = (c : R)*p.eval x := by
  by_cases h : c=0 <;> simp [scaled,h]

private def at2Code (u : Fin 6 → Expr 35 1) (v : Fin 6 → ℤ) : Expr 35 2 :=
  let m := fun i j => (u i).mul (u j)
  let t := fun i j => scaled (v j) (u i) + scaled (v i) (u j)
  let r := fun i j => v i*v j
  let td := t 0 1 - t 2 3 - t 4 5
  td.mul td + scaled (2*(r 0 1-r 2 3-r 4 5)) (m 0 1-m 2 3-m 4 5) -
    (4:ℤ) • (scaled (r 4 5) (m 2 3)+(t 2 3).mul (t 4 5)+scaled (r 2 3) (m 4 5))

private theorem at2Code_eval (u : Fin 6 → Expr 35 1) (v : Fin 6 → ℤ) (x : Fin 35 → R) :
    (at2Code u v).eval x = at2 (fun j => (u j).eval x) (fun j => (v j : R)) := by
  simp only [at2Code, at2, Expr.eval_mul, Expr.eval_add, Expr.eval_sub,
    Expr.eval_scale, eval_scaled, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
  ring

private theorem expanded_eval (u : Fin 35 → Expr 35 1) (x : Fin 35 → R) (j : Fin 35) :
    (expanded u j).eval x = expanded (fun i => (u i).eval x) j := by
  fin_cases j <;> simp [expanded]

private theorem slopes_cast (a b c d : ℤ) (j : Fin 35) :
    ((slopes a b c d j : ℤ) : R) = slopes (a:R) (b:R) (c:R) (d:R) j := by
  fin_cases j <;> simp [slopes]

private theorem weights_cast (a b c d : ℤ) (i : Fin 5) :
    ((coefficientWeights a b c d i : ℤ) : R) = coefficientWeights (a:R) (b:R) (c:R) (d:R) i := by
  fin_cases i <;> simp [coefficientWeights, κ]

private def leftCode (v : Fin 4 → ℤ) : Expr 35 2 :=
  let s := slopes (v 0) (v 1) (v 2) (v 3)
  ((List.finRange 48).map fun r => termSign r •
    at2Code (expanded Expr.var ∘ termIndices r) (s ∘ termIndices r)).sum

private def rightCode (v : Fin 4 → ℤ) : Expr 35 2 :=
  ((List.finRange 5).map fun i => scaled (coefficientWeights (v 0) (v 1) (v 2) (v 3) i)
    (formCode i Expr.var)).sum

private theorem leftCode_eval (v : Fin 4 → ℤ) (x : Fin 35 → R) :
    (leftCode v).eval x =
      heightCoefficient (expanded x) (slopes (v 0 : R) (v 1 : R) (v 2 : R) (v 3 : R)) 2 := by
  simp only [leftCode, Expr.eval_listSum, List.map_map, quadraticCoefficient_eq,
    quadraticCoefficient, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.comp_apply, Expr.eval_scale, at2Code_eval, expanded_eval, Expr.eval_var]
  exact congrArg (fun s : Fin 6 → R => (termSign j : R)*at2 (expanded x ∘ termIndices j) s)
    (funext fun i => slopes_cast (v 0) (v 1) (v 2) (v 3) (termIndices j i))

private theorem rightCode_eval (v : Fin 4 → ℤ) (x : Fin 35 → R) :
    (rightCode v).eval x =
      ∑ i, coefficientWeights (v 0 : R) (v 1 : R) (v 2 : R) (v 3 : R) i*form i x := by
  simp only [rightCode, Expr.eval_listSum, List.map_map,
    ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply, eval_scaled, formCode_eval, Expr.eval_var]
  exact congrArg (fun c : R => c * form i x) (weights_cast (v 0) (v 1) (v 2) (v 3) i)

private abbrev Quad := QuadraticForm ℝ (Fin 4 → ℝ)

private def slopeLinear (j : Fin 35) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  let a : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  let b : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
  let c : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 2
  let d : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 3
  let w₀ := (2:ℝ) • (a+c+d)
  let w₁ := (2:ℝ) • (d-b)
  let w₂ := (-2:ℝ) • (a+b+c)
  let w₃ := (2:ℝ) • (a+b+d)
  let w₄ := (2:ℝ) • (a-c)
  let w₅ := (-2:ℝ) • (b+c+d)
  let w₆ := (2:ℝ) • (b-c)
  let w₇ := (2:ℝ) • (a+b-c-d)
  let w₈ := (2:ℝ) • (a-d)
  ![0,0,0,0,0,0,0,0,0,w₀,w₁,w₂,w₂,w₁,w₀,0,0,0,0,
    w₃,w₄,w₅,w₅,w₄,w₃,w₆,w₇,w₈,w₈,w₇,w₆,0,0,0,0] j

private theorem slopeLinear_apply (j : Fin 35) (v : Fin 4 → ℝ) :
    slopeLinear j v = slopes (v 0) (v 1) (v 2) (v 3) j := by
  fin_cases j <;> rfl

private def termForm (x : Fin 35 → ℝ) (r : Fin 48) : Quad :=
  let label := termIndices r
  let u i := expanded x (label i)
  let v i := slopeLinear (label i)
  let m i j := u i * u j
  let l i j := u i • v j + u j • v i
  let q i j := QuadraticMap.linMulLin (v i) (v j)
  let t := l 0 1 - l 2 3 - l 4 5
  (termSign r : ℝ) • (QuadraticMap.linMulLin t t +
    (2*(m 0 1-m 2 3-m 4 5)) • (q 0 1-q 2 3-q 4 5) -
    (4 : ℝ) • (m 2 3 • q 4 5+QuadraticMap.linMulLin (l 2 3) (l 4 5)+m 4 5 • q 2 3))

private def heightForm (x : Fin 35 → ℝ) : Quad := ∑ r, termForm x r

private theorem heightForm_apply (x : Fin 35 → ℝ) (v : Fin 4 → ℝ) :
    heightForm x v = heightCoefficient (expanded x) (slopes (v 0) (v 1) (v 2) (v 3)) 2 := by
  rw [quadraticCoefficient_eq]
  simp only [heightForm, sum_apply, quadraticCoefficient]
  apply Finset.sum_congr rfl
  intro r _
  simp only [termForm, at2, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_apply, add_apply, sub_apply, smul_eq_mul, QuadraticMap.linMulLin_apply,
    slopeLinear_apply, Function.comp_apply]
  ring

private def weightForm (k : Fin 5) : Quad :=
  let a : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  let b : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
  let c : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 2
  let d : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 3
  let l := a+b+c
  let q := QuadraticMap.linMulLin (R := ℝ)
  ![q l l, q l (a-b-c-(2:ℝ) • d), q l (a-b+c+(2:ℝ) • d),
    q a a + (4:ℝ) • q a b + q b b - q c c + (2:ℝ) • q c d + (2:ℝ) • q d d,
    q a a + q a b + q b b - q c c - q c d - q d d] k

private theorem weightForm_apply (i : Fin 5) (v : Fin 4 → ℝ) :
    weightForm i v = coefficientWeights (v 0) (v 1) (v 2) (v 3) i := by
  fin_cases i <;> simp [weightForm, coefficientWeights, κ, smul_eq_mul,
    QuadraticMap.linMulLin_apply] <;> ring

private def rightForm (x : Fin 35 → ℝ) : Quad := ∑ i, form i x • weightForm i

private theorem rightForm_apply (x : Fin 35 → ℝ) (v : Fin 4 → ℝ) :
    rightForm x v = ∑ i, coefficientWeights (v 0) (v 1) (v 2) (v 3) i*form i x := by
  simp only [rightForm, sum_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [weightForm_apply, smul_eq_mul, mul_comm]

private def point (i j : Fin 4) : Fin 4 → ℤ :=
  fun k => (if i=k then 1 else 0) + (if i≠j ∧ j=k then 1 else 0)

private theorem point_eq (i j : Fin 4) :
    (fun k => (point i j k : ℝ)) =
      (if i=j then (Pi.basisFun ℝ (Fin 4)) i else
        (Pi.basisFun ℝ (Fin 4)) i+(Pi.basisFun ℝ (Fin 4)) j) := by
  funext k
  by_cases h : i=j <;> simp [point,h,Pi.single_apply,eq_comm]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem point_checked (i j : Fin 4) :
    checkShifted quadraticWeight 28 (leftCode (point i j)) (rightCode (point i j)) = true := by
  revert j
  fin_cases i <;> decide +kernel

private noncomputable def basis (i : Fin 4) : Fin 4 → ℝ := (Pi.basisFun ℝ (Fin 4)) i

private def checkedAt (x : Fin 35 → ℝ) (i j : Fin 4) : Prop :=
  let v := if i=j then basis i else basis i+basis j
  heightForm x v = rightForm x v

set_option maxRecDepth 8000 in
private theorem checked (x : Fin 35 → ℝ) (i j : Fin 4) : checkedAt x i j := by
  let v := fun k => (point i j k : ℝ)
  have hv : heightForm x v = rightForm x v := calc
    _ = (leftCode (point i j)).eval x := (heightForm_apply x v).trans (leftCode_eval _ _).symm
    _ = (rightCode (point i j)).eval x :=
      eval_eq_of_shifted_check quadraticWeight_separates _ _ _ (point_checked i j) x
    _ = _ := (rightCode_eval _ _).trans (rightForm_apply x v).symm
  simpa only [v, point_eq, checkedAt, basis] using hv

set_option maxRecDepth 8000 in
private theorem forms_eq (x : Fin 35 → ℝ) : heightForm x = rightForm x := by
  have h : (heightForm x).polarBilin = (rightForm x).polarBilin := by
    apply LinearMap.BilinForm.ext_basis (b := Pi.basisFun ℝ (Fin 4))
    intro i j
    change (heightForm x).polarBilin (basis i) (basis j) =
      (rightForm x).polarBilin (basis i) (basis j)
    have diagonal (k : Fin 4) : heightForm x (basis k) = rightForm x (basis k) := by
      have h := checked x k k
      unfold checkedAt at h
      rw [if_pos rfl] at h
      exact h
    have hi := diagonal i
    by_cases hij : i=j
    · subst j
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hi]
    · have hj := diagonal j
      have hij' := checked x i j
      unfold checkedAt at hij'
      rw [if_neg hij] at hij'
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hi, hj, hij']
  apply QuadraticMap.ext
  intro v
  have h' := congrArg (fun (B : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) => B v v) h
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul] at h'
  linarith only [h']

theorem quadratic_of_expanded (x : Fin 35 → ℝ) (v : Fin 4 → ℝ) :
    heightCoefficient (expanded x) (slopes (v 0) (v 1) (v 2) (v 3)) 2 =
      ∑ i, coefficientWeights (v 0) (v 1) (v 2) (v 3) i*form i x := by
  rw [← heightForm_apply, ← rightForm_apply, forms_eq]

end OMA.MDO4.GaleQuadraticPacked

namespace OMA.MDO4.GaleFourierChart

open scoped BigOperators Matrix

def basisData : Fin 14 → Fin 13 → ℤ :=
![
  ![1,0,0,0,1,0,0,0,1,0,0,0,1],
  ![0,0,-1,-1,0,0,1,0,1,0,1,0,0],
  ![0,0,0,1,0,1,0,1,0,0,0,0,1],
  ![0,1,0,0,0,1,0,0,0,1,1,0,0],
  ![-1,-1,0,0,0,0,1,1,0,0,0,1,0],
  ![0,0,-1,-1,0,0,-1,0,1,0,-1,0,0],
  ![1,0,0,0,-1,0,0,0,1,0,0,0,-1],
  ![-1,-1,0,0,0,0,-1,1,0,0,0,-1,0],
  ![0,0,1,0,-1,0,0,0,0,1,0,-1,0],
  ![0,0,0,1,0,-1,0,1,0,0,0,0,-1],
  ![0,1,0,0,0,1,0,0,0,-1,-1,0,0],
  ![0,0,0,1,0,1,0,-1,0,0,0,0,-1],
  ![1,0,0,0,1,0,0,0,-1,0,0,0,-1],
  ![0,0,1,0,-1,0,0,0,0,-1,0,1,0]]

def chart {R : Type*} [CommRing R] (u : Fin 13 → R) (i : Fin 14) : R :=
  ∑ j, (basisData i j : R)*u j

private def augmented : Matrix (Fin 14) (Fin 14) ℤ :=
  Matrix.of fun i => Fin.cons 1 (basisData i)

def reverseTimesTwelve : Matrix (Fin 14) (Fin 14) ℤ :=
  Matrix.of ![
  ![0,3,2,-1,-1,3,-4,-1,3,2,-1,2,2,3],
  ![0,0,4,-2,-2,0,4,-2,0,-2,-2,-2,4,0],
  ![0,0,-2,4,-2,0,-2,-2,0,4,4,-2,-2,0],
  ![6,-6,-8,4,4,-6,4,4,0,-2,4,-2,-2,0],
  ![0,0,4,-2,-2,0,-2,-2,0,4,-2,4,-2,0],
  ![6,-3,-6,3,3,-3,0,3,-3,0,3,0,0,-3],
  ![0,-3,0,3,3,-3,6,3,-3,-6,3,0,0,-3],
  ![0,3,0,-3,3,-3,0,-3,3,0,3,0,0,-3],
  ![0,-3,0,3,3,-3,6,3,-3,0,3,-6,0,-3],
  ![6,-3,-6,3,3,-3,6,3,-3,0,3,0,-6,-3],
  ![0,-3,0,3,3,3,0,-3,3,0,-3,0,0,-3],
  ![0,3,0,3,-3,-3,0,3,-3,0,-3,0,0,3],
  ![0,-3,0,3,3,3,0,-3,-3,0,-3,0,0,3],
  ![0,3,6,-3,-3,3,-6,-3,3,0,-3,0,0,3]]

set_option maxHeartbeats 12000000 in
private theorem product_entry (i j : Fin 14) :
    ((List.finRange 14).map fun k => augmented i k*reverseTimesTwelve k j).sum =
      12*(if i=j then 1 else 0) := by
  revert i j
  decide +kernel

private theorem product_integer : augmented * reverseTimesTwelve =
    (12 : ℤ) • (1 : Matrix (Fin 14) (Fin 14) ℤ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  simpa only [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange] using
    product_entry i j

variable {R : Type*} [CommRing R]

private theorem product_cast :
    augmented.map (Int.castRingHom R) * reverseTimesTwelve.map (Int.castRingHom R) =
      (12 : R) • (1 : Matrix (Fin 14) (Fin 14) R) := by
  rw [← Matrix.map_mul, product_integer]
  ext i j
  by_cases h : i = j <;> simp [Matrix.map_apply, Matrix.ofNat_apply, h]

private theorem forward_chart (x : Fin 14 → R) (i : Fin 14) :
    (augmented.map (Int.castRingHom R) *ᵥ x) i = x 0 + chart (x ∘ Fin.succ) i := by
  simp only [augmented, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, chart,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Int.coe_castRingHom, Int.cast_one, one_mul,
    Function.comp_apply]

private def inverseCoordinates (g : Fin 14 → R) : Fin 14 → R :=
  reverseTimesTwelve.map (Int.castRingHom R) *ᵥ g

def constantTimesTwelve (g : Fin 14 → R) : R := inverseCoordinates g 0

def parametersTimesTwelve (g : Fin 14 → R) (j : Fin 13) : R := inverseCoordinates g j.succ

theorem parametersTimesTwelve_apply (g : Fin 14 → R) (j : Fin 13) :
    parametersTimesTwelve g j = ∑ i, (reverseTimesTwelve j.succ i : R) * g i := rfl

theorem recover_timesTwelve (g : Fin 14 → R) (i : Fin 14) :
    12 * g i = constantTimesTwelve g + chart (parametersTimesTwelve g) i := by
  have h : augmented.map (Int.castRingHom R) *ᵥ inverseCoordinates g = (12 : R) • g := by
    rw [inverseCoordinates, Matrix.mulVec_mulVec, product_cast, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact (congrFun h i).symm.trans (forward_chart (inverseCoordinates g) i)

theorem chart_smul (s : R) (u : Fin 13 → R) : chart (s • u) = s • chart u := by
  funext i
  simp only [chart, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem decompose (g : Fin 14 → ℝ) (i : Fin 14) :
    g i = constantTimesTwelve g / 12 + chart ((1/12 : ℝ) • parametersTimesTwelve g) i := by
  rw [chart_smul, Pi.smul_apply, smul_eq_mul]
  linarith only [recover_timesTwelve g i]

end OMA.MDO4.GaleFourierChart

namespace OMA.MDO4.GaleFourierChart

open scoped BigOperators Matrix

open GaleIndexedQuartic (cells rectangleValues indexedQuartic)

open GaleMatchingCoordinates (linear extend)

open GaleCubicHeight (slopes heightCoefficient)

private def active (j : Fin 35) : Bool :=
  (9 ≤ j.val && j.val ≤ 14) || (19 ≤ j.val && j.val ≤ 30)

private def heightUnit (m : Fin 105) : ℤ := ((List.finRange 14).map fun i => linear m i).sum

private theorem heightUnit_eq (m : Fin 105) : heightUnit m = ∑ i, linear m i := by
  simp only [heightUnit, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
private theorem heightCells (j : Fin 35) (i : Fin 4) :
    heightUnit (cells j i) = if active j && i.val == 3 then 1 else 0 := by
  revert i
  fin_cases j <;> decide +kernel

variable {R : Type*} [CommRing R]

private theorem extend_shift (g : Fin 14 → R) (t : R) (m : Fin 105) :
    extend (fun i => t-g i) m = t*(heightUnit m : R)-extend g m := by
  rw [heightUnit_eq]
  simp only [extend, Int.cast_sum, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def actualSlope (g : Fin 14 → R) (j : Fin 35) : R :=
  if active j then extend g (cells j 0) else 0

theorem rectangle_affine (g : Fin 14 → R) (t : R) (j : Fin 35) :
    rectangleValues (fun i => t-g i) j = rectangleValues g j+t*actualSlope g j := by
  simp only [rectangleValues, extend_shift, heightCells, Fin.val_zero, Fin.val_one,
    actualSlope]
  cases active j
  · simp
  · simp
    ring

private def slopeCoeff (j : Fin 35) (i : Fin 13) : ℤ :=
  if active j then ((List.finRange 14).map fun k => linear (cells j 0) k*basisData k i).sum else 0

private def unit (i j : Fin 13) : ℤ := if i.val=j.val then 1 else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 28000000 in
private theorem slopeCoeff_eq (j : Fin 35) (i : Fin 13) :
    slopeCoeff j i = slopes (unit i 0) (unit i 1) (unit i 2) (unit i 3) j := by
  revert i
  fin_cases j <;> decide +kernel

private theorem slopeCoeff_sum (j : Fin 35) (u : Fin 13 → R) :
    actualSlope (chart u) j = ∑ i, (slopeCoeff j i : R)*u i := by
  by_cases hj : active j
  · simp only [actualSlope, slopeCoeff, if_pos hj, extend, chart, Finset.mul_sum,
      ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Int.cast_sum, Finset.sum_mul, Int.cast_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [actualSlope, slopeCoeff, hj]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem actualSlope_chart (u : Fin 13 → R) (j : Fin 35) :
    actualSlope (chart u) j = slopes (u 0) (u 1) (u 2) (u 3) j := by
  rw [slopeCoeff_sum]
  simp only [slopeCoeff_eq]
  fin_cases j <;>
    norm_num [slopes, unit, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ] <;>
    ring!

theorem matching_of_chart (u : Fin 13 → R) :
    extend (chart u) 2 = -2*(u 0+u 1+u 2) := by
  have h := actualSlope_chart u 11
  change extend (chart u) 2 = -2*(u 0+u 1+u 2) at h
  exact h

theorem rectangle_of_chart (u : Fin 13 → R) (t : R) (j : Fin 35) :
    rectangleValues (fun i => t-chart u i) j =
      rectangleValues (chart u) j+t*slopes (u 0) (u 1) (u 2) (u 3) j := by
  rw [rectangle_affine, actualSlope_chart]

theorem indexedQuartic_of_chart (u : Fin 13 → R) (t : R) :
    let v := slopes (u 0) (u 1) (u 2) (u 3)
    let r := rectangleValues (chart u)
    let coeff := heightCoefficient r v
    indexedQuartic (fun i => t-chart u i) =
      coeff 0+t*coeff 1+t^2*coeff 2+
      t^3*(64*(u 0+u 1+u 2)*GaleCubicHeight.κ (u 0) (u 1) (u 2) (u 3)*GaleCubicHeight.addConst r) := by
  dsimp only
  rw [GaleCubicHeight.indexedQuartic_affine _ _ _ t (rectangle_of_chart u t),
    GaleCubicHeight.heightCoefficient_three, GaleCubicHeight.cubic_from_slopes,
    GaleCubicHeight.heightCoefficient_four, GaleCubicHeight.fourth_from_slopes, mul_zero, add_zero]

end OMA.MDO4.GaleFourierChart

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

namespace OMA.MDO4.GaleFourierChart

open scoped BigOperators Matrix

open GaleIndexedQuartic (cells rectangleValues)

open GaleMatchingCoordinates (linear extend)

open GaleCubicHeight (addConst)

private def extensionCodes : Fin 105 → ℕ := ![
  0x124924ca48b, 0x126524922d2, 0x1265245a2d9, 0xa4d24cb44b, 0xa4924d348a, 0x1245249a4d1, 0xa4d2493452, 0xa492493492,
  0x124524924d2, 0xa2d24d364a, 0xa2d24cb64b, 0x1249248a493, 0x122924d268a, 0x12292492692, 0x1249245249a, 0x1249a2914d2,
  0x13452299319, 0x1344a49a2d9, 0xa4d24ca492, 0xa4924d2492, 0x1245249a492, 0xa4ca6cb452, 0xa48a4d3492, 0x1245229a4d2,
  0x94d26cb60b, 0x94d24cb64b, 0x124922924d2, 0x1149a49264b, 0x1149249364b, 0x1248a493492, 0x1249a2594d9, 0x132922994d9,
  0x1328a4d2492, 0xa4d2492492, 0xa2d24d2492, 0x122924d2492, 0xa4ca6cb44b, 0xa2c970b64b, 0x122914d2692, 0x94d26cb44b,
  0x94d16cb64b, 0x12491492692, 0x1149a492492, 0x114916cb64b, 0x124896cb64b, 0x124924914d9, 0x1249249149a, 0x12492492453,
  0x124924914d2, 0x124924912da, 0x1249249229a, 0x1249249248b, 0x12492492493, 0x1249249249a, 0x124924922d2, 0x124924924d2,
  0x12492492692, 0x124924922d9, 0x12492493492, 0x1249249364b, 0x1248a6ca492, 0x1248a4d2492, 0x1249229a492, 0x1248a692492,
  0x124896d2492, 0x124914d2492, 0x1249245a492, 0x1249249a492, 0x124924d2492, 0x12491692492, 0x12492692492, 0x12493492492,
  0x124916ca492, 0x1249a492492, 0x1249b25a492, 0x1169268a453, 0x11692492492, 0x1249229a4d1, 0x114d268a453, 0x114d16ca64b,
  0x124914d268a, 0x122d2492492, 0x124d2492492, 0x12692492492, 0x122d16ca64b, 0x124d268a453, 0x1269345229a, 0x124916ca64b,
  0x13492492492, 0x1349325a2d9, 0x1169a452453, 0x1169249344b, 0x1248a4d348a, 0x114da48a453, 0x114d16cb60b, 0x124896d364a,
  0x122d24ca492, 0x1a492492492, 0x1a65245a492, 0x122d16ca652, 0x1a49a45149a, 0x1a65b2192da, 0x12491692652, 0x1b4524594d9,
  0x1b453259319
]

private def cellsTable : Fin 35 → Fin 4 → Fin 105 :=
![
  ![0,1,15,16],
  ![3,4,18,19],
  ![6,7,21,22],
  ![9,10,24,25],
  ![12,13,27,28],
  ![6,9,33,34],
  ![3,10,36,37],
  ![4,7,39,40],
  ![5,8,42,43],
  ![0,11,51,52],
  ![1,8,54,55],
  ![2,7,57,58],
  ![2,5,69,70],
  ![1,4,72,73],
  ![0,3,87,88],
  ![21,24,36,39],
  ![18,25,33,40],
  ![19,22,34,37],
  ![20,23,35,38],
  ![15,26,48,55],
  ![16,23,49,52],
  ![17,22,50,53],
  ![17,20,64,67],
  ![16,19,65,68],
  ![15,18,80,83],
  ![30,41,45,56],
  ![31,38,46,53],
  ![32,37,47,52],
  ![32,35,61,68],
  ![31,34,62,67],
  ![30,33,77,82],
  ![47,50,62,65],
  ![46,49,61,64],
  ![45,48,76,79],
  ![60,63,75,78]]

private theorem extensionCode_eq (i : Fin 105) (j : Fin 14) :
    linear i j = (((extensionCodes i / 2^(3*j.val)) % 8 : ℕ) : ℤ) - 2 := by
  rw [← Nat.shiftRight_eq_div_pow]
  rfl

private theorem cellsTable_eq (i : Fin 35) (j : Fin 4) :
    cells i j = cellsTable i j := by
  revert i j
  decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 20000000 in
theorem weighted_rectangles {R : Type*} [CommRing R] (g : Fin 14 → R) :
    2 * addConst (rectangleValues g) = 3 * SpectralCubic.quadratic g := by
  simp only [addConst, rectangleValues, GaleCubicHeight.weight, extend, cellsTable_eq, cellsTable,
    extensionCode_eq, extensionCodes, SpectralCubic.quadratic, SpectralCubic.polar,
    SpectralCubic.ones, SpectralMatching.hessian, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_sub,
    Fin.val_succ, Fin.val_zero, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]
  norm_num
  ring!

theorem indexedQuartic_cubic (u : Fin 13 → ℝ) (t : ℝ) :
    let g := chart u
    let v := GaleCubicHeight.slopes (u 0) (u 1) (u 2) (u 3)
    let coeff := GaleCubicHeight.heightCoefficient (rectangleValues g) v
    let ell := extend g 2
    let k := SpectralCubic.quadratic g / 2
    GaleIndexedQuartic.indexedQuartic (fun i => t-g i) =
      coeff 0+t*coeff 1+t^2*coeff 2+t^3*(-24*ell*k^2) := by
  dsimp only
  let q := GaleCubicHeight.κ (u 0) (u 1) (u 2) (u 3)
  have hk : SpectralCubic.quadratic (chart u) = 8*q := quadratic_of_chart u
  have hw := weighted_rectangles (chart u)
  rw [hk] at hw
  have hw' : addConst (rectangleValues (chart u)) = 12*q := by linarith only [hw]
  rw [indexedQuartic_of_chart, matching_of_chart, hk, hw']
  ring

end OMA.MDO4.GaleFourierChart

namespace OMA.MDO4.GaleFourierChart

open scoped BigOperators Matrix

open GaleCubicHeight (heightCoefficient slopes κ)

open GaleIndexedQuartic (cells rectangleValues)

open GaleMatchingCoordinates (linear extend)

open GalePackedHomogeneous (Expr checkShifted eval_eq_of_shifted_check fourierQuarticWeight fourierQuarticWeight_separates)

open GaleQuadraticPacked (expanded form formCode formCode_eval coefficientWeights)

variable {R : Type*} [CommRing R]

private def splitDoubled {S : Type*} [Add S] [Sub S] (x : Fin 35 → S) : Fin 35 → S :=
  ![x 0+x 0, x 1+x 1, x 2+x 2, x 3+x 3, x 4+x 4, x 5+x 5, x 6+x 6, x 7+x 7, x 8+x 8, x 9+x 14, x 10+x 13, x 11+x 12, x 11-x 12, x 10-x 13, x 9-x 14, x 15+x 15, x 16+x 16, x 17+x 17, x 18+x 18, x 19+x 24, x 20+x 23, x 21+x 22, x 21-x 22, x 20-x 23, x 19-x 24, x 25+x 30, x 26+x 29, x 27+x 28, x 27-x 28, x 26-x 29, x 25-x 30, x 31+x 31, x 32+x 32, x 33+x 33, x 34+x 34]

private theorem expanded_splitDoubled (x : Fin 35 → R) :
    expanded (splitDoubled x) = (2:R) • x := by
  funext i
  fin_cases i <;> simp [expanded, splitDoubled, smul_eq_mul] <;> ring

private def matchingCoefficient (m : Fin 105) (j : Fin 13) : ℤ :=
  ((List.finRange 14).map fun i => linear m i * basisData i j).sum

private def linearTerm (j : Fin 13) (c : ℤ) : Expr 13 1 :=
  if c = 0 then 0 else c • Expr.var j

@[simp] private theorem linearTerm_eval (j : Fin 13) (c : ℤ) (u : Fin 13 → R) :
    (linearTerm j c).eval u = (c : R) * u j := by
  by_cases h : c = 0 <;> simp [linearTerm, h]

private def matchingCode (m : Fin 105) : Expr 13 1 :=
  ((List.finRange 13).map fun j => linearTerm j (matchingCoefficient m j)).sum

private theorem matchingCode_eval (m : Fin 105) (u : Fin 13 → R) :
    (matchingCode m).eval u = extend (chart u) m := by
  simp only [matchingCode, extend, chart, Expr.eval_listSum, List.map_map, Function.comp_apply,
    linearTerm_eval, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange,
    Finset.mul_sum, matchingCoefficient, Int.cast_sum, Finset.sum_mul, Int.cast_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

private def rectangleCode (j : Fin 35) : Expr 13 2 :=
  let e i := matchingCode (cells j i)
  (e 1).mul (e 2) - (e 0).mul (e 3)

private theorem rectangleCode_eval (j : Fin 35) (u : Fin 13 → R) :
    (rectangleCode j).eval u = rectangleValues (chart u) j := by
  simp only [rectangleCode, rectangleValues, Expr.eval_sub, Expr.eval_mul, matchingCode_eval]

private theorem splitCode_eval (u : Fin 13 → R) (j : Fin 35) :
    (splitDoubled rectangleCode j).eval u = splitDoubled (rectangleValues (chart u)) j := by
  fin_cases j <;> simp [splitDoubled, rectangleCode_eval]

private structure FormTerm where
  coefficient : ℤ
  left : Fin 13
  right : Fin 13

private def formData : Fin 5 → List FormTerm :=
  ![
  [⟨1,0,0⟩, ⟨1,1,1⟩, ⟨1,2,2⟩, ⟨-2,3,3⟩, ⟨-1,4,4⟩, ⟨2,5,5⟩, ⟨-1,6,6⟩, ⟨-1,7,7⟩, ⟨2,8,8⟩, ⟨-1,9,9⟩, ⟨2,10,10⟩, ⟨-4,11,11⟩, ⟨2,12,12⟩, ⟨4,0,1⟩, ⟨-2,2,3⟩],
  [⟨1,0,0⟩, ⟨-1,1,1⟩, ⟨-1,2,2⟩, ⟨-1,4,4⟩, ⟨1,6,6⟩, ⟨-1,7,7⟩, ⟨1,9,9⟩, ⟨2,10,10⟩, ⟨-2,12,12⟩, ⟨-2,2,3⟩],
  [⟨1,0,0⟩, ⟨-1,1,1⟩, ⟨1,2,2⟩, ⟨-1,4,4⟩, ⟨2,5,5⟩, ⟨-1,6,6⟩, ⟨1,7,7⟩, ⟨-2,8,8⟩, ⟨1,9,9⟩, ⟨2,2,3⟩],
  [⟨3,0,0⟩, ⟨3,1,1⟩, ⟨-3,2,2⟩, ⟨-2,3,3⟩, ⟨1,4,4⟩, ⟨-1,6,6⟩, ⟨-1,7,7⟩, ⟨1,9,9⟩, ⟨4,0,1⟩, ⟨-2,2,3⟩],
  [⟨1,0,0⟩, ⟨1,1,1⟩, ⟨-1,2,2⟩, ⟨2,3,3⟩, ⟨3,4,4⟩, ⟨-3,6,6⟩, ⟨-3,7,7⟩, ⟨3,9,9⟩, ⟨4,0,1⟩, ⟨2,2,3⟩]]

private def targetForm (i : Fin 5) (u : Fin 13 → R) : R :=
  ((formData i).map fun t => (t.coefficient : R) * (u t.left*u t.right)).sum

private def targetFormCode (i : Fin 5) : Expr 13 2 :=
  ((formData i).map fun t => t.coefficient • ((Expr.var t.left).mul (.var t.right))).sum

private theorem targetFormCode_eval (i : Fin 5) (u : Fin 13 → R) :
    (targetFormCode i).eval u = targetForm i u := by
  simp only [targetFormCode, targetForm, Expr.eval_listSum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, Expr.eval_scale, Expr.eval_mul, Expr.eval_var]

private def kappaCode : Expr 13 2 :=
  let f : Fin 13 → Expr 13 1 := Expr.var
  (f 0).mul (f 0)+(f 0).mul (f 1)+(f 1).mul (f 1)-
    (f 2).mul (f 2)-(f 2).mul (f 3)-(f 3).mul (f 3)

private theorem kappaCode_eval (u : Fin 13 → R) :
    kappaCode.eval u = κ (u 0) (u 1) (u 2) (u 3) := by
  simp only [kappaCode, κ, Expr.eval_add, Expr.eval_sub, Expr.eval_mul, Expr.eval_var, pow_two]

private def targetScale (i : Fin 5) : ℤ := ![384,-384,-384,384,768] i

private def leftCode (i : Fin 5) : Expr 13 4 := formCode i (splitDoubled rectangleCode)

private def rightCode (i : Fin 5) : Expr 13 4 :=
  targetScale i • kappaCode.mul (targetFormCode i)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 48000000 in
private theorem checked_chart (i : Fin 5) :
    checkShifted fourierQuarticWeight 25 (leftCode i) (rightCode i) = true := by
  fin_cases i <;> decide +kernel

private theorem form_of_chart (i : Fin 5) (u : Fin 13 → R) :
    form i (splitDoubled (rectangleValues (chart u))) =
      (targetScale i : R)*(κ (u 0) (u 1) (u 2) (u 3)*targetForm i u) := by
  have h := eval_eq_of_shifted_check fourierQuarticWeight_separates _ _ _ (checked_chart i) u
  simpa only [leftCode, rightCode, formCode_eval, splitCode_eval, Expr.eval_scale,
    Expr.eval_mul, targetFormCode_eval, kappaCode_eval] using h

def S (u : Fin 13 → R) : R :=
  κ (u 0) (u 1) (u 2) (u 3) + 3*(u 0*u 1+u 3*(u 2+u 3)) +
    u 4^2-u 6^2-u 7^2+u 9^2

def T (u : Fin 13 → R) : R :=
  let a := u 0
  let b := u 1
  let c := u 2
  let d := u 3
  3*((a+b)*a*b-c*d*(c+d)) + (a-c)*u 4^2 + (b-d)*u 5^2 +
    (-a-b+c+d)*u 6^2 + (-a-b-d)*u 7^2 + (a+c+d)*u 8^2 +
    (b-c)*u 9^2 + (b+c+d)*u 10^2 + (-a-b-c)*u 11^2 + (a-d)*u 12^2

private theorem combine_forms (u : Fin 13 → ℝ) :
    (∑ i, coefficientWeights (u 0) (u 1) (u 2) (u 3) i *
      ((targetScale i : ℝ)*(κ (u 0) (u 1) (u 2) (u 3)*targetForm i u))) =
      let k := 4*κ (u 0) (u 1) (u 2) (u 3)
      let ell := -2*(u 0+u 1+u 2)
      4*(k*(24*k*S u-48*ell*T u)) := by
  simp only [coefficientWeights, targetScale, κ, targetForm, S, T, Fin.sum_univ_succ,
    Fin.sum_univ_zero, formData, Matrix.cons_val_succ, Matrix.cons_val_zero,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  ring!

theorem heightCoefficient_two (u : Fin 13 → ℝ) :
    let g := chart u
    let k := SpectralCubic.quadratic g / 2
    let ell := extend g 2
    heightCoefficient (rectangleValues g) (slopes (u 0) (u 1) (u 2) (u 3)) 2 =
      k*(24*k*S u-48*ell*T u) := by
  let v : Fin 4 → ℝ := ![u 0,u 1,u 2,u 3]
  have h := GaleQuadraticPacked.quadratic_of_expanded (splitDoubled (rectangleValues (chart u))) v
  rw [expanded_splitDoubled, GaleQuadraticPacked.heightCoefficient_smul] at h
  simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, form_of_chart] at h
  rw [combine_forms] at h
  dsimp only
  rw [matching_of_chart, quadratic_of_chart]
  have hk : (8*(u 0^2+u 0*u 1+u 1^2-u 2^2-u 2*u 3-u 3^2):ℝ)/2 =
      4*κ (u 0) (u 1) (u 2) (u 3) := by simp only [κ]; ring
  rw [hk]
  linarith only [h]

end OMA.MDO4.GaleFourierChart

namespace OMA.MDO4.GaleSpectralQuartic

open Matrix SpectralCubic

open PairedMatchingDiscriminant (Four pairedDiscriminant)

open GaleScoreRectangle (scoreRectangle)

open GaleVolumeQuartic (quartic)

theorem quartic_congr_cover (t u : Four (Fin 8) → Four (Fin 8) → ℝ)
    (h : ∀ I J, Function.Surjective (Fin.append I J) → t I J = u I J) :
    quartic t = quartic u := by
  unfold quartic
  congr 1
  funext a b c d
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp (disch := decide +kernel) only [pairedDiscriminant, h]

noncomputable def scoreQuartic (x : Fin 14 → ℝ) : ℝ := quartic (scoreRectangle x)

theorem scoreQuartic_zero (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2) :
    scoreQuartic (fun i => (coordinates A i).re) = 0 := by
  obtain ⟨P,hP⟩ := GaleScoreRectangle.exists_score_rectangles A hA rfl
  exact (quartic_congr_cover _ _ hP).trans (GaleVolumeQuartic.quartic_rectangle_zero P)

end OMA.MDO4.GaleSpectralQuartic

namespace OMA.MDO4.GaleIndexedGap

open scoped BigOperators

open Matrix SpectralCubic

open GaleIndexedQuartic (indexedQuartic indexedQuartic_eq_quartic)

theorem zero_on_scores (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2) :
    indexedQuartic (fun i => (coordinates A i).re) = 0 :=
  (indexedQuartic_eq_quartic _).trans (GaleSpectralQuartic.scoreQuartic_zero A hA)

theorem exists_normalized (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2)
    (M μ : ℝ) (hμ : μ ≠ 0) (g : Fin 14 → ℝ)
    (hg : ∀ j, M - (coordinates A j).re = μ*g j) :
    ∃ B : Matrix (Fin 4) (Fin 4) ℂ, B.rank ≤ 2 ∧
      (fun i => (coordinates B i).re) = (M/μ) • ones - g := by
  let B : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.diagonal (fun i : Fin 4 => if i = 0 then (↑(μ⁻¹) : ℂ) else 1) * A
  refine ⟨B, (Matrix.rank_mul_le_right _ _).trans hA, ?_⟩
  funext j
  have he : coordinates B j = (↑(μ⁻¹) : ℂ) * coordinates A j := by
    simp [B, coordinates, products, Matrix.diagonal_mul, Fin.prod_univ_four, mul_assoc]
  simp only [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one]
  field_simp [hμ]
  linarith only [hg j, mul_comm (g j) μ]

end OMA.MDO4.GaleIndexedGap

namespace OMA.MDO4.GaleHeightNumerator

open scoped BigOperators Matrix

open GaleCubicHeight (heightCoefficient κ slopes)

open GaleFourierChart (chart basisData constantTimesTwelve parametersTimesTwelve S T)

open GaleIndexedQuartic (indexedQuartic rectangleValues cells termSign termIndices)

open GaleMatchingCoordinates (extend linear)

open SpectralCubic (coordinates cubic ones quadratic)

variable {R : Type*} [CommRing R]

def halfQuadratic (u : Fin 13 → R) : R := 4 * κ (u 0) (u 1) (u 2) (u 3)

def matchingFactor (u : Fin 13 → R) : R := -2 * (u 0+u 1+u 2)

def height (u : Fin 13 → R) : R :=
  4*(u 4*(u 8*u 12-u 9*u 11)-u 5*(u 7*u 12-u 9*u 10)+u 6*(u 7*u 11-u 8*u 10))+
    4*((u 0+u 1)*u 0*u 1-u 2*u 3*(u 2+u 3))-2*T u

theorem quadratic_eq (u : Fin 13 → R) : quadratic (chart u) = 2*halfQuadratic u := by
  rw [GaleFourierChart.quadratic_of_chart]
  simp only [halfQuadratic, κ]
  ring

theorem matching_eq (u : Fin 13 → R) : extend (chart u) 2 = matchingFactor u :=
  GaleFourierChart.matching_of_chart u

private def cubicTerms (x : Fin 14 → R) : R :=
  -x 0^2*x 6+x 0*x 1*x 5+x 0*x 1*x 6+2*x 0*x 2*x 6-x 0*x 3*x 6
  -x 0*x 4*x 6+x 0*x 5*x 6-x 0*x 6^2-x 0*x 6*x 7+x 0*x 6*x 8
  -x 0*x 6*x 10+x 0*x 6*x 12+x 0*x 6*x 13-x 0*x 8*x 13-x 1^2*x 5
  -x 1*x 2*x 5-x 1*x 2*x 6+x 1*x 3*x 5+x 1*x 4*x 5-x 1*x 5^2
  +x 1*x 5*x 6+x 1*x 5*x 7-x 1*x 5*x 8+x 1*x 5*x 10-x 1*x 5*x 12
  -x 1*x 5*x 13-x 1*x 7*x 10+x 1*x 7*x 13+x 1*x 8*x 10-x 2^2*x 6
  +x 2*x 3*x 6+x 2*x 4*x 6-x 2*x 5*x 6+x 2*x 6^2+x 2*x 6*x 7
  -x 2*x 6*x 8+x 2*x 6*x 10-x 2*x 6*x 13+x 2*x 8*x 13-x 2*x 9*x 11
  -x 3*x 4*x 5+x 3*x 5*x 13-x 3*x 6*x 10-x 3*x 7*x 13+x 3*x 9*x 10
  +x 4*x 5*x 8-x 4*x 6*x 7+x 4*x 7*x 11-x 4*x 8*x 10

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cubic_terms_eq (x : Fin 14 → R) : cubic x = 6*cubicTerms x := by
  simp [cubic, SpectralCubic.polar, SpectralMatching.hessian, Matrix.mulVec, dotProduct,
    SpectralMatching.sum14, cubicTerms]
  ring!

private theorem chart_entries (u : Fin 13 → R) : chart u =
    ![u 0+u 4+u 8+u 12, -u 2-u 3+u 6+u 8+u 10, u 3+u 5+u 7+u 12,
      u 1+u 5+u 9+u 10, -u 0-u 1+u 6+u 7+u 11, -u 2-u 3-u 6+u 8-u 10,
      u 0-u 4+u 8-u 12, -u 0-u 1-u 6+u 7-u 11, u 2-u 4+u 9-u 11,
      u 3-u 5+u 7-u 12, u 1+u 5-u 9-u 10, u 3+u 5-u 7-u 12,
      u 0+u 4-u 8-u 12, u 2-u 4-u 9+u 11] := by
  funext i
  fin_cases i <;> norm_num [chart, basisData, Fin.sum_univ_succ, Fin.sum_univ_zero] <;> ring!

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
theorem cubic_eq (u : Fin 13 → R) : cubic (chart u) = 6*height u := by
  rw [cubic_terms_eq, chart_entries]
  simp [cubicTerms, height, T]
  ring!

def chartCoefficient (u : Fin 13 → R) (i : Fin 5) : R :=
  heightCoefficient (rectangleValues (chart u)) (slopes (u 0) (u 1) (u 2) (u 3)) i

def middle (u : Fin 13 → R) : R := 24*halfQuadratic u*S u-48*matchingFactor u*T u

def leading (u : Fin 13 → R) : R := -24*matchingFactor u

def chartNumerator (u : Fin 13 → R) : R :=
  halfQuadratic u*chartCoefficient u 0+height u*chartCoefficient u 1+
    height u^2*middle u+height u^3*leading u

def numerator (g : Fin 14 → R) : R := chartNumerator (parametersTimesTwelve g)

theorem chart_pencil (u : Fin 13 → ℝ) (t : ℝ) :
    indexedQuartic (t • ones - chart u) = chartCoefficient u 0+t*chartCoefficient u 1+
      t^2*(halfQuadratic u*middle u)+t^3*(halfQuadratic u^2*leading u) := by
  have hshift : t • ones - chart u = fun i => t-chart u i := by
    funext i
    simp [ones]
  have hc := GaleFourierChart.heightCoefficient_two u
  dsimp only at hc
  rw [quadratic_eq, matching_eq, show 2*halfQuadratic u/2=halfQuadratic u by ring] at hc
  rw [hshift, GaleFourierChart.indexedQuartic_cubic, hc, quadratic_eq, matching_eq]
  simp only [chartCoefficient, middle, leading]
  ring

theorem chartNumerator_eq_mul_quartic (u : Fin 13 → ℝ) (t : ℝ)
    (hh : height u = halfQuadratic u*t) :
    chartNumerator u = halfQuadratic u * indexedQuartic (t • ones - chart u) := by
  rw [chartNumerator, chart_pencil, hh]
  ring

private def constantTerm (x : Fin 6 → R) : R :=
  let a := x 0*x 1
  let b := x 2*x 3
  let c := x 4*x 5
  (a-b-c)^2-4*b*c

private def linearTerm (x y : Fin 6 → R) : R :=
  let a := x 0*x 1
  let b := x 2*x 3
  let c := x 4*x 5
  let m := fun i j => x i*y j+y i*x j
  2*(a-b-c)*(m 0 1-m 2 3-m 4 5)-4*(b*m 4 5+m 2 3*c)

private theorem coefficient_zero (x y : Fin 35 → R) :
    heightCoefficient x y 0 = ∑ r, (termSign r : R)*constantTerm (x ∘ termIndices r) := rfl

private theorem coefficient_one (x y : Fin 35 → R) :
    heightCoefficient x y 1 = ∑ r, (termSign r : R)*linearTerm (x ∘ termIndices r) (y ∘ termIndices r) := rfl

private theorem constant_scale (x y : Fin 35 → R) (a : R) :
    heightCoefficient (a^2 • x) (a • y) 0 = a^8*heightCoefficient x y 0 := by
  simp only [coefficient_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [constantTerm, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem linear_scale (x y : Fin 35 → R) (a : R) :
    heightCoefficient (a^2 • x) (a • y) 1 = a^7*heightCoefficient x y 1 := by
  simp only [coefficient_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [linearTerm, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem extend_scale (g : Fin 14 → R) (a : R) (m : Fin 105) :
    extend (a • g) m = a*extend g m := by
  simp only [extend, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem rectangle_scale (g : Fin 14 → R) (a : R) :
    rectangleValues (a • g) = a^2 • rectangleValues g := by
  funext i
  simp only [rectangleValues, extend_scale, Pi.smul_apply, smul_eq_mul]
  ring

private theorem slopes_scale (u : Fin 13 → R) (a : R) :
    slopes ((a • u) 0) ((a • u) 1) ((a • u) 2) ((a • u) 3) = a • slopes (u 0) (u 1) (u 2) (u 3) := by
  funext i
  fin_cases i <;> simp [slopes, smul_eq_mul] <;> ring

private theorem halfQuadratic_scale (u : Fin 13 → R) (a : R) :
    halfQuadratic (a • u) = a^2*halfQuadratic u := by
  simp only [halfQuadratic, κ, Pi.smul_apply, smul_eq_mul]
  ring

private theorem height_scale (u : Fin 13 → R) (a : R) : height (a • u) = a^3*height u := by
  simp only [height, T, Pi.smul_apply, smul_eq_mul]
  ring

private theorem middle_scale (u : Fin 13 → R) (a : R) : middle (a • u) = a^4*middle u := by
  simp only [middle, halfQuadratic_scale, matchingFactor, S, T, κ, Pi.smul_apply, smul_eq_mul]
  ring

private theorem leading_scale (u : Fin 13 → R) (a : R) : leading (a • u) = a*leading u := by
  simp only [leading, matchingFactor, Pi.smul_apply, smul_eq_mul]
  ring

theorem chartNumerator_smul (u : Fin 13 → R) (a : R) :
    chartNumerator (a • u) = a^10*chartNumerator u := by
  simp only [chartNumerator, chartCoefficient, GaleFourierChart.chart_smul, rectangle_scale,
    slopes_scale, constant_scale, linear_scale, halfQuadratic_scale, height_scale, middle_scale,
    leading_scale]
  ring

theorem numerator_eq_scaled (g : Fin 14 → ℝ) :
    numerator g = (12:ℝ)^10*chartNumerator ((1/12:ℝ) • parametersTimesTwelve g) := by
  have h : (12:ℝ) • ((1/12:ℝ) • parametersTimesTwelve g) = parametersTimesTwelve g := by
    rw [smul_smul, show (12:ℝ)*(1/12)=1 by norm_num, one_smul]
  exact (congrArg chartNumerator h.symm).trans (chartNumerator_smul _ _)

theorem numerator_zero_of_equations (g : Fin 14 → ℝ) (t : ℝ)
    (hh : cubic g/6 = (quadratic g/2)*t) (hz : indexedQuartic (t • ones - g) = 0) :
    numerator g = 0 := by
  let s := constantTimesTwelve g / 12
  let u := (1/12:ℝ) • parametersTimesTwelve g
  have heq : t • ones - g = (t-s) • ones - chart u := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one]
    rw [GaleFourierChart.decompose g i]
    change t-(s+chart u i)=t-s-chart u i
    ring
  have hc : cubic (t • ones - g) = 0 := by
    rw [SpectralCubic.cubic_negShift]
    linear_combination -6*hh
  rw [heq, SpectralCubic.cubic_negShift, quadratic_eq, cubic_eq] at hc
  have hchart : height u = halfQuadratic u*(t-s) := by linear_combination -hc/6
  rw [heq] at hz
  rw [numerator_eq_scaled]
  change (12:ℝ)^10 * chartNumerator u = 0
  rw [chartNumerator_eq_mul_quartic u (t-s) hchart, hz, mul_zero, mul_zero]

theorem numerator_zero_of_rank_two (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2)
    (g : Fin 14 → ℝ) (t : ℝ) (hs : (fun i => (coordinates A i).re) = t • ones - g) :
    numerator g = 0 :=
  numerator_zero_of_equations g t (GaleQuarticHeight.height_of_rank_two A hA g t hs)
    (hs ▸ GaleIndexedGap.zero_on_scores A hA)

section Map

variable {K : Type*} [CommRing K]

end Map

end OMA.MDO4.GaleHeightNumerator

namespace OMA.MDO4.GaleNumeratorSection

open scoped BigOperators Matrix

open GalePackedHomogeneous (Expr)

open GaleCubicHeight (heightCoefficient slopes κ)

open GaleFourierChart (chart actualSlope S T)

open GaleHeightNumerator (chartNumerator halfQuadratic height chartCoefficient middle leading matchingFactor)

open GaleIndexedQuartic (rectangleValues cells termSign termIndices)

open GaleMatchingCoordinates (extend)

variable {n d : ℕ} {R : Type*} [CommRing R]

def sumCode {m : ℕ} (f : Fin m → Expr n d) : Expr n d := ((List.finRange m).map f).sum

theorem eval_sumCode {m : ℕ} (f : Fin m → Expr n d) (x : Fin n → R) :
    (sumCode f).eval x = ∑ i, (f i).eval x := by
  simp only [sumCode, Expr.eval_listSum, List.map_map, Function.comp_apply,
    ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

private def rectangleCode (g : Fin 105 → Expr n 1) (j : Fin 35) : Expr n 2 :=
  let w i := g (cells j i)
  (w 1).mul (w 2) - (w 0).mul (w 3)

private def active (j : Fin 35) : Bool :=
  (9 ≤ j.val && j.val ≤ 14) || (19 ≤ j.val && j.val ≤ 30)

private def slopeCode (g : Fin 105 → Expr n 1) (j : Fin 35) : Expr n 1 :=
  if active j then g (cells j 0) else 0

private theorem eval_rectangle (g : Fin 105 → Expr n 1) (x : Fin n → R)
    (w : Fin 14 → R) (hg : ∀ j, (g j).eval x = extend w j) (j : Fin 35) :
    (rectangleCode g j).eval x = rectangleValues w j := by
  simp only [rectangleCode, rectangleValues, Expr.eval_mul, Expr.eval_sub, hg]

private theorem eval_slope (g : Fin 105 → Expr n 1) (x : Fin n → R)
    (w : Fin 14 → R) (hg : ∀ j, (g j).eval x = extend w j) (j : Fin 35) :
    (slopeCode g j).eval x = actualSlope w j := by
  change (if active j then g (cells j 0) else 0).eval x =
    (if active j then extend w (cells j 0) else 0)
  split <;> simp [hg]

private def term0 (u : Fin 6 → Expr n 2) : Expr n 8 :=
  let a := (u 0).mul (u 1)
  let b := (u 2).mul (u 3)
  let c := (u 4).mul (u 5)
  let t := a-b-c
  t.mul t - (4:ℤ) • (b.mul c)

private def term1 (u : Fin 6 → Expr n 2) (v : Fin 6 → Expr n 1) : Expr n 7 :=
  let a := (u 0).mul (u 1)
  let b := (u 2).mul (u 3)
  let c := (u 4).mul (u 5)
  let m i j := (u i).mul (v j) + (v i).mul (u j)
  (2:ℤ) • ((a-b-c).mul (m 0 1-m 2 3-m 4 5)) -
    (4:ℤ) • ((b.mul (m 4 5)) + (m 2 3).mul c)

private def coefficient0 (u : Fin 35 → Expr n 2) : Expr n 8 :=
  sumCode fun j => termSign j • term0 (u ∘ termIndices j)

private def coefficient1 (u : Fin 35 → Expr n 2) (v : Fin 35 → Expr n 1) : Expr n 7 :=
  sumCode fun j => termSign j • term1 (u ∘ termIndices j) (v ∘ termIndices j)

private theorem eval_coefficient0 (u : Fin 35 → Expr n 2) (v : Fin 35 → R) (x : Fin n → R) :
    (coefficient0 u).eval x = heightCoefficient (fun j => (u j).eval x) v 0 := by
  let w := fun j => (u j).eval x
  change _ = ∑ j, (termSign j : R)*(((w (termIndices j 0)*w (termIndices j 1)-
    w (termIndices j 2)*w (termIndices j 3)-w (termIndices j 4)*w (termIndices j 5))^2)-
      4*(w (termIndices j 2)*w (termIndices j 3))*(w (termIndices j 4)*w (termIndices j 5)))
  rw [coefficient0, eval_sumCode]
  apply Finset.sum_congr rfl
  intro j _
  simp only [term0, Expr.eval_scale, Expr.eval_mul, Expr.eval_sub, Function.comp_apply, w,
    Int.cast_ofNat]
  ring

private theorem eval_coefficient1 (u : Fin 35 → Expr n 2) (v : Fin 35 → Expr n 1) (x : Fin n → R) :
    (coefficient1 u v).eval x = heightCoefficient (fun j => (u j).eval x) (fun j => (v j).eval x) 1 := by
  let c j a b := GaleQuarticHeight.pairCoefficients ((u (termIndices j a)).eval x)
      ((v (termIndices j a)).eval x) ((u (termIndices j b)).eval x) ((v (termIndices j b)).eval x)
  change _ = ∑ j, (termSign j : R)*GaleQuarticHeight.discriminantCoefficients (c j 0 1) (c j 2 3) (c j 4 5) 1
  rw [coefficient1, eval_sumCode]
  apply Finset.sum_congr rfl
  intro j _
  simp only [term1, Expr.eval_scale, Expr.eval_mul, Expr.eval_add, Expr.eval_sub, Function.comp_apply,
    c, GaleQuarticHeight.pairCoefficients, GaleQuarticHeight.discriminantCoefficients,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat]
  ring

private def κCode (u : Fin 13 → Expr n 1) : Expr n 2 :=
  (u 0).mul (u 0)+(u 0).mul (u 1)+(u 1).mul (u 1)-
    (u 2).mul (u 2)-(u 2).mul (u 3)-(u 3).mul (u 3)

private def kCode (u : Fin 13 → Expr n 1) : Expr n 2 := (4:ℤ) • κCode u

private def matchingFactorCode (u : Fin 13 → Expr n 1) : Expr n 1 := (-2:ℤ) • (u 0+u 1+u 2)

private def sCode (u : Fin 13 → Expr n 1) : Expr n 2 :=
  κCode u + (3:ℤ) • ((u 0).mul (u 1)+(u 3).mul (u 2+u 3))+
    (u 4).mul (u 4)-(u 6).mul (u 6)-(u 7).mul (u 7)+(u 9).mul (u 9)

private def h₀Code (u : Fin 13 → Expr n 1) : Expr n 3 :=
  (((u 0+u 1).mul (u 0)).mul (u 1))-(((u 2).mul (u 3)).mul (u 2+u 3))

private def tCode (u : Fin 13 → Expr n 1) : Expr n 3 :=
  let a := u 0
  let b := u 1
  let c := u 2
  let d := u 3
  let term (p : Expr n 1) (i : Fin 13) := p.mul ((u i).mul (u i))
  (3:ℤ) • h₀Code u + term (a-c) 4 + term (b-d) 5 + term ((-1:ℤ) • a-b+c+d) 6 +
    term ((-1:ℤ) • a-b-d) 7 + term (a+c+d) 8 + term (b-c) 9 + term (b+c+d) 10 +
    term ((-1:ℤ) • a-b-c) 11 + term (a-d) 12

private def hCode (u : Fin 13 → Expr n 1) : Expr n 3 :=
  let det := (u 4).mul ((u 8).mul (u 12)-(u 9).mul (u 11))-
    (u 5).mul ((u 7).mul (u 12)-(u 9).mul (u 10))+(u 6).mul ((u 7).mul (u 11)-(u 8).mul (u 10))
  (4:ℤ) • det + (4:ℤ) • h₀Code u - (2:ℤ) • tCode u

private def dCode (u : Fin 13 → Expr n 1) : Expr n 4 :=
  (24:ℤ) • ((kCode u).mul (sCode u)) - (48:ℤ) • ((matchingFactorCode u).mul (tCode u))

private def eCode (u : Fin 13 → Expr n 1) : Expr n 1 := (-24:ℤ) • matchingFactorCode u

private theorem eval_kCode (u : Fin 13 → Expr n 1) (x : Fin n → R) :
    (kCode u).eval x = halfQuadratic (fun i => (u i).eval x) := by
  simp only [kCode, κCode, halfQuadratic, κ, Expr.eval_scale, Expr.eval_mul, Expr.eval_add,
    Expr.eval_sub, Int.cast_ofNat, pow_two]

private theorem eval_matchingFactorCode (u : Fin 13 → Expr n 1) (x : Fin n → R) :
    (matchingFactorCode u).eval x = matchingFactor (fun i => (u i).eval x) := by
  simp [matchingFactorCode, matchingFactor]

private theorem eval_sCode (u : Fin 13 → Expr n 1) (x : Fin n → R) :
    (sCode u).eval x = S (fun i => (u i).eval x) := by
  simp only [sCode, κCode, S, κ, Expr.eval_scale, Expr.eval_mul, Expr.eval_add, Expr.eval_sub,
    Int.cast_ofNat, pow_two]

private theorem eval_tCode (u : Fin 13 → Expr n 1) (x : Fin n → R) :
    (tCode u).eval x = T (fun i => (u i).eval x) := by
  simp [tCode, h₀Code, T, pow_two]

private theorem eval_hCode (u : Fin 13 → Expr n 1) (x : Fin n → R) :
    (hCode u).eval x = height (fun i => (u i).eval x) := by
  simp [hCode, h₀Code, height, eval_tCode]

private theorem eval_dCode (u : Fin 13 → Expr n 1) (x : Fin n → R) :
    (dCode u).eval x = middle (fun i => (u i).eval x) := by
  simp only [dCode, middle, Expr.eval_scale, Expr.eval_mul, Expr.eval_sub, Int.cast_ofNat,
    eval_kCode, eval_matchingFactorCode, eval_sCode, eval_tCode]
  ring

private theorem eval_eCode (u : Fin 13 → Expr n 1) (x : Fin n → R) :
    (eCode u).eval x = leading (fun i => (u i).eval x) := by
  simp [eCode, leading, eval_matchingFactorCode]

def numeratorCode (u : Fin 13 → Expr n 1) (m : Fin 105 → Expr n 1) : Expr n 10 :=
  let a := coefficient0 (rectangleCode m)
  let b := coefficient1 (rectangleCode m) (slopeCode m)
  let h := hCode u
  let h₂ := h.mul h
  (kCode u).mul a + h.mul b + h₂.mul (dCode u) + (h₂.mul h).mul (eCode u)

theorem eval_numeratorCode (u : Fin 13 → Expr n 1) (m : Fin 105 → Expr n 1) (x : Fin n → R)
    (hm : ∀ j, (m j).eval x = extend (chart (fun i => (u i).eval x)) j) :
    (numeratorCode u m).eval x = chartNumerator (fun i => (u i).eval x) := by
  let v := fun i => (u i).eval x
  have hv : (fun j => (slopeCode m j).eval x) = slopes (v 0) (v 1) (v 2) (v 3) := by
    funext j
    rw [eval_slope m x (chart v) hm, GaleFourierChart.actualSlope_chart]
  simp only [numeratorCode, Expr.eval_add, Expr.eval_mul, eval_kCode, eval_hCode, eval_dCode,
    eval_eCode, eval_coefficient0 (rectangleCode m) (slopes (v 0) (v 1) (v 2) (v 3)) x,
    eval_coefficient1, funext (eval_rectangle m x (chart v) hm), hv, v, chartNumerator,
    chartCoefficient, pow_succ, pow_zero, one_mul]

private theorem mass_add (a b : Expr n d) : (a+b).mass = a.mass+b.mass := rfl

private theorem mass_sub (a b : Expr n d) : (a-b).mass = a.mass+b.mass := by
  change a.mass+1*b.mass = a.mass+b.mass
  rw [one_mul]

private theorem mass_scale (z : ℤ) (a : Expr n d) : (z • a).mass = z.natAbs*a.mass := rfl

private theorem mass_mul {e : ℕ} (a : Expr n d) (b : Expr n e) :
    (a.mul b).mass = a.mass*b.mass := rfl

private theorem mass_list (l : List (Expr n d)) : l.sum.mass = (l.map Expr.mass).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, mass_add, ih]

private theorem mass_sumCode {k : ℕ} (f : Fin k → Expr n d) :
    (sumCode f).mass = ((List.finRange k).map fun i => (f i).mass).sum := by
  simp only [sumCode, mass_list, List.map_map, Function.comp_def]

def rectangleMass (m : Fin 105 → ℕ) (i : Fin 35) : ℕ :=
  m (cells i 1)*m (cells i 2)+m (cells i 0)*m (cells i 3)

def slopeMass (m : Fin 105 → ℕ) (i : Fin 35) : ℕ :=
  if active i then m (cells i 0) else 0

def numeratorMassOfRectangles (u : Fin 13 → ℕ) (r v : Fin 35 → ℕ) : ℕ :=
  let pair (j : Fin 48) (i k : Fin 6) := r (termIndices j i)*r (termIndices j k)
  let mixed (j : Fin 48) (i k : Fin 6) :=
    r (termIndices j i)*v (termIndices j k)+v (termIndices j i)*r (termIndices j k)
  let A := ((List.finRange 48).map fun j =>
    let b := pair j 2 3
    let c := pair j 4 5
    (termSign j).natAbs*((pair j 0 1+b+c)^2+4*(b*c))).sum
  let B := ((List.finRange 48).map fun j =>
    let b := pair j 2 3
    let c := pair j 4 5
    let y := mixed j 2 3
    let z := mixed j 4 5
    (termSign j).natAbs*(2*((pair j 0 1+b+c)*(mixed j 0 1+y+z))+4*(b*z+y*c))).sum
  let a := u 0
  let b := u 1
  let c := u 2
  let d := u 3
  let κ₀ := a^2+a*b+b^2+c^2+c*d+d^2
  let k := 4*κ₀
  let ell := 2*(a+b+c)
  let s := κ₀+3*(a*b+d*(c+d))+u 4^2+u 6^2+u 7^2+u 9^2
  let h₀ := (a+b)*a*b+c*d*(c+d)
  let t := 3*h₀+(a+c)*u 4^2+(b+d)*u 5^2+(a+b+c+d)*u 6^2+
    (a+b+d)*u 7^2+(a+c+d)*u 8^2+(b+c)*u 9^2+(b+c+d)*u 10^2+(a+b+c)*u 11^2+(a+d)*u 12^2
  let det := u 4*(u 8*u 12+u 9*u 11)+u 5*(u 7*u 12+u 9*u 10)+u 6*(u 7*u 11+u 8*u 10)
  let h := 4*det+4*h₀+2*t
  k*A+h*B+h^2*(24*(k*s)+48*(ell*t))+h^3*(24*ell)

def numeratorMass (u : Fin 13 → ℕ) (m : Fin 105 → ℕ) : ℕ :=
  numeratorMassOfRectangles u (rectangleMass m) (slopeMass m)

set_option maxRecDepth 12000 in
theorem mass_numeratorCode (u : Fin 13 → Expr n 1) (m : Fin 105 → Expr n 1) :
    (numeratorCode u m).mass = numeratorMass (fun i => (u i).mass) (fun i => (m i).mass) := by
  have hs (i : Fin 35) : (slopeCode m i).mass = if active i then (m (cells i 0)).mass else 0 := by
    unfold slopeCode
    split <;> rfl
  simp only [numeratorMass, numeratorMassOfRectangles, rectangleMass, slopeMass, numeratorCode,
    coefficient0, coefficient1, term0, term1, rectangleCode, kCode, κCode, sCode, tCode, h₀Code,
    hCode, dCode, eCode, matchingFactorCode, mass_add, mass_sub, mass_scale, mass_mul, mass_sumCode,
    Function.comp_apply, hs, pow_succ, pow_zero, one_mul,
    show (-1:ℤ).natAbs=1 by rfl, show (-2:ℤ).natAbs=2 by rfl, show (-24:ℤ).natAbs=24 by rfl,
    show (2:ℤ).natAbs=2 by rfl, show (3:ℤ).natAbs=3 by rfl, show (4:ℤ).natAbs=4 by rfl,
    show (24:ℤ).natAbs=24 by rfl, show (48:ℤ).natAbs=48 by rfl]

end OMA.MDO4.GaleNumeratorSection

namespace OMA.MDO4.PolynomialBounds

open scoped BigOperators

open MvPolynomial

variable {ι : Type*}

private noncomputable abbrev liftNat := MvPolynomial.map (σ := ι) (Nat.castRingHom ℤ)

private noncomputable abbrev weightOne (p : MvPolynomial ι ℕ) := eval (fun _ => 1) p

def Majorized (p : MvPolynomial ι ℤ) (n : ℕ) : Prop :=
  ∃ a b : MvPolynomial ι ℕ, p = liftNat a - liftNat b ∧ weightOne a + weightOne b ≤ n

theorem mono {p : MvPolynomial ι ℤ} {m n : ℕ} (hp : Majorized p m) (h : m ≤ n) : Majorized p n := by
  obtain ⟨a,b,hab,hb⟩ := hp
  exact ⟨a,b,hab,hb.trans h⟩

private theorem coeff_le_weightOne (p : MvPolynomial ι ℕ) (k : ι →₀ ℕ) : coeff k p ≤ weightOne p := by
  classical
  simp only [weightOne, eval_eq, one_pow, Finset.prod_const_one, mul_one]
  by_cases h : k ∈ p.support
  · exact Finset.single_le_sum (fun i _ => Nat.zero_le (coeff i p)) h
  · simp [notMem_support_iff.mp h]

theorem abs_coeff_le {p : MvPolynomial ι ℤ} {n : ℕ} (hp : Majorized p n) (k : ι →₀ ℕ) :
    |coeff k p| ≤ (n : ℤ) := by
  obtain ⟨a,b,rfl,h⟩ := hp
  simp only [coeff_sub, liftNat, coeff_map]
  change |((coeff k a : ℕ) : ℤ) - ((coeff k b : ℕ) : ℤ)| ≤ (n : ℤ)
  have ha := coeff_le_weightOne a k
  have hb := coeff_le_weightOne b k
  rw [abs_le]
  omega

theorem natConstant (n : ℕ) : Majorized (C (n : ℤ) : MvPolynomial ι ℤ) n :=
  ⟨C n,0,by simp [liftNat],by simp [weightOne]⟩

theorem zero : Majorized (0 : MvPolynomial ι ℤ) 0 := by simpa using natConstant (ι := ι) 0

theorem one : Majorized (1 : MvPolynomial ι ℤ) 1 := by simpa using natConstant (ι := ι) 1

theorem variable_bound (i : ι) : Majorized (X i) 1 :=
  ⟨X i,0,by simp [liftNat],by simp [weightOne]⟩

theorem neg {p : MvPolynomial ι ℤ} {m : ℕ} (hp : Majorized p m) : Majorized (-p) m := by
  obtain ⟨a,b,rfl,h⟩ := hp
  exact ⟨b,a,by abel,(Nat.add_comm _ _).trans_le h⟩

theorem intConstant (z : ℤ) : Majorized (C z : MvPolynomial ι ℤ) z.natAbs := by
  cases z with
  | ofNat n => exact natConstant n
  | negSucc n => simpa using neg (natConstant (ι := ι) (n+1))

theorem add {p q : MvPolynomial ι ℤ} {m n : ℕ} (hp : Majorized p m) (hq : Majorized q n) :
    Majorized (p+q) (m+n) := by
  obtain ⟨a,b,rfl,h⟩ := hp
  obtain ⟨c,d,rfl,h'⟩ := hq
  refine ⟨a+c,b+d,by simp only [map_add]; abel,?_⟩
  simp only [weightOne, map_add]
  change (weightOne a + weightOne c) + (weightOne b + weightOne d) ≤ m+n
  omega

theorem sub {p q : MvPolynomial ι ℤ} {m n : ℕ} (hp : Majorized p m) (hq : Majorized q n) :
    Majorized (p-q) (m+n) := by simpa only [sub_eq_add_neg] using add hp (neg hq)

theorem mul {p q : MvPolynomial ι ℤ} {m n : ℕ} (hp : Majorized p m) (hq : Majorized q n) :
    Majorized (p*q) (m*n) := by
  obtain ⟨a,b,rfl,h⟩ := hp
  obtain ⟨c,d,rfl,h'⟩ := hq
  refine ⟨a*c+b*d,a*d+b*c,by simp only [map_add,map_mul]; ring,?_⟩
  calc
    _ = (weightOne a + weightOne b) * (weightOne c + weightOne d) := by
      simp only [weightOne, map_add, map_mul]
      ring
    _ ≤ m*n := Nat.mul_le_mul h h'

theorem pow {p : MvPolynomial ι ℤ} {m : ℕ} (hp : Majorized p m) (n : ℕ) :
    Majorized (p^n) (m^n) := by
  induction n with
  | zero => simpa using (one (ι := ι))
  | succ n ih => simpa only [pow_succ] using mul ih hp

theorem prod {α : Type*} (s : Finset α) (p : α → MvPolynomial ι ℤ) (n : α → ℕ)
    (hp : ∀ i ∈ s, Majorized (p i) (n i)) : Majorized (∏ i ∈ s, p i) (∏ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (ι := ι))
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul (hp a (Finset.mem_insert_self _ _)) (ih (fun i hi => hp i (Finset.mem_insert_of_mem hi)))

end OMA.MDO4.PolynomialBounds

namespace OMA.MDO4.SectionPolynomial

open scoped BigOperators

open MvPolynomial PolynomialBounds

structure Term (s : ℕ) where
  coefficient : ℤ
  powers : Fin s → ℕ

variable {s : ℕ}

private noncomputable def termPolynomial (t : Term s) : MvPolynomial (Fin s) ℤ :=
  monomial (Finsupp.equivFunOnFinite.symm t.powers) t.coefficient

noncomputable def polynomial : List (Term s) → MvPolynomial (Fin s) ℤ
  | [] => 0
  | t :: l => termPolynomial t + polynomial l

def mass : List (Term s) → ℕ
  | [] => 0
  | t :: l => t.coefficient.natAbs + mass l

def value {R : Type*} [CommRing R] (x : Fin s → R) : List (Term s) → R
  | [] => 0
  | t :: l => (t.coefficient : R) * (∏ i, x i ^ t.powers i) + value x l

theorem eval₂_polynomial {R : Type*} [CommRing R] (x : Fin s → R) (l : List (Term s)) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) x (polynomial l) = value x l := by
  induction l with
  | nil => simp [polynomial, value]
  | cons t l ih =>
    simp only [polynomial, value, map_add, ih, termPolynomial, eval₂Hom_monomial,
      Finsupp.prod_pow, Finsupp.equivFunOnFinite_symm_apply_apply, Int.coe_castRingHom]

theorem eval_polynomial (x : Fin s → ℤ) (l : List (Term s)) :
    MvPolynomial.eval x (polynomial l) = value x l := by
  induction l with
  | nil => simp [polynomial, value]
  | cons t l ih =>
    simp only [polynomial, value, map_add, ih, termPolynomial, eval_monomial,
      Finsupp.prod_pow, Finsupp.equivFunOnFinite_symm_apply_apply, Int.cast_id]

private theorem term_bound (t : Term s) : Majorized (termPolynomial t) t.coefficient.natAbs := by
  rw [termPolynomial, monomial_eq, Finsupp.prod_pow]
  have h (i : Fin s) := PolynomialBounds.pow (variable_bound i) (t.powers i)
  have hp := PolynomialBounds.prod Finset.univ (fun i => (X i : MvPolynomial (Fin s) ℤ)^t.powers i)
    (fun _ => 1) (fun i _ => by simpa using h i)
  simpa using PolynomialBounds.mul (intConstant t.coefficient) hp

theorem majorized_polynomial (l : List (Term s)) : Majorized (polynomial l) (mass l) := by
  induction l with
  | nil => exact PolynomialBounds.zero
  | cons t l ih => exact PolynomialBounds.add (term_bound t) ih

theorem degreeOf_polynomial_le (l : List (Term s)) (i : Fin s) (d : ℕ)
    (hd : ∀ t ∈ l, t.powers i ≤ d) : (polynomial l).degreeOf i ≤ d := by
  induction l with
  | nil => simp [polynomial]
  | cons t l ih =>
    apply (degreeOf_add_le i (termPolynomial t) (polynomial l)).trans
    apply max_le _ (ih (fun u hu => hd u (List.mem_cons_of_mem _ hu)))
    by_cases hc : t.coefficient = 0
    · simp [termPolynomial, hc]
    · rw [termPolynomial, degreeOf_monomial_eq _ _ hc]
      exact hd t List.mem_cons_self

theorem value_nonneg (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) (l : List (Term s))
    (hl : ∀ t ∈ l, 0 ≤ t.coefficient) : 0 ≤ value x l := by
  induction l with
  | nil => exact le_rfl
  | cons t l ih =>
    have ht : (0 : ℝ) ≤ t.coefficient := by exact_mod_cast hl t List.mem_cons_self
    exact add_nonneg (mul_nonneg ht
      (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _))
      (ih (fun u hu => hl u (List.mem_cons_of_mem _ hu)))

theorem value_pos_of_constant (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) (t : Term s)
    (l : List (Term s)) (ht : 0 < t.coefficient) (hz : ∀ i, t.powers i = 0)
    (hl : ∀ u ∈ l, 0 ≤ u.coefficient) : 0 < value x (t :: l) := by
  have h : (0 : ℝ) < t.coefficient := by exact_mod_cast ht
  simpa [value, hz] using add_pos_of_pos_of_nonneg h (value_nonneg x hx l hl)

end OMA.MDO4.SectionPolynomial

namespace OMA.MDO4.GaleSectionValue

open SectionPolynomial (Term)

private structure Matching where
  base : ℤ
  height : ℤ
  sign : ℤ
  axes : Array ℤ
  deriving Inhabited

private def rows : Array Matching := #[
  ⟨0,0,1,#[0,1,1,0,0,0,0,0,0,-1,-1,0,0]⟩,
  ⟨-1,0,-1,#[0,0,1,0,0,0,0,0,0,-1,-1,-1,-1]⟩,
  ⟨-1,0,1,#[0,-1,0,0,0,0,0,0,0,0,0,-1,-1]⟩,
  ⟨0,0,-1,#[0,1,0,0,0,0,0,0,0,-1,0,0,0]⟩,
  ⟨-1,0,1,#[0,0,0,0,-1,0,0,0,0,-1,0,0,-1]⟩,
  ⟨-1,0,-1,#[0,-1,0,0,-1,0,0,0,0,0,0,0,-1]⟩,
  ⟨0,0,1,#[0,0,-1,0,0,0,0,0,0,0,1,0,0]⟩,
  ⟨0,0,-1,#[0,0,0,1,0,0,0,0,0,0,0,0,-1]⟩,
  ⟨0,0,1,#[0,0,1,1,0,0,0,0,0,0,-1,0,-1]⟩,
  ⟨0,0,-1,#[0,0,-1,0,-1,0,0,0,0,0,1,1,0]⟩,
  ⟨1,0,1,#[0,1,0,1,0,0,0,0,0,0,0,1,0]⟩,
  ⟨1,0,-1,#[0,1,1,1,1,0,0,0,0,0,-1,0,0]⟩,
  ⟨0,0,1,#[0,0,0,0,-1,0,0,0,0,0,0,1,0]⟩,
  ⟨1,0,-1,#[0,0,0,1,0,0,0,0,0,1,0,1,0]⟩,
  ⟨1,0,1,#[0,0,0,1,1,0,0,0,0,1,0,0,0]⟩,
  ⟨1,0,-1,#[0,0,1,0,0,0,0,1,1,0,0,0,0]⟩,
  ⟨0,0,1,#[1,0,1,0,0,0,0,0,0,0,0,-1,-1]⟩,
  ⟨-1,0,-1,#[1,0,0,0,0,0,0,-1,-1,0,0,-1,-1]⟩,
  ⟨0,0,1,#[0,0,0,0,0,-1,0,1,0,0,0,0,0]⟩,
  ⟨0,0,-1,#[1,0,0,0,0,0,0,0,0,0,0,0,-1]⟩,
  ⟨0,0,1,#[1,0,0,0,0,1,0,-1,0,0,0,0,-1]⟩,
  ⟨-1,0,-1,#[0,0,-1,0,0,-1,0,0,-1,0,0,0,0]⟩,
  ⟨0,0,1,#[1,0,0,1,0,0,0,0,-1,0,0,0,-1]⟩,
  ⟨1,0,-1,#[1,0,1,1,0,1,0,0,0,0,0,0,-1]⟩,
  ⟨0,0,1,#[0,0,-1,0,0,0,0,0,0,0,0,1,0]⟩,
  ⟨1,0,-1,#[0,0,0,1,0,0,0,1,0,0,0,1,0]⟩,
  ⟨1,0,1,#[0,0,1,1,0,0,0,1,0,0,0,0,0]⟩,
  ⟨1,0,-1,#[0,0,0,0,0,1,0,0,1,0,0,1,0]⟩,
  ⟨1,0,1,#[0,0,0,1,0,1,0,0,0,0,0,1,0]⟩,
  ⟨0,0,-1,#[0,0,0,1,0,0,0,0,-1,0,0,0,0]⟩,
  ⟨1,0,1,#[0,-1,0,0,0,0,0,1,1,1,1,0,0]⟩,
  ⟨1,0,-1,#[1,0,0,0,0,0,0,0,0,1,1,0,0]⟩,
  ⟨0,0,1,#[1,1,0,0,0,0,0,-1,-1,0,0,0,0]⟩,
  ⟨1,0,-1,#[0,0,0,0,0,0,1,1,0,0,1,0,0]⟩,
  ⟨1,0,1,#[1,0,0,0,0,0,1,0,0,0,1,0,0]⟩,
  ⟨0,0,-1,#[1,0,0,0,0,0,0,-1,0,0,0,0,0]⟩,
  ⟨0,0,1,#[0,1,0,0,0,0,1,0,-1,-1,0,0,0]⟩,
  ⟨1,0,-1,#[1,1,0,1,0,0,1,0,-1,0,0,0,0]⟩,
  ⟨1,0,1,#[1,0,0,1,0,0,0,0,0,1,0,0,0]⟩,
  ⟨0,0,-1,#[0,0,0,0,0,0,1,0,0,-1,0,0,0]⟩,
  ⟨1,0,1,#[0,0,0,1,0,0,1,1,0,0,0,0,0]⟩,
  ⟨1,0,-1,#[0,0,0,1,0,0,0,1,0,1,0,0,0]⟩,
  ⟨0,0,1,#[0,-1,0,0,0,0,0,0,1,0,0,0,0]⟩,
  ⟨0,0,-1,#[0,0,0,1,0,0,0,0,0,0,-1,0,0]⟩,
  ⟨0,0,1,#[0,1,0,1,0,0,0,0,-1,0,-1,0,0]⟩,
  ⟨0,0,-1,#[0,-1,0,0,0,-1,0,1,0,1,0,0,0]⟩,
  ⟨1,0,1,#[1,0,0,0,1,0,0,0,0,1,0,0,0]⟩,
  ⟨1,0,-1,#[1,1,0,0,1,1,0,-1,0,0,0,0,0]⟩,
  ⟨1,0,1,#[0,0,1,0,0,0,1,1,0,0,0,0,0]⟩,
  ⟨1,0,-1,#[1,0,1,0,1,0,1,0,0,0,0,-1,0]⟩,
  ⟨0,0,1,#[1,0,0,0,1,0,0,-1,0,0,0,-1,0]⟩,
  ⟨1,0,-1,#[0,1,1,0,0,1,1,0,0,-1,0,0,0]⟩,
  ⟨2,1,1,#[1,1,1,1,1,1,1,0,0,0,0,0,0]⟩,
  ⟨1,1,-1,#[1,0,0,1,1,0,0,0,0,1,0,0,0]⟩,
  ⟨0,0,1,#[0,0,1,0,0,0,1,0,0,-1,0,-1,0]⟩,
  ⟨1,1,-1,#[0,0,1,1,0,0,1,1,0,0,0,0,0]⟩,
  ⟨1,1,1,#[0,0,0,1,0,0,0,1,0,1,0,1,0]⟩,
  ⟨-1,0,-1,#[0,-1,0,0,0,-1,0,0,0,0,0,-1,0]⟩,
  ⟨0,1,1,#[0,0,0,1,0,0,0,0,0,0,0,0,0]⟩,
  ⟨1,1,-1,#[0,1,0,1,0,1,0,0,0,0,0,1,0]⟩,
  ⟨-1,0,1,#[0,0,0,0,0,-1,0,0,-1,0,-1,0,0]⟩,
  ⟨0,0,-1,#[1,0,0,0,0,0,0,0,-1,0,0,0,0]⟩,
  ⟨1,0,1,#[1,0,0,0,0,1,0,0,0,0,1,0,0]⟩,
  ⟨0,0,-1,#[0,0,0,0,0,0,1,0,-1,0,0,0,0]⟩,
  ⟨0,0,1,#[1,0,0,0,0,0,1,0,-1,0,0,-1,0]⟩,
  ⟨0,0,-1,#[1,0,0,0,0,0,0,0,0,0,0,-1,0]⟩,
  ⟨1,0,1,#[0,0,0,0,0,1,1,0,0,0,1,0,0]⟩,
  ⟨1,1,-1,#[1,0,0,0,0,1,1,0,0,0,1,0,0]⟩,
  ⟨0,1,1,#[1,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨0,0,-1,#[0,0,0,0,0,0,1,0,0,0,0,-1,0]⟩,
  ⟨0,1,1,#[0,0,0,0,0,0,1,0,0,0,0,0,0]⟩,
  ⟨0,1,-1,#[0,0,0,0,0,0,0,0,0,0,0,1,0]⟩,
  ⟨-1,0,1,#[0,0,0,0,0,-1,0,0,0,0,-1,-1,0]⟩,
  ⟨0,1,-1,#[0,0,0,0,0,0,0,0,1,0,0,0,0]⟩,
  ⟨1,1,1,#[0,0,0,0,0,1,0,0,1,0,1,1,0]⟩,
  ⟨0,0,-1,#[0,0,0,0,1,0,0,0,0,0,-1,0,0]⟩,
  ⟨0,0,1,#[0,-1,0,0,0,0,0,1,0,0,0,0,0]⟩,
  ⟨0,0,-1,#[0,-1,0,0,-1,0,0,1,0,0,1,0,0]⟩,
  ⟨1,0,1,#[0,0,0,0,1,0,1,0,0,0,0,0,1]⟩,
  ⟨1,0,-1,#[0,0,0,0,0,0,1,1,0,0,0,0,1]⟩,
  ⟨0,0,1,#[0,0,0,0,-1,0,0,1,0,0,0,0,0]⟩,
  ⟨1,0,-1,#[0,0,0,0,0,0,1,0,0,0,1,0,1]⟩,
  ⟨1,1,1,#[0,0,0,0,0,0,1,1,0,0,1,0,1]⟩,
  ⟨0,1,-1,#[0,0,0,0,0,0,0,1,0,0,0,0,0]⟩,
  ⟨1,0,1,#[0,1,0,0,0,0,1,0,0,0,0,0,1]⟩,
  ⟨1,1,-1,#[0,1,0,0,1,0,1,0,0,0,0,0,1]⟩,
  ⟨0,1,1,#[0,0,0,0,1,0,0,0,0,0,0,0,0]⟩,
  ⟨0,0,-1,#[0,1,0,0,0,0,0,0,0,0,-1,0,0]⟩,
  ⟨0,1,1,#[0,1,0,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨0,1,-1,#[0,0,0,0,0,0,0,0,0,0,1,0,0]⟩,
  ⟨1,0,1,#[0,0,0,0,1,1,0,0,1,0,0,0,0]⟩,
  ⟨0,0,-1,#[0,0,0,0,0,1,0,0,0,-1,0,0,0]⟩,
  ⟨-1,0,1,#[0,0,0,0,-1,0,0,0,-1,-1,0,0,0]⟩,
  ⟨1,0,-1,#[0,0,0,0,1,0,0,0,1,0,0,0,1]⟩,
  ⟨0,0,1,#[0,0,-1,0,0,0,0,0,0,0,0,0,1]⟩,
  ⟨-1,0,-1,#[0,0,-1,0,-1,0,0,0,-1,0,0,0,0]⟩,
  ⟨0,0,1,#[0,0,0,0,0,-1,0,0,0,0,0,0,1]⟩,
  ⟨0,1,-1,#[0,0,0,0,0,0,0,0,0,0,0,0,1]⟩,
  ⟨0,1,1,#[0,0,0,0,0,1,0,0,0,0,0,0,0]⟩,
  ⟨0,0,-1,#[0,0,-1,0,0,-1,0,0,0,1,0,0,1]⟩,
  ⟨1,1,1,#[0,0,0,0,1,0,0,0,1,1,0,0,1]⟩,
  ⟨1,1,-1,#[0,0,1,0,1,1,0,0,1,0,0,0,0]⟩,
  ⟨0,0,1,#[0,0,-1,0,0,0,0,0,0,1,0,0,0]⟩,
  ⟨0,1,-1,#[0,0,0,0,0,0,0,0,0,1,0,0,0]⟩,
  ⟨0,1,1,#[0,0,1,0,0,0,0,0,0,0,0,0,0]⟩]

abbrev Row := Matching

abbrev cachedRows : Array Row := rows

abbrev rowBase (r : Row) : ℤ := r.base

abbrev rowHeight (r : Row) : ℤ := r.height

abbrev rowAxes (r : Row) : Array ℤ := r.axes

end OMA.MDO4.GaleSectionValue

namespace OMA.MDO4.GaleEvaluationCorrect

open scoped BigOperators

open GaleSectionValue GaleIndexedGap SpectralCubic

open GaleIndexedQuartic (cells termSign termIndices rectangleValues indexedQuartic)

open GaleMatchingCoordinates (extend)

open SpectralMatching (basisIndex)

open BlockGapCoordinates (exceptionalInt ordinaryInt)

private def axisVector (a : Fin 13) (j : Fin 14) : ℤ := ordinaryInt a (basisIndex j)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 60000000 in
private theorem row_axis (m : Fin 105) (a : Fin 13) :
    (rowAxes cachedRows[m.val]!)[a.val]! = extend (axisVector a) m := by
  revert a
  fin_cases m <;> decide +kernel

theorem ordinary_matching (a : Fin 13) (m : Fin 105) :
    (rowAxes cachedRows[m.val]!)[a.val]! = extend (fun j => ordinaryInt a (basisIndex j)) m :=
  row_axis m a

end OMA.MDO4.GaleEvaluationCorrect

namespace OMA.MDO4.GaleNumeratorSection

open scoped BigOperators

open BlockGapCoordinates (exceptionalInt ordinaryInt exceptional ordinary)

open GaleFourierChart (chart parametersTimesTwelve constantTimesTwelve)

open GaleHeightNumerator (numerator)

open GaleMatchingCoordinates (extend)

open GalePackedHomogeneous (Expr)

open GaleSectionValue (cachedRows rowBase rowAxes rowHeight)

open SpectralCubic (ones)

open SpectralMatching (basisIndex)

variable {s : ℕ} {R : Type*} [CommRing R]

private def basis (a : Fin 14) (j : Fin 14) : ℤ :=
  Fin.lastCases (exceptionalInt (basisIndex j)) (fun i => ordinaryInt i (basisIndex j)) a

def homogeneousGap (axes : Fin s → Fin 13) (x : Fin (s+1) → R) : Fin 14 → R :=
  x (Fin.last s) • (fun j => (basis (Fin.last 13) j : R)) +
    ∑ i, x i.castSucc • (fun j => (basis (axes i).castSucc j : R))

def sectionGap (axes : Fin s → Fin 13) (x : Fin s → R) : Fin 14 → R :=
  homogeneousGap axes (Fin.snoc x 1)

theorem sectionGap_apply (axes : Fin s → Fin 13) (x : Fin s → R) (j : Fin 14) :
    sectionGap axes x j = (exceptionalInt (basisIndex j) : R) +
      ∑ i, x i * (ordinaryInt (axes i) (basisIndex j) : R) := by
  simp [sectionGap, homogeneousGap, basis, smul_eq_mul]
  rfl

private def affineCode (axes : Fin s → Fin 13) (c : Fin 14 → ℤ) : Expr (s+1) 1 :=
  c (Fin.last 13) • Expr.var (Fin.last s) + sumCode (fun i => c (axes i).castSucc • Expr.var i.castSucc)

private theorem eval_affineCode (axes : Fin s → Fin 13) (c : Fin 14 → ℤ) (x : Fin (s+1) → R)
    (L : (Fin 14 → R) →ₗ[R] R) (hL : ∀ a, (c a : R) = L (fun j => (basis a j : R))) :
    (affineCode axes c).eval x = L (homogeneousGap axes x) := by
  simp only [affineCode, Expr.eval_add, Expr.eval_scale, Expr.eval_var, eval_sumCode, homogeneousGap,
    map_add, map_sum, map_smul, smul_eq_mul, hL]
  congr 1
  · exact mul_comm _ _
  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private def parametersLinear : (Fin 14 → R) →ₗ[R] (Fin 13 → R) where
  toFun := parametersTimesTwelve
  map_add' x y := by
    funext j
    simp [GaleFourierChart.parametersTimesTwelve_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    funext j
    simp only [GaleFourierChart.parametersTimesTwelve_apply, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private def chartLinear : (Fin 13 → R) →ₗ[R] (Fin 14 → R) where
  toFun := chart
  map_add' x y := by
    funext j
    simp [chart, mul_add, Finset.sum_add_distrib]
  map_smul' a x := GaleFourierChart.chart_smul a x

private def extendLinear (m : Fin 105) : (Fin 14 → R) →ₗ[R] R where
  toFun := fun x => extend x m
  map_add' x y := by simp [extend, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [extend, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem parameters_cast (g : Fin 14 → ℤ) (j : Fin 13) :
    ((parametersTimesTwelve g j : ℤ) : R) = parametersTimesTwelve (fun i => (g i : R)) j := by
  simp [GaleFourierChart.parametersTimesTwelve_apply, Int.cast_sum, Int.cast_mul]

private theorem chart_cast (u : Fin 13 → ℤ) (j : Fin 14) :
    ((chart u j : ℤ) : R) = chart (fun i => (u i : R)) j := by
  simp [chart, Int.cast_sum, Int.cast_mul]

private theorem extend_cast (g : Fin 14 → ℤ) (m : Fin 105) :
    ((extend g m : ℤ) : R) = extend (fun i => (g i : R)) m := by
  simp [extend, Int.cast_sum, Int.cast_mul]

private def parameterRows : Array ℕ := #[
  0x86666668888ccc, 0xecccccc8888666, 0x8cc666688886c6, 0x86666cc8888c66,
  0xe888888bbbb8e8, 0x888882eb55b888, 0x888888855bb888, 0x8888888b55b888,
  0xe888888bbbb88e, 0x82e88885b5b888, 0x8882e8855bb888, 0x88888885b5b888,
  0xe888888bbbbe88]

private def parameterCoefficient (j : Fin 13) (a : Fin 14) : ℤ :=
  (((parameterRows[j.val]! >>> (4*a.val)) % 16 : ℕ) : ℤ)-8

private theorem parameterCoefficient_eq (j : Fin 13) (a : Fin 14) :
    parameterCoefficient j a = parametersTimesTwelve (basis a) j := by
  revert a
  fin_cases j <;> decide +kernel

private def constantRow : Fin 14 → ℤ :=
  open scoped Matrix in ![2,2,2,3,3,3,3,2,2,2,2,2,2,6]

private theorem constantRow_eq (a : Fin 14) : constantRow a = constantTimesTwelve (basis a) := by
  revert a
  decide +kernel

def parameterCode (axes : Fin s → Fin 13) (j : Fin 13) : Expr (s+1) 1 :=
  affineCode axes (parameterCoefficient j)

theorem eval_parameterCode (axes : Fin s → Fin 13) (x : Fin (s+1) → R) (j : Fin 13) :
    (parameterCode axes j).eval x = parametersTimesTwelve (homogeneousGap axes x) j :=
  eval_affineCode axes _ x ((LinearMap.proj j).comp parametersLinear)
    (fun a => by rw [parameterCoefficient_eq]; exact parameters_cast (basis a) j)

private def sourceCoefficient (m : Fin 105) (a : Fin 14) : ℤ :=
  let r := cachedRows[m.val]!
  Fin.lastCases (rowBase r) (fun j => (rowAxes r)[j.val]!) a

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem source_header (m : Fin 105) :
    rowBase cachedRows[m.val]! = extend (basis (Fin.last 13)) m ∧
    rowHeight cachedRows[m.val]! = extend (ones : Fin 14 → ℤ) m := by
  revert m
  decide +kernel

private theorem sourceCoefficient_eq (m : Fin 105) (a : Fin 14) :
    sourceCoefficient m a = extend (basis a) m := by
  refine Fin.lastCases ?_ (fun j => ?_) a
  · exact (source_header m).1
  · have he : basis j.castSucc = fun i => ordinaryInt j (basisIndex i) := by
      funext i
      simp [basis]
    simpa only [sourceCoefficient, Fin.lastCases_castSucc, he] using
      GaleEvaluationCorrect.ordinary_matching j m

private def centeredCoefficient (m : Fin 105) (a : Fin 14) : ℤ :=
  12 * sourceCoefficient m a - constantRow a * rowHeight cachedRows[m.val]!

private theorem centeredCoefficient_eq (m : Fin 105) (a : Fin 14) :
    centeredCoefficient m a = extend (chart (parametersTimesTwelve (basis a))) m := by
  let g := basis a
  have he : chart (parametersTimesTwelve g) = (12:ℤ) • g-constantTimesTwelve g • ones := by
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one]
    linarith only [GaleFourierChart.recover_timesTwelve g j]
  rw [centeredCoefficient, sourceCoefficient_eq, constantRow_eq, (source_header m).2]
  change _ = extend (chart (parametersTimesTwelve g)) m
  rw [he]
  change _ = extendLinear m ((12:ℤ) • g-constantTimesTwelve g • ones)
  simp only [map_sub, map_smul, smul_eq_mul]
  rfl

def centeredCode (axes : Fin s → Fin 13) (m : Fin 105) : Expr (s+1) 1 :=
  affineCode axes (centeredCoefficient m)

theorem eval_centeredCode (axes : Fin s → Fin 13) (x : Fin (s+1) → R) (m : Fin 105) :
    (centeredCode axes m).eval x = extend (chart (parametersTimesTwelve (homogeneousGap axes x))) m := by
  apply eval_affineCode axes _ x ((extendLinear m).comp (chartLinear.comp parametersLinear))
  intro a
  rw [centeredCoefficient_eq, extend_cast]
  have h : (fun j => ((chart (parametersTimesTwelve (basis a)) j : ℤ) : R)) =
      chart (parametersTimesTwelve (fun j => (basis a j : R))) := by
    funext j
    rw [chart_cast, funext (parameters_cast (basis a))]
  rw [h]
  rfl

def selectedCode (axes : Fin s → Fin 13) : Expr (s+1) 1 := affineCode axes (sourceCoefficient 2)

theorem eval_selectedCode (axes : Fin s → Fin 13) (x : Fin (s+1) → R) :
    (selectedCode axes).eval x = extend (homogeneousGap axes x) 2 := by
  apply eval_affineCode axes _ x (extendLinear 2)
  intro a
  rw [sourceCoefficient_eq, extend_cast]
  rfl

def sectionNumerator (axes : Fin s → Fin 13) : Expr (s+1) 10 :=
  numeratorCode (parameterCode axes) (centeredCode axes)

theorem eval_sectionNumerator (axes : Fin s → Fin 13) (x : Fin (s+1) → R) :
    (sectionNumerator axes).eval x = numerator (homogeneousGap axes x) := by
  have h : (fun j => (parameterCode axes j).eval x) = parametersTimesTwelve (homogeneousGap axes x) :=
    funext (eval_parameterCode axes x)
  have hcenter (j : Fin 105) : (centeredCode axes j).eval x = extend (chart (fun i => (parameterCode axes i).eval x)) j := by
    rw [h, eval_centeredCode]
  rw [sectionNumerator, eval_numeratorCode _ _ _ hcenter, h, numerator]

theorem eval_sectionNumerator_at (axes : Fin s → Fin 13) (x : Fin s → R) :
    (sectionNumerator axes).eval (Fin.snoc x 1) = numerator (sectionGap axes x) :=
  eval_sectionNumerator axes (Fin.snoc x 1)

end OMA.MDO4.GaleNumeratorSection

namespace OMA.MDO4.GaleCanonicalMatching

open scoped BigOperators

open BlockGapCoordinates (exceptionalInt ordinaryInt exceptional ordinary)

open GaleMatchingCoordinates (extend)

open SpectralMatching (basisIndex)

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

namespace OMA.MDO4.GaleCanonicalBudget

open scoped BigOperators

open BlockGapCoordinates (exceptional ordinary ordinaryCost expectation)

open BlockGapRelabel (Mat rankTwoGap)

open GaleIndexedQuartic (indexedQuartic)

open GaleMatchingCoordinates (extend)

open SevenContactTarget (positiveSupport)

open SpectralCubic (coordinates cubic ones quadratic)

open SpectralMatching (basisIndex)

open SpectralOrbit (Unitary4)

noncomputable def normalizedScores (x : Fin 13 → ℝ) (j : Fin 14) : ℝ :=
  exceptional (basisIndex j) + ∑ i, x i * ordinary i (basisIndex j)

end OMA.MDO4.GaleCanonicalBudget

namespace OMA.MDO4.SectionFactorization

open MvPolynomial PolynomialBounds SectionPolynomial

variable {s : ℕ}

def exponentBound (i : Fin s) : List (Term s) → ℕ
  | [] => 0
  | t :: l => max (t.powers i) (exponentBound i l)

private theorem powers_le (i : Fin s) (l : List (Term s)) (t : Term s) (ht : t ∈ l) :
    t.powers i ≤ exponentBound i l := by
  induction l with
  | nil => simp at ht
  | cons u l ih =>
    rcases List.mem_cons.mp ht with rfl | hm
    · exact le_max_left _ _
    · exact (ih hm).trans (le_max_right _ _)

theorem degree_le_exponentBound (i : Fin s) (l : List (Term s)) :
    (polynomial l).degreeOf i ≤ exponentBound i l :=
  degreeOf_polynomial_le l i _ (powers_le i l)

end OMA.MDO4.SectionFactorization

namespace OMA.MDO4.GaleNumeratorBudget

open scoped BigOperators

open BlockGapCoordinates (exceptional ordinary ordinaryCost expectation)

open BlockGapRelabel (Mat rankTwoGap)

open BudgetSymmetry (BudgetOn)

open GaleCanonicalBudget (normalizedScores)

open GaleHeightNumerator (numerator)

open GaleMatchingCoordinates (extend)

open GaleNumeratorSection (sectionGap)

open SectionPolynomial (Term value)

open SevenContactTarget (positiveSupport)

open SpectralCubic (coordinates)

open SpectralMatching (basisIndex)

open SpectralOrbit (Unitary4)

variable {s : ℕ}

def SectionIdentity (axes : Fin s → Fin 13) (q : (Fin s → ℝ) → ℝ) : Prop :=
  ∀ y, numerator (sectionGap axes y) = (-12:ℝ)*12^10*extend (sectionGap axes y) 2*q y

private theorem restrict_sum (axes : Fin s ↪ Fin 13) (x : Fin 13 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : positiveSupport x ⊆ Finset.univ.map axes) (f : Fin 13 → ℝ) :
    (∑ i, x i*f i) = ∑ a, x (axes a)*f (axes a) := by
  classical
  calc
    _ = ∑ i ∈ Finset.univ.map axes, x i*f i := by
      apply Eq.symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hn : ¬ 0 < x i := fun h => hi (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      rw [le_antisymm (le_of_not_gt hn) (hx i), zero_mul]
    _ = _ := Finset.sum_map _ _ _

private theorem restrict_gap (axes : Fin s ↪ Fin 13) (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : positiveSupport x ⊆ Finset.univ.map axes) :
    sectionGap axes (x ∘ axes) = normalizedScores x := by
  funext j
  rw [GaleNumeratorSection.sectionGap_apply, normalizedScores,
    restrict_sum axes x hx hs (fun a => ordinary a (basisIndex j))]
  rfl

theorem zero_of_realized (axes : Fin s ↪ Fin 13) {q : (Fin s → ℝ) → ℝ}
    (hid : SectionIdentity axes q) (A : Mat) (hA : A.rank ≤ 2) (M μ : ℝ) (hμ : 0 < μ)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : positiveSupport x ⊆ Finset.univ.map axes)
    (hg : ∀ p, rankTwoGap A M p = μ*(exceptional p+∑ i, x i*ordinary i p)) :
    q (x ∘ axes) = 0 := by
  have he := restrict_gap axes x hx hs
  obtain ⟨B,hB,hscore⟩ := GaleIndexedGap.exists_normalized A hA M μ hμ.ne' (normalizedScores x)
    (fun j => hg (basisIndex j))
  have hz := GaleHeightNumerator.numerator_zero_of_rank_two B hB _ _ hscore
  rw [← he, hid] at hz
  have hsign : extend (sectionGap axes (x ∘ axes)) 2 < 0 := by
    rw [he]
    exact GaleCanonicalMatching.canonical_neg x hx
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hsign.ne)

theorem budgetOn_of_excluded (axes : Fin s ↪ Fin 13) {S : Finset (Fin 13)}
    (hs : S ⊆ Finset.univ.map axes) {q : (Fin s → ℝ) → ℝ} (hid : SectionIdentity axes q)
    (hn : ∀ (U : Unitary4) (B : Mat) (m : ℝ) (y : Fin s → ℝ), B.rank ≤ 2 →
      (∀ a, 0 ≤ y a) → (∀ a, axes a ∈ S → 0 < y a) →
      (∑ a, y a*ordinaryCost (weight U) (axes a)) < -expectation (weight U) exceptional →
      (∀ p, (SpectralCubic.products B p).re = m-(exceptional p+∑ a, y a*ordinary (axes a) p)) →
      q y = 0 → False) : BudgetOn S := by
  intro U A M μ x hA hμ hx hg hsupport _
  apply le_of_not_gt
  intro hc
  have hsub := hsupport.symm ▸ hs
  rw [restrict_sum axes x hx hsub] at hc
  let B : Mat := Matrix.diagonal (fun i : Fin 4 => if i = 0 then ((μ⁻¹ : ℝ) : ℂ) else 1) * A
  refine hn U B (M/μ) (x ∘ axes) ((Matrix.rank_mul_le_right _ _).trans hA) (fun a => hx _) ?_
    hc ?_ (zero_of_realized axes hid A hA M μ hμ x hx hsub hg)
  · intro a ha
    exact (Finset.mem_filter.mp (hsupport.symm ▸ ha : axes a ∈ positiveSupport x)).2
  · intro p
    have hp := hg p
    change M-(SpectralCubic.products A p).re = _ at hp
    rw [restrict_sum axes x hx hsub] at hp
    have he : SpectralCubic.products B p = ((μ⁻¹ : ℝ) : ℂ)*SpectralCubic.products A p := by
      simp [B,SpectralCubic.products,Matrix.diagonal_mul,Fin.prod_univ_four,mul_assoc]
    rw [he]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Function.comp_apply]
    field_simp [hμ.ne']
    linarith only [hp]

end OMA.MDO4.GaleNumeratorBudget

namespace OMA.MDO4.PrincipalDenseCoded

open scoped BigOperators Matrix

open BlockGapCoordinates (ordinaryCost)

open BlockGapRelabel (Mat)

open BudgetSymmetry (BudgetOn)

open CanonicalContactNormalization (ray mean_ray)

open PrincipalPairClosed (RawGap rawGap_iff)

open SevenContactTarget (positiveSupport)

open SpectralOrbit (Unitary4)

def code (S : Finset (Fin 13)) : ℕ := ∑ i ∈ S, (2 : ℕ) ^ (12 - i.val)

private def reverseIndex : Fin 13 ↪ ℕ := Fin.revPerm.toEmbedding.trans Fin.valEmbedding

private theorem code_sum (S : Finset (Fin 13)) :
    code S = ∑ j ∈ S.map reverseIndex, (2 : ℕ)^j := by
  rw [Finset.sum_map, code]
  apply Finset.sum_congr rfl
  intro j _
  simp [reverseIndex, Fin.val_rev]

private theorem code_bitIndices (S : Finset (Fin 13)) :
    (code S).bitIndices.toFinset = S.map reverseIndex := by
  rw [code_sum]
  exact Finset.toFinset_bitIndices_sum_two_pow _

theorem code_injective : Function.Injective code := by
  intro S T h
  apply Finset.map_injective reverseIndex
  simpa only [code_bitIndices] using congrArg (fun m : ℕ => m.bitIndices.toFinset) h

def Raw (codes : List ℕ) : Prop :=
  ∀ (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 → 0 < μ → (∀ i, 0 ≤ x i) → RawGap A M μ x →
    (∑ s, ray s * weight V s) < 0 → code (positiveSupport x) ∈ codes →
    -(∑ s, ray s * weight V s) ≤ ∑ i, x i * ordinaryCost (weight V) i

theorem use_budget {S : Finset (Fin 13)} (hb : BudgetOn S)
    (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i) (hg : RawGap A M μ x)
    (hn : (∑ s, ray s * weight V s) < 0) (hs : code (positiveSupport x) = code S) :
    -(∑ s, ray s * weight V s) ≤ ∑ i, x i * ordinaryCost (weight V) i := by
  rw [← mean_ray V] at hn ⊢
  exact hb V A M μ x hA hμ hx ((rawGap_iff A M μ x).mp hg) (code_injective hs) hn

end OMA.MDO4.PrincipalDenseCoded

namespace OMA.MDO4.GaleNumeratorSection

open scoped BigOperators

open GaleHeightNumerator (numerator)

open GaleMatchingCoordinates (extend)

open GalePackedHomogeneous (Expr checkShifted)

variable {s n : ℕ} {R : Type*} [CommRing R]

private def physicalWord (t : SectionPolynomial.Term s) : List (Fin (s+1)) :=
  (List.finRange s).flatMap fun i => List.replicate (t.powers i) i.castSucc

private def padWord (rest : Fin n) : (d : ℕ) → List (Fin n) → Expr n d
  | 0, _ => .constant 1
  | d+1, l => (padWord rest d l.tail).mul (.var (l.headD rest))

private theorem eval_padWord (rest : Fin n) (x : Fin n → R) (hx : x rest=1)
    (d : ℕ) (l : List (Fin n)) (hl : l.length ≤ d) :
    (padWord rest d l).eval x = (l.map x).prod := by
  induction d generalizing l with
  | zero =>
      have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
      simp [hnil, padWord]
  | succ d ih =>
      cases l with
      | nil => simp [padWord, ih [] (by simp), hx]
      | cons i l =>
          have htail : l.length ≤ d := Nat.le_of_succ_le_succ hl
          simp [padWord, ih _ htail, mul_comm]

private theorem eval_physicalWord (t : SectionPolynomial.Term s) (x : Fin s → R) :
    ((physicalWord t).map (Fin.snoc x 1)).prod = ∏ i, x i ^ t.powers i := by
  have h (l : List (Fin s)) :
      ((l.flatMap (fun i => List.replicate (t.powers i) i.castSucc)).map (Fin.snoc x 1)).prod =
        (l.map fun i => x i ^ t.powers i).prod := by
    induction l with
    | nil => rfl
    | cons i l ih =>
        simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
          List.prod_replicate, Fin.snoc_castSucc, List.map_cons, List.prod_cons, ih]
  simpa only [physicalWord, ← List.prod_toFinset _ (List.nodup_finRange _), List.toFinset_finRange] using
    h (List.finRange s)

private def totalDegree (t : SectionPolynomial.Term s) : ℕ := ((List.finRange s).map t.powers).sum

private theorem physicalWord_length (t : SectionPolynomial.Term s) : (physicalWord t).length = totalDegree t := by
  unfold physicalWord totalDegree
  generalize List.finRange s = l
  induction l with
  | nil => rfl
  | cons i l ih => simp [List.flatMap_cons, ih]

def fitsDegree (terms : List (SectionPolynomial.Term s)) : Bool :=
  terms.all fun t => decide (totalDegree t ≤ 9)

private def tableCode (terms : List (SectionPolynomial.Term s)) : Expr (s+1) 9 :=
  (terms.map fun t => t.coefficient • padWord (Fin.last s) 9 (physicalWord t)).sum

private theorem eval_tableCode (terms : List (SectionPolynomial.Term s)) (hd : fitsDegree terms = true)
    (x : Fin s → R) : (tableCode terms).eval (Fin.snoc x 1) = SectionPolynomial.value x terms := by
  induction terms with
  | nil => simp [tableCode, SectionPolynomial.value]
  | cons t ts ih =>
      have h₀ : (physicalWord t).length ≤ 9 := by
        rw [physicalWord_length]
        exact of_decide_eq_true ((List.all_eq_true.mp hd) t (by simp))
      have h₁ : fitsDegree ts = true := List.all_eq_true.mpr
        (fun u hu => (List.all_eq_true.mp hd) u (List.mem_cons_of_mem _ hu))
      simp only [tableCode, List.map_cons, List.sum_cons, Expr.eval_add, Expr.eval_scale,
        SectionPolynomial.value,
        eval_padWord (Fin.last s) (Fin.snoc x 1) (Fin.snoc_last _ _) _ _ h₀, eval_physicalWord]
      exact congrArg (fun z => (t.coefficient : R)*(∏ i, x i ^ t.powers i)+z) (ih h₁)

def comparison (axes : Fin s → Fin 13) (terms : List (SectionPolynomial.Term s)) : Expr (s+1) 10 :=
  ((-12:ℤ)*12^10) • ((selectedCode axes).mul (tableCode terms))

def comparisonMass (axes : Fin s → Fin 13) (terms : List (SectionPolynomial.Term s)) : ℕ :=
  ((-12:ℤ)*12^10).natAbs*((selectedCode axes).mass*SectionPolynomial.mass terms)

private theorem padWord_mass (rest : Fin n) (d : ℕ) (l : List (Fin n)) : (padWord rest d l).mass = 1 := by
  induction d generalizing l with
  | zero => rfl
  | succ d ih =>
      change (padWord rest d l.tail).mass*1 = 1
      rw [mul_one, ih]

private theorem tableCode_mass (terms : List (SectionPolynomial.Term s)) :
    (tableCode terms).mass = SectionPolynomial.mass terms := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
      change t.coefficient.natAbs*(padWord (Fin.last s) 9 (physicalWord t)).mass+(tableCode ts).mass = _
      rw [padWord_mass, mul_one, ih]
      rfl

theorem comparisonMass_eq (axes : Fin s → Fin 13) (terms : List (SectionPolynomial.Term s)) :
    comparisonMass axes terms = (comparison axes terms).mass := by
  change _ = ((-12:ℤ)*12^10).natAbs*((selectedCode axes).mass*(tableCode terms).mass)
  rw [tableCode_mass]
  rfl

theorem eval_comparison (axes : Fin s → Fin 13) (terms : List (SectionPolynomial.Term s))
    (hd : fitsDegree terms = true) (x : Fin s → R) : (comparison axes terms).eval (Fin.snoc x 1) =
    (-12:R)*12^10*extend (sectionGap axes x) 2*SectionPolynomial.value x terms := by
  simp only [comparison, Expr.eval_scale, Expr.eval_mul, eval_tableCode _ hd, eval_selectedCode,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat, sectionGap]
  ring

def integerPoint (w : Fin (s+1) → ℕ) (bits : ℕ) (i : Fin s) : ℤ :=
  Nat.shiftLeft 1 (bits*w i.castSucc)

private def encodedExponent (w : Fin (s+1) → ℕ) (t : SectionPolynomial.Term s) : ℕ :=
  ((List.finRange s).map fun i => w i.castSucc * t.powers i).sum

def encodedTableValue (w : Fin (s+1) → ℕ) (bits : ℕ) : List (SectionPolynomial.Term s) → ℤ
  | [] => 0
  | t :: ts => t.coefficient * (Nat.shiftLeft 1 (bits*encodedExponent w t) : ℕ) +
    encodedTableValue w bits ts

private theorem shift_eq_pow (n : ℕ) : ((Nat.shiftLeft 1 n : ℕ) : ℤ) = (2:ℤ)^n := by
  change ((1 <<< n : ℕ) : ℤ) = (2:ℤ)^n
  rw [Nat.shiftLeft_eq, one_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem encodedTableValue_eq (w : Fin (s+1) → ℕ) (bits : ℕ) (ts : List (SectionPolynomial.Term s)) :
    encodedTableValue w bits ts = SectionPolynomial.value (integerPoint w bits) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      have hindex : encodedExponent w t = ∑ i, w i.castSucc * t.powers i := by
        simp only [encodedExponent, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
      simp only [SectionPolynomial.value, encodedTableValue, ih, integerPoint, shift_eq_pow,
        Int.cast_id, hindex, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, ← pow_mul, Nat.mul_assoc]

end OMA.MDO4.GaleNumeratorSection

namespace OMA.MDO4.GaleNumeratorSection

open GaleCubicHeight (heightCoefficient slopes)

open GaleFourierChart (actualSlope chart parametersTimesTwelve)

open GaleHeightNumerator (numerator chartNumerator halfQuadratic height middle leading chartCoefficient)

open GaleIndexedQuartic (rectangleValues cells)

open GaleMatchingCoordinates (extend)

open GalePackedHomogeneous (Expr checkShifted)

private def withInt {α : Type*} (z : ℤ) (f : ℤ → α) : α :=
  match z with
  | .ofNat n => f (.ofNat n)
  | .negSucc n => f (.negSucc n)

private theorem withInt_eq {α : Type*} (z : ℤ) (f : ℤ → α) : withInt z f = f z := by
  cases z <;> rfl

private def withNat {α : Type*} (a : ℕ) (f : ℕ → α) : α :=
  match a with
  | 0 => f 0
  | n+1 => f (n+1)

private theorem withNat_eq {α : Type*} (a : ℕ) (f : ℕ → α) : withNat a f = f a := by
  cases a <;> rfl

private def withVector {α β : Type*} (force : β → (β → α) → α) :
    (n : ℕ) → (Fin n → β) → ((Fin n → β) → α) → α
  | 0, v, f => f v
  | n+1, v, f => force (v 0) fun t => withVector force n (v ∘ Fin.succ) fun w => f (Fin.cons t w)

private theorem withVector_eq {α β : Type*} (force : β → (β → α) → α)
    (hf : ∀ a f, force a f = f a) (n : ℕ) (v : Fin n → β) (f : (Fin n → β) → α) :
    withVector force n v f = f v := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [withVector, hf, ih]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp

def fastMass {s : ℕ} (axes : Fin s → Fin 13) : ℕ :=
  withVector withNat 13 (fun i => (parameterCode axes i).mass) fun u =>
  withVector withNat 105 (fun i => (centeredCode axes i).mass) fun m =>
  withVector withNat 35 (rectangleMass m) fun r =>
  withVector withNat 35 (slopeMass m) fun v =>
    numeratorMassOfRectangles u r v

theorem fastMass_eq {s : ℕ} (axes : Fin s → Fin 13) : fastMass axes = (sectionNumerator axes).mass := by
  simp only [fastMass, withVector_eq _ withNat_eq, sectionNumerator, mass_numeratorCode, numeratorMass]

private def rect (scores : Fin 105 → ℤ) (i : Fin 35) : ℤ :=
  let m := scores ∘ cells i
  m 1*m 2-m 0*m 3

private def slope (scores : Fin 105 → ℤ) (i : Fin 35) : ℤ :=
  if (9 ≤ i.val && i.val ≤ 14) || (19 ≤ i.val && i.val ≤ 30) then scores (cells i 0) else 0

def fastNumerator {s : ℕ} (axes : Fin s → Fin 13) (x : Fin s → ℤ) : ℤ :=
  withVector withInt (s+1) (Fin.snoc x 1) fun input =>
  withVector withInt 13 (fun i => (parameterCode axes i).eval input) fun u =>
  withVector withInt 105 (fun i => (centeredCode axes i).eval input) fun m =>
  withVector withInt 35 (rect m) fun r =>
  withVector withInt 35 (slope m) fun v =>
  withInt (halfQuadratic u) fun k =>
  withInt (height u) fun h =>
    k*heightCoefficient r v 0+h*heightCoefficient r v 1+h^2*middle u+h^3*leading u

theorem fastNumerator_eq {s : ℕ} (axes : Fin s → Fin 13) (x : Fin s → ℤ) :
    fastNumerator axes x = numerator (sectionGap axes x) := by
  let u := parametersTimesTwelve (sectionGap axes x)
  have hr : rect (extend (chart u)) = rectangleValues (chart u) := rfl
  have hv : slope (extend (chart u)) = slopes (u 0) (u 1) (u 2) (u 3) := by
    change actualSlope (chart u) = _
    exact funext (GaleFourierChart.actualSlope_chart u)
  simp only [fastNumerator, withVector_eq _ withInt_eq, withInt_eq, eval_parameterCode, eval_centeredCode]
  change halfQuadratic u * heightCoefficient (rect (extend (chart u))) (slope (extend (chart u))) 0 +
    height u * heightCoefficient (rect (extend (chart u))) (slope (extend (chart u))) 1 +
    height u^2*middle u+height u^3*leading u = chartNumerator u
  rw [hr, hv, chartNumerator, chartCoefficient, chartCoefficient]

def fastCheck {s : ℕ} (axes : Fin s → Fin 13) (terms : List (SectionPolynomial.Term s))
    (w : Fin (s+1) → ℕ) (bits : ℕ) : Bool :=
  let x := integerPoint w bits
  decide (fastNumerator axes x = (-12:ℤ)*12^10*(selectedCode axes).eval (Fin.snoc x 1)*
    encodedTableValue w bits terms)

theorem checkShifted_of_fastCheck {s : ℕ} (axes : Fin s → Fin 13)
    (terms : List (SectionPolynomial.Term s)) (w : Fin (s+1) → ℕ) (bits : ℕ)
    (hw : w (Fin.last s)=0) (hd : fitsDegree terms = true)
    (hm : (sectionNumerator axes).mass+(comparison axes terms).mass < 2^bits)
    (h : fastCheck axes terms w bits = true) :
    checkShifted w bits (sectionNumerator axes) (comparison axes terms) = true := by
  have hp : (fun i => ((Nat.shiftLeft 1 (bits*w i) : ℕ) : ℤ)) = Fin.snoc (integerPoint w bits) 1 := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [hw]
    · simp only [Fin.snoc_castSucc, integerPoint]
  simp only [GalePackedHomogeneous.checkShifted, Bool.and_eq_true, decide_eq_true_eq, hp]
  refine ⟨hm, ?_⟩
  rw [eval_sectionNumerator_at, eval_comparison _ _ hd]
  simp only [fastCheck, decide_eq_true_eq, fastNumerator_eq, eval_selectedCode, encodedTableValue_eq] at h
  exact h

end OMA.MDO4.GaleNumeratorSection

namespace OMA.MDO4.SixSectionData

private def axisOrder : Fin 103 → Fin 6 → Fin 13 := fun j => if j = 87 then ![0,7,8,9,10,11] else if j = 88 then ![0,7,8,9,11,12] else ![3,7,8,9,10,11]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem axisOrder_injective : ∀ j, Function.Injective (axisOrder j) := by
  decide +kernel

def axes (j : Fin 103) : Fin 6 ↪ Fin 13 := ⟨axisOrder j, axisOrder_injective j⟩

private def row87 : List (SectionPolynomial.Term 6) := [
  ⟨1, ![0,0,0,0,0,0]⟩,
  ⟨2, ![0,0,0,0,0,1]⟩,
  ⟨1, ![0,0,0,0,0,2]⟩,
  ⟨2, ![0,0,0,0,1,0]⟩,
  ⟨4, ![0,0,0,0,1,1]⟩,
  ⟨2, ![0,0,0,0,1,2]⟩,
  ⟨1, ![0,0,0,0,2,0]⟩,
  ⟨2, ![0,0,0,0,2,1]⟩,
  ⟨1, ![0,0,0,0,2,2]⟩,
  ⟨2, ![0,0,0,1,0,0]⟩,
  ⟨4, ![0,0,0,1,0,1]⟩,
  ⟨2, ![0,0,0,1,0,2]⟩,
  ⟨4, ![0,0,0,1,1,0]⟩,
  ⟨8, ![0,0,0,1,1,1]⟩,
  ⟨4, ![0,0,0,1,1,2]⟩,
  ⟨2, ![0,0,0,1,2,0]⟩,
  ⟨4, ![0,0,0,1,2,1]⟩,
  ⟨2, ![0,0,0,1,2,2]⟩,
  ⟨1, ![0,0,0,2,0,0]⟩,
  ⟨2, ![0,0,0,2,0,1]⟩,
  ⟨1, ![0,0,0,2,0,2]⟩,
  ⟨2, ![0,0,0,2,1,0]⟩,
  ⟨4, ![0,0,0,2,1,1]⟩,
  ⟨2, ![0,0,0,2,1,2]⟩,
  ⟨1, ![0,0,0,2,2,0]⟩,
  ⟨2, ![0,0,0,2,2,1]⟩,
  ⟨1, ![0,0,0,2,2,2]⟩,
  ⟨2, ![0,0,1,0,0,0]⟩,
  ⟨4, ![0,0,1,0,0,1]⟩,
  ⟨2, ![0,0,1,0,0,2]⟩,
  ⟨4, ![0,0,1,0,1,0]⟩,
  ⟨8, ![0,0,1,0,1,1]⟩,
  ⟨4, ![0,0,1,0,1,2]⟩,
  ⟨2, ![0,0,1,0,2,0]⟩,
  ⟨4, ![0,0,1,0,2,1]⟩,
  ⟨2, ![0,0,1,0,2,2]⟩,
  ⟨4, ![0,0,1,1,0,0]⟩,
  ⟨6, ![0,0,1,1,0,1]⟩,
  ⟨2, ![0,0,1,1,0,2]⟩,
  ⟨8, ![0,0,1,1,1,0]⟩,
  ⟨12, ![0,0,1,1,1,1]⟩,
  ⟨4, ![0,0,1,1,1,2]⟩,
  ⟨4, ![0,0,1,1,2,0]⟩,
  ⟨6, ![0,0,1,1,2,1]⟩,
  ⟨2, ![0,0,1,1,2,2]⟩,
  ⟨2, ![0,0,1,2,0,0]⟩,
  ⟨2, ![0,0,1,2,0,1]⟩,
  ⟨4, ![0,0,1,2,1,0]⟩,
  ⟨4, ![0,0,1,2,1,1]⟩,
  ⟨2, ![0,0,1,2,2,0]⟩,
  ⟨2, ![0,0,1,2,2,1]⟩,
  ⟨1, ![0,0,2,0,0,0]⟩,
  ⟨2, ![0,0,2,0,0,1]⟩,
  ⟨1, ![0,0,2,0,0,2]⟩,
  ⟨2, ![0,0,2,0,1,0]⟩,
  ⟨4, ![0,0,2,0,1,1]⟩,
  ⟨2, ![0,0,2,0,1,2]⟩,
  ⟨1, ![0,0,2,0,2,0]⟩,
  ⟨2, ![0,0,2,0,2,1]⟩,
  ⟨1, ![0,0,2,0,2,2]⟩,
  ⟨2, ![0,0,2,1,0,0]⟩,
  ⟨2, ![0,0,2,1,0,1]⟩,
  ⟨4, ![0,0,2,1,1,0]⟩,
  ⟨4, ![0,0,2,1,1,1]⟩,
  ⟨2, ![0,0,2,1,2,0]⟩,
  ⟨2, ![0,0,2,1,2,1]⟩,
  ⟨1, ![0,0,2,2,0,0]⟩,
  ⟨2, ![0,0,2,2,1,0]⟩,
  ⟨1, ![0,0,2,2,2,0]⟩,
  ⟨2, ![0,1,0,0,0,0]⟩,
  ⟨4, ![0,1,0,0,0,1]⟩,
  ⟨2, ![0,1,0,0,0,2]⟩,
  ⟨4, ![0,1,0,0,1,0]⟩,
  ⟨6, ![0,1,0,0,1,1]⟩,
  ⟨2, ![0,1,0,0,1,2]⟩,
  ⟨2, ![0,1,0,0,2,0]⟩,
  ⟨2, ![0,1,0,0,2,1]⟩,
  ⟨4, ![0,1,0,1,0,0]⟩,
  ⟨8, ![0,1,0,1,0,1]⟩,
  ⟨4, ![0,1,0,1,0,2]⟩,
  ⟨8, ![0,1,0,1,1,0]⟩,
  ⟨12, ![0,1,0,1,1,1]⟩,
  ⟨4, ![0,1,0,1,1,2]⟩,
  ⟨4, ![0,1,0,1,2,0]⟩,
  ⟨4, ![0,1,0,1,2,1]⟩,
  ⟨2, ![0,1,0,2,0,0]⟩,
  ⟨4, ![0,1,0,2,0,1]⟩,
  ⟨2, ![0,1,0,2,0,2]⟩,
  ⟨4, ![0,1,0,2,1,0]⟩,
  ⟨6, ![0,1,0,2,1,1]⟩,
  ⟨2, ![0,1,0,2,1,2]⟩,
  ⟨2, ![0,1,0,2,2,0]⟩,
  ⟨2, ![0,1,0,2,2,1]⟩,
  ⟨4, ![0,1,1,0,0,0]⟩,
  ⟨8, ![0,1,1,0,0,1]⟩,
  ⟨4, ![0,1,1,0,0,2]⟩,
  ⟨8, ![0,1,1,0,1,0]⟩,
  ⟨12, ![0,1,1,0,1,1]⟩,
  ⟨4, ![0,1,1,0,1,2]⟩,
  ⟨4, ![0,1,1,0,2,0]⟩,
  ⟨4, ![0,1,1,0,2,1]⟩,
  ⟨8, ![0,1,1,1,0,0]⟩,
  ⟨12, ![0,1,1,1,0,1]⟩,
  ⟨4, ![0,1,1,1,0,2]⟩,
  ⟨14, ![0,1,1,1,1,0]⟩,
  ⟨12, ![0,1,1,1,1,1]⟩,
  ⟨6, ![0,1,1,1,2,0]⟩,
  ⟨-4, ![0,1,1,1,2,2]⟩,
  ⟨4, ![0,1,1,2,0,0]⟩,
  ⟨4, ![0,1,1,2,0,1]⟩,
  ⟨6, ![0,1,1,2,1,0]⟩,
  ⟨-4, ![0,1,1,2,1,2]⟩,
  ⟨2, ![0,1,1,2,2,0]⟩,
  ⟨-4, ![0,1,1,2,2,1]⟩,
  ⟨-4, ![0,1,1,2,2,2]⟩,
  ⟨2, ![0,1,2,0,0,0]⟩,
  ⟨4, ![0,1,2,0,0,1]⟩,
  ⟨2, ![0,1,2,0,0,2]⟩,
  ⟨4, ![0,1,2,0,1,0]⟩,
  ⟨6, ![0,1,2,0,1,1]⟩,
  ⟨2, ![0,1,2,0,1,2]⟩,
  ⟨2, ![0,1,2,0,2,0]⟩,
  ⟨2, ![0,1,2,0,2,1]⟩,
  ⟨4, ![0,1,2,1,0,0]⟩,
  ⟨4, ![0,1,2,1,0,1]⟩,
  ⟨6, ![0,1,2,1,1,0]⟩,
  ⟨-4, ![0,1,2,1,1,2]⟩,
  ⟨2, ![0,1,2,1,2,0]⟩,
  ⟨-4, ![0,1,2,1,2,1]⟩,
  ⟨-4, ![0,1,2,1,2,2]⟩,
  ⟨2, ![0,1,2,2,0,0]⟩,
  ⟨2, ![0,1,2,2,1,0]⟩,
  ⟨-4, ![0,1,2,2,1,1]⟩,
  ⟨-4, ![0,1,2,2,2,1]⟩,
  ⟨1, ![0,2,0,0,0,0]⟩,
  ⟨2, ![0,2,0,0,0,1]⟩,
  ⟨1, ![0,2,0,0,0,2]⟩,
  ⟨2, ![0,2,0,0,1,0]⟩,
  ⟨2, ![0,2,0,0,1,1]⟩,
  ⟨1, ![0,2,0,0,2,0]⟩,
  ⟨2, ![0,2,0,1,0,0]⟩,
  ⟨4, ![0,2,0,1,0,1]⟩,
  ⟨2, ![0,2,0,1,0,2]⟩,
  ⟨4, ![0,2,0,1,1,0]⟩,
  ⟨4, ![0,2,0,1,1,1]⟩,
  ⟨2, ![0,2,0,1,2,0]⟩,
  ⟨1, ![0,2,0,2,0,0]⟩,
  ⟨2, ![0,2,0,2,0,1]⟩,
  ⟨1, ![0,2,0,2,0,2]⟩,
  ⟨2, ![0,2,0,2,1,0]⟩,
  ⟨2, ![0,2,0,2,1,1]⟩,
  ⟨1, ![0,2,0,2,2,0]⟩,
  ⟨2, ![0,2,1,0,0,0]⟩,
  ⟨4, ![0,2,1,0,0,1]⟩,
  ⟨2, ![0,2,1,0,0,2]⟩,
  ⟨4, ![0,2,1,0,1,0]⟩,
  ⟨4, ![0,2,1,0,1,1]⟩,
  ⟨2, ![0,2,1,0,2,0]⟩,
  ⟨4, ![0,2,1,1,0,0]⟩,
  ⟨6, ![0,2,1,1,0,1]⟩,
  ⟨2, ![0,2,1,1,0,2]⟩,
  ⟨6, ![0,2,1,1,1,0]⟩,
  ⟨-4, ![0,2,1,1,1,2]⟩,
  ⟨2, ![0,2,1,1,2,0]⟩,
  ⟨-4, ![0,2,1,1,2,1]⟩,
  ⟨2, ![0,2,1,2,0,0]⟩,
  ⟨2, ![0,2,1,2,0,1]⟩,
  ⟨2, ![0,2,1,2,1,0]⟩,
  ⟨-4, ![0,2,1,2,1,1]⟩,
  ⟨-4, ![0,2,1,2,1,2]⟩,
  ⟨-4, ![0,2,1,2,2,1]⟩,
  ⟨1, ![0,2,2,0,0,0]⟩,
  ⟨2, ![0,2,2,0,0,1]⟩,
  ⟨1, ![0,2,2,0,0,2]⟩,
  ⟨2, ![0,2,2,0,1,0]⟩,
  ⟨2, ![0,2,2,0,1,1]⟩,
  ⟨1, ![0,2,2,0,2,0]⟩,
  ⟨2, ![0,2,2,1,0,0]⟩,
  ⟨2, ![0,2,2,1,0,1]⟩,
  ⟨2, ![0,2,2,1,1,0]⟩,
  ⟨-4, ![0,2,2,1,1,1]⟩,
  ⟨-4, ![0,2,2,1,1,2]⟩,
  ⟨-4, ![0,2,2,1,2,1]⟩,
  ⟨1, ![0,2,2,2,0,0]⟩,
  ⟨-4, ![0,2,2,2,1,1]⟩,
  ⟨1, ![1,0,0,0,0,0]⟩,
  ⟨2, ![1,0,0,0,0,1]⟩,
  ⟨1, ![1,0,0,0,0,2]⟩,
  ⟨2, ![1,0,0,0,1,0]⟩,
  ⟨4, ![1,0,0,0,1,1]⟩,
  ⟨2, ![1,0,0,0,1,2]⟩,
  ⟨1, ![1,0,0,0,2,0]⟩,
  ⟨2, ![1,0,0,0,2,1]⟩,
  ⟨1, ![1,0,0,0,2,2]⟩,
  ⟨2, ![1,0,0,1,0,0]⟩,
  ⟨4, ![1,0,0,1,0,1]⟩,
  ⟨2, ![1,0,0,1,0,2]⟩,
  ⟨4, ![1,0,0,1,1,0]⟩,
  ⟨10, ![1,0,0,1,1,1]⟩,
  ⟨6, ![1,0,0,1,1,2]⟩,
  ⟨2, ![1,0,0,1,2,0]⟩,
  ⟨6, ![1,0,0,1,2,1]⟩,
  ⟨4, ![1,0,0,1,2,2]⟩,
  ⟨1, ![1,0,0,2,0,0]⟩,
  ⟨2, ![1,0,0,2,0,1]⟩,
  ⟨1, ![1,0,0,2,0,2]⟩,
  ⟨2, ![1,0,0,2,1,0]⟩,
  ⟨6, ![1,0,0,2,1,1]⟩,
  ⟨4, ![1,0,0,2,1,2]⟩,
  ⟨1, ![1,0,0,2,2,0]⟩,
  ⟨4, ![1,0,0,2,2,1]⟩,
  ⟨3, ![1,0,0,2,2,2]⟩,
  ⟨2, ![1,0,1,0,0,0]⟩,
  ⟨4, ![1,0,1,0,0,1]⟩,
  ⟨2, ![1,0,1,0,0,2]⟩,
  ⟨4, ![1,0,1,0,1,0]⟩,
  ⟨8, ![1,0,1,0,1,1]⟩,
  ⟨4, ![1,0,1,0,1,2]⟩,
  ⟨2, ![1,0,1,0,2,0]⟩,
  ⟨4, ![1,0,1,0,2,1]⟩,
  ⟨2, ![1,0,1,0,2,2]⟩,
  ⟨4, ![1,0,1,1,0,0]⟩,
  ⟨6, ![1,0,1,1,0,1]⟩,
  ⟨2, ![1,0,1,1,0,2]⟩,
  ⟨10, ![1,0,1,1,1,0]⟩,
  ⟨20, ![1,0,1,1,1,1]⟩,
  ⟨10, ![1,0,1,1,1,2]⟩,
  ⟨6, ![1,0,1,1,2,0]⟩,
  ⟨14, ![1,0,1,1,2,1]⟩,
  ⟨8, ![1,0,1,1,2,2]⟩,
  ⟨2, ![1,0,1,2,0,0]⟩,
  ⟨2, ![1,0,1,2,0,1]⟩,
  ⟨6, ![1,0,1,2,1,0]⟩,
  ⟨12, ![1,0,1,2,1,1]⟩,
  ⟨4, ![1,0,1,2,1,2]⟩,
  ⟨4, ![1,0,1,2,2,0]⟩,
  ⟨10, ![1,0,1,2,2,1]⟩,
  ⟨4, ![1,0,1,2,2,2]⟩,
  ⟨1, ![1,0,2,0,0,0]⟩,
  ⟨2, ![1,0,2,0,0,1]⟩,
  ⟨1, ![1,0,2,0,0,2]⟩,
  ⟨2, ![1,0,2,0,1,0]⟩,
  ⟨4, ![1,0,2,0,1,1]⟩,
  ⟨2, ![1,0,2,0,1,2]⟩,
  ⟨1, ![1,0,2,0,2,0]⟩,
  ⟨2, ![1,0,2,0,2,1]⟩,
  ⟨1, ![1,0,2,0,2,2]⟩,
  ⟨2, ![1,0,2,1,0,0]⟩,
  ⟨2, ![1,0,2,1,0,1]⟩,
  ⟨6, ![1,0,2,1,1,0]⟩,
  ⟨10, ![1,0,2,1,1,1]⟩,
  ⟨4, ![1,0,2,1,1,2]⟩,
  ⟨4, ![1,0,2,1,2,0]⟩,
  ⟨8, ![1,0,2,1,2,1]⟩,
  ⟨4, ![1,0,2,1,2,2]⟩,
  ⟨1, ![1,0,2,2,0,0]⟩,
  ⟨4, ![1,0,2,2,1,0]⟩,
  ⟨4, ![1,0,2,2,1,1]⟩,
  ⟨3, ![1,0,2,2,2,0]⟩,
  ⟨4, ![1,0,2,2,2,1]⟩,
  ⟨2, ![1,1,0,0,0,0]⟩,
  ⟨4, ![1,1,0,0,0,1]⟩,
  ⟨2, ![1,1,0,0,0,2]⟩,
  ⟨4, ![1,1,0,0,1,0]⟩,
  ⟨6, ![1,1,0,0,1,1]⟩,
  ⟨2, ![1,1,0,0,1,2]⟩,
  ⟨2, ![1,1,0,0,2,0]⟩,
  ⟨2, ![1,1,0,0,2,1]⟩,
  ⟨4, ![1,1,0,1,0,0]⟩,
  ⟨8, ![1,1,0,1,0,1]⟩,
  ⟨4, ![1,1,0,1,0,2]⟩,
  ⟨10, ![1,1,0,1,1,0]⟩,
  ⟨20, ![1,1,0,1,1,1]⟩,
  ⟨10, ![1,1,0,1,1,2]⟩,
  ⟨6, ![1,1,0,1,2,0]⟩,
  ⟨12, ![1,1,0,1,2,1]⟩,
  ⟨4, ![1,1,0,1,2,2]⟩,
  ⟨2, ![1,1,0,2,0,0]⟩,
  ⟨4, ![1,1,0,2,0,1]⟩,
  ⟨2, ![1,1,0,2,0,2]⟩,
  ⟨6, ![1,1,0,2,1,0]⟩,
  ⟨14, ![1,1,0,2,1,1]⟩,
  ⟨8, ![1,1,0,2,1,2]⟩,
  ⟨4, ![1,1,0,2,2,0]⟩,
  ⟨10, ![1,1,0,2,2,1]⟩,
  ⟨4, ![1,1,0,2,2,2]⟩,
  ⟨4, ![1,1,1,0,0,0]⟩,
  ⟨8, ![1,1,1,0,0,1]⟩,
  ⟨4, ![1,1,1,0,0,2]⟩,
  ⟨8, ![1,1,1,0,1,0]⟩,
  ⟨12, ![1,1,1,0,1,1]⟩,
  ⟨4, ![1,1,1,0,1,2]⟩,
  ⟨4, ![1,1,1,0,2,0]⟩,
  ⟨4, ![1,1,1,0,2,1]⟩,
  ⟨8, ![1,1,1,1,0,0]⟩,
  ⟨12, ![1,1,1,1,0,1]⟩,
  ⟨4, ![1,1,1,1,0,2]⟩,
  ⟨22, ![1,1,1,1,1,0]⟩,
  ⟨38, ![1,1,1,1,1,1]⟩,
  ⟨18, ![1,1,1,1,1,2]⟩,
  ⟨14, ![1,1,1,1,2,0]⟩,
  ⟨24, ![1,1,1,1,2,1]⟩,
  ⟨8, ![1,1,1,1,2,2]⟩,
  ⟨4, ![1,1,1,2,0,0]⟩,
  ⟨4, ![1,1,1,2,0,1]⟩,
  ⟨14, ![1,1,1,2,1,0]⟩,
  ⟨24, ![1,1,1,2,1,1]⟩,
  ⟨8, ![1,1,1,2,1,2]⟩,
  ⟨10, ![1,1,1,2,2,0]⟩,
  ⟨20, ![1,1,1,2,2,1]⟩,
  ⟨4, ![1,1,1,2,2,2]⟩,
  ⟨2, ![1,1,2,0,0,0]⟩,
  ⟨4, ![1,1,2,0,0,1]⟩,
  ⟨2, ![1,1,2,0,0,2]⟩,
  ⟨4, ![1,1,2,0,1,0]⟩,
  ⟨6, ![1,1,2,0,1,1]⟩,
  ⟨2, ![1,1,2,0,1,2]⟩,
  ⟨2, ![1,1,2,0,2,0]⟩,
  ⟨2, ![1,1,2,0,2,1]⟩,
  ⟨4, ![1,1,2,1,0,0]⟩,
  ⟨4, ![1,1,2,1,0,1]⟩,
  ⟨12, ![1,1,2,1,1,0]⟩,
  ⟨18, ![1,1,2,1,1,1]⟩,
  ⟨8, ![1,1,2,1,1,2]⟩,
  ⟨8, ![1,1,2,1,2,0]⟩,
  ⟨12, ![1,1,2,1,2,1]⟩,
  ⟨4, ![1,1,2,1,2,2]⟩,
  ⟨2, ![1,1,2,2,0,0]⟩,
  ⟨8, ![1,1,2,2,1,0]⟩,
  ⟨8, ![1,1,2,2,1,1]⟩,
  ⟨4, ![1,1,2,2,2,0]⟩,
  ⟨4, ![1,1,2,2,2,1]⟩,
  ⟨1, ![1,2,0,0,0,0]⟩,
  ⟨2, ![1,2,0,0,0,1]⟩,
  ⟨1, ![1,2,0,0,0,2]⟩,
  ⟨2, ![1,2,0,0,1,0]⟩,
  ⟨2, ![1,2,0,0,1,1]⟩,
  ⟨1, ![1,2,0,0,2,0]⟩,
  ⟨2, ![1,2,0,1,0,0]⟩,
  ⟨4, ![1,2,0,1,0,1]⟩,
  ⟨2, ![1,2,0,1,0,2]⟩,
  ⟨6, ![1,2,0,1,1,0]⟩,
  ⟨10, ![1,2,0,1,1,1]⟩,
  ⟨4, ![1,2,0,1,1,2]⟩,
  ⟨4, ![1,2,0,1,2,0]⟩,
  ⟨4, ![1,2,0,1,2,1]⟩,
  ⟨1, ![1,2,0,2,0,0]⟩,
  ⟨2, ![1,2,0,2,0,1]⟩,
  ⟨1, ![1,2,0,2,0,2]⟩,
  ⟨4, ![1,2,0,2,1,0]⟩,
  ⟨8, ![1,2,0,2,1,1]⟩,
  ⟨4, ![1,2,0,2,1,2]⟩,
  ⟨3, ![1,2,0,2,2,0]⟩,
  ⟨4, ![1,2,0,2,2,1]⟩,
  ⟨2, ![1,2,1,0,0,0]⟩,
  ⟨4, ![1,2,1,0,0,1]⟩,
  ⟨2, ![1,2,1,0,0,2]⟩,
  ⟨4, ![1,2,1,0,1,0]⟩,
  ⟨4, ![1,2,1,0,1,1]⟩,
  ⟨2, ![1,2,1,0,2,0]⟩,
  ⟨4, ![1,2,1,1,0,0]⟩,
  ⟨6, ![1,2,1,1,0,1]⟩,
  ⟨2, ![1,2,1,1,0,2]⟩,
  ⟨12, ![1,2,1,1,1,0]⟩,
  ⟨18, ![1,2,1,1,1,1]⟩,
  ⟨8, ![1,2,1,1,1,2]⟩,
  ⟨8, ![1,2,1,1,2,0]⟩,
  ⟨8, ![1,2,1,1,2,1]⟩,
  ⟨2, ![1,2,1,2,0,0]⟩,
  ⟨2, ![1,2,1,2,0,1]⟩,
  ⟨8, ![1,2,1,2,1,0]⟩,
  ⟨12, ![1,2,1,2,1,1]⟩,
  ⟨4, ![1,2,1,2,1,2]⟩,
  ⟨4, ![1,2,1,2,2,0]⟩,
  ⟨4, ![1,2,1,2,2,1]⟩,
  ⟨1, ![1,2,2,0,0,0]⟩,
  ⟨2, ![1,2,2,0,0,1]⟩,
  ⟨1, ![1,2,2,0,0,2]⟩,
  ⟨2, ![1,2,2,0,1,0]⟩,
  ⟨2, ![1,2,2,0,1,1]⟩,
  ⟨1, ![1,2,2,0,2,0]⟩,
  ⟨2, ![1,2,2,1,0,0]⟩,
  ⟨2, ![1,2,2,1,0,1]⟩,
  ⟨6, ![1,2,2,1,1,0]⟩,
  ⟨8, ![1,2,2,1,1,1]⟩,
  ⟨4, ![1,2,2,1,1,2]⟩,
  ⟨4, ![1,2,2,1,2,0]⟩,
  ⟨4, ![1,2,2,1,2,1]⟩,
  ⟨1, ![1,2,2,2,0,0]⟩,
  ⟨4, ![1,2,2,2,1,0]⟩,
  ⟨4, ![1,2,2,2,1,1]⟩,
  ⟨1, ![2,0,0,0,1,0]⟩,
  ⟨2, ![2,0,0,0,1,1]⟩,
  ⟨1, ![2,0,0,0,1,2]⟩,
  ⟨1, ![2,0,0,0,2,0]⟩,
  ⟨2, ![2,0,0,0,2,1]⟩,
  ⟨1, ![2,0,0,0,2,2]⟩,
  ⟨1, ![2,0,0,1,0,0]⟩,
  ⟨2, ![2,0,0,1,0,1]⟩,
  ⟨1, ![2,0,0,1,0,2]⟩,
  ⟨1, ![2,0,0,1,1,1]⟩,
  ⟨1, ![2,0,0,1,1,2]⟩,
  ⟨-1, ![2,0,0,1,2,0]⟩,
  ⟨-1, ![2,0,0,1,2,1]⟩,
  ⟨1, ![2,0,0,2,0,0]⟩,
  ⟨2, ![2,0,0,2,0,1]⟩,
  ⟨1, ![2,0,0,2,0,2]⟩,
  ⟨-1, ![2,0,0,2,1,0]⟩,
  ⟨-1, ![2,0,0,2,1,1]⟩,
  ⟨-2, ![2,0,0,2,2,0]⟩,
  ⟨-3, ![2,0,0,2,2,1]⟩,
  ⟨2, ![2,0,1,0,1,0]⟩,
  ⟨4, ![2,0,1,0,1,1]⟩,
  ⟨2, ![2,0,1,0,1,2]⟩,
  ⟨2, ![2,0,1,0,2,0]⟩,
  ⟨4, ![2,0,1,0,2,1]⟩,
  ⟨2, ![2,0,1,0,2,2]⟩,
  ⟨2, ![2,0,1,1,0,0]⟩,
  ⟨4, ![2,0,1,1,0,1]⟩,
  ⟨2, ![2,0,1,1,0,2]⟩,
  ⟨1, ![2,0,1,1,1,0]⟩,
  ⟨2, ![2,0,1,1,1,1]⟩,
  ⟨1, ![2,0,1,1,1,2]⟩,
  ⟨-1, ![2,0,1,1,2,0]⟩,
  ⟨-1, ![2,0,1,1,2,1]⟩,
  ⟨2, ![2,0,1,2,0,0]⟩,
  ⟨3, ![2,0,1,2,0,1]⟩,
  ⟨1, ![2,0,1,2,0,2]⟩,
  ⟨-1, ![2,0,1,2,1,0]⟩,
  ⟨-3, ![2,0,1,2,2,0]⟩,
  ⟨-4, ![2,0,1,2,2,1]⟩,
  ⟨1, ![2,0,2,0,1,0]⟩,
  ⟨2, ![2,0,2,0,1,1]⟩,
  ⟨1, ![2,0,2,0,1,2]⟩,
  ⟨1, ![2,0,2,0,2,0]⟩,
  ⟨2, ![2,0,2,0,2,1]⟩,
  ⟨1, ![2,0,2,0,2,2]⟩,
  ⟨1, ![2,0,2,1,0,0]⟩,
  ⟨2, ![2,0,2,1,0,1]⟩,
  ⟨1, ![2,0,2,1,0,2]⟩,
  ⟨1, ![2,0,2,1,1,0]⟩,
  ⟨1, ![2,0,2,1,1,1]⟩,
  ⟨1, ![2,0,2,2,0,0]⟩,
  ⟨1, ![2,0,2,2,0,1]⟩,
  ⟨2, ![2,1,0,0,1,0]⟩,
  ⟨4, ![2,1,0,0,1,1]⟩,
  ⟨2, ![2,1,0,0,1,2]⟩,
  ⟨2, ![2,1,0,0,2,0]⟩,
  ⟨3, ![2,1,0,0,2,1]⟩,
  ⟨1, ![2,1,0,0,2,2]⟩,
  ⟨2, ![2,1,0,1,0,0]⟩,
  ⟨4, ![2,1,0,1,0,1]⟩,
  ⟨2, ![2,1,0,1,0,2]⟩,
  ⟨1, ![2,1,0,1,1,0]⟩,
  ⟨2, ![2,1,0,1,1,1]⟩,
  ⟨1, ![2,1,0,1,1,2]⟩,
  ⟨-1, ![2,1,0,1,2,0]⟩,
  ⟨2, ![2,1,0,2,0,0]⟩,
  ⟨4, ![2,1,0,2,0,1]⟩,
  ⟨2, ![2,1,0,2,0,2]⟩,
  ⟨-1, ![2,1,0,2,1,0]⟩,
  ⟨-1, ![2,1,0,2,1,1]⟩,
  ⟨-3, ![2,1,0,2,2,0]⟩,
  ⟨-4, ![2,1,0,2,2,1]⟩,
  ⟨4, ![2,1,1,0,1,0]⟩,
  ⟨8, ![2,1,1,0,1,1]⟩,
  ⟨4, ![2,1,1,0,1,2]⟩,
  ⟨4, ![2,1,1,0,2,0]⟩,
  ⟨6, ![2,1,1,0,2,1]⟩,
  ⟨2, ![2,1,1,0,2,2]⟩,
  ⟨4, ![2,1,1,1,0,0]⟩,
  ⟨8, ![2,1,1,1,0,1]⟩,
  ⟨4, ![2,1,1,1,0,2]⟩,
  ⟨4, ![2,1,1,1,1,0]⟩,
  ⟨5, ![2,1,1,1,1,1]⟩,
  ⟨1, ![2,1,1,1,1,2]⟩,
  ⟨-1, ![2,1,1,1,2,0]⟩,
  ⟨4, ![2,1,1,2,0,0]⟩,
  ⟨6, ![2,1,1,2,0,1]⟩,
  ⟨2, ![2,1,1,2,0,2]⟩,
  ⟨-1, ![2,1,1,2,1,0]⟩,
  ⟨-4, ![2,1,1,2,2,0]⟩,
  ⟨-4, ![2,1,1,2,2,1]⟩,
  ⟨2, ![2,1,2,0,1,0]⟩,
  ⟨4, ![2,1,2,0,1,1]⟩,
  ⟨2, ![2,1,2,0,1,2]⟩,
  ⟨2, ![2,1,2,0,2,0]⟩,
  ⟨3, ![2,1,2,0,2,1]⟩,
  ⟨1, ![2,1,2,0,2,2]⟩,
  ⟨2, ![2,1,2,1,0,0]⟩,
  ⟨4, ![2,1,2,1,0,1]⟩,
  ⟨2, ![2,1,2,1,0,2]⟩,
  ⟨3, ![2,1,2,1,1,0]⟩,
  ⟨3, ![2,1,2,1,1,1]⟩,
  ⟨2, ![2,1,2,2,0,0]⟩,
  ⟨2, ![2,1,2,2,0,1]⟩,
  ⟨1, ![2,2,0,0,1,0]⟩,
  ⟨2, ![2,2,0,0,1,1]⟩,
  ⟨1, ![2,2,0,0,1,2]⟩,
  ⟨1, ![2,2,0,0,2,0]⟩,
  ⟨1, ![2,2,0,0,2,1]⟩,
  ⟨1, ![2,2,0,1,0,0]⟩,
  ⟨2, ![2,2,0,1,0,1]⟩,
  ⟨1, ![2,2,0,1,0,2]⟩,
  ⟨1, ![2,2,0,1,1,0]⟩,
  ⟨1, ![2,2,0,1,1,1]⟩,
  ⟨1, ![2,2,0,2,0,0]⟩,
  ⟨2, ![2,2,0,2,0,1]⟩,
  ⟨1, ![2,2,0,2,0,2]⟩,
  ⟨2, ![2,2,1,0,1,0]⟩,
  ⟨4, ![2,2,1,0,1,1]⟩,
  ⟨2, ![2,2,1,0,1,2]⟩,
  ⟨2, ![2,2,1,0,2,0]⟩,
  ⟨2, ![2,2,1,0,2,1]⟩,
  ⟨2, ![2,2,1,1,0,0]⟩,
  ⟨4, ![2,2,1,1,0,1]⟩,
  ⟨2, ![2,2,1,1,0,2]⟩,
  ⟨3, ![2,2,1,1,1,0]⟩,
  ⟨3, ![2,2,1,1,1,1]⟩,
  ⟨2, ![2,2,1,2,0,0]⟩,
  ⟨3, ![2,2,1,2,0,1]⟩,
  ⟨1, ![2,2,1,2,0,2]⟩,
  ⟨1, ![2,2,2,0,1,0]⟩,
  ⟨2, ![2,2,2,0,1,1]⟩,
  ⟨1, ![2,2,2,0,1,2]⟩,
  ⟨1, ![2,2,2,0,2,0]⟩,
  ⟨1, ![2,2,2,0,2,1]⟩,
  ⟨1, ![2,2,2,1,0,0]⟩,
  ⟨2, ![2,2,2,1,0,1]⟩,
  ⟨1, ![2,2,2,1,0,2]⟩,
  ⟨2, ![2,2,2,1,1,0]⟩,
  ⟨2, ![2,2,2,1,1,1]⟩,
  ⟨1, ![2,2,2,2,0,0]⟩,
  ⟨1, ![2,2,2,2,0,1]⟩]

private def row88 : List (SectionPolynomial.Term 6) := [
  ⟨1, ![0,0,0,0,0,0]⟩,
  ⟨2, ![0,0,0,0,0,1]⟩,
  ⟨1, ![0,0,0,0,0,2]⟩,
  ⟨2, ![0,0,0,0,1,0]⟩,
  ⟨4, ![0,0,0,0,1,1]⟩,
  ⟨2, ![0,0,0,0,1,2]⟩,
  ⟨1, ![0,0,0,0,2,0]⟩,
  ⟨2, ![0,0,0,0,2,1]⟩,
  ⟨1, ![0,0,0,0,2,2]⟩,
  ⟨2, ![0,0,0,1,0,0]⟩,
  ⟨4, ![0,0,0,1,0,1]⟩,
  ⟨2, ![0,0,0,1,0,2]⟩,
  ⟨4, ![0,0,0,1,1,0]⟩,
  ⟨8, ![0,0,0,1,1,1]⟩,
  ⟨4, ![0,0,0,1,1,2]⟩,
  ⟨2, ![0,0,0,1,2,0]⟩,
  ⟨4, ![0,0,0,1,2,1]⟩,
  ⟨2, ![0,0,0,1,2,2]⟩,
  ⟨1, ![0,0,0,2,0,0]⟩,
  ⟨2, ![0,0,0,2,0,1]⟩,
  ⟨1, ![0,0,0,2,0,2]⟩,
  ⟨2, ![0,0,0,2,1,0]⟩,
  ⟨4, ![0,0,0,2,1,1]⟩,
  ⟨2, ![0,0,0,2,1,2]⟩,
  ⟨1, ![0,0,0,2,2,0]⟩,
  ⟨2, ![0,0,0,2,2,1]⟩,
  ⟨1, ![0,0,0,2,2,2]⟩,
  ⟨2, ![0,0,1,0,0,0]⟩,
  ⟨4, ![0,0,1,0,0,1]⟩,
  ⟨2, ![0,0,1,0,0,2]⟩,
  ⟨4, ![0,0,1,0,1,0]⟩,
  ⟨8, ![0,0,1,0,1,1]⟩,
  ⟨4, ![0,0,1,0,1,2]⟩,
  ⟨2, ![0,0,1,0,2,0]⟩,
  ⟨4, ![0,0,1,0,2,1]⟩,
  ⟨2, ![0,0,1,0,2,2]⟩,
  ⟨4, ![0,0,1,1,0,0]⟩,
  ⟨8, ![0,0,1,1,0,1]⟩,
  ⟨4, ![0,0,1,1,0,2]⟩,
  ⟨6, ![0,0,1,1,1,0]⟩,
  ⟨12, ![0,0,1,1,1,1]⟩,
  ⟨6, ![0,0,1,1,1,2]⟩,
  ⟨2, ![0,0,1,1,2,0]⟩,
  ⟨4, ![0,0,1,1,2,1]⟩,
  ⟨2, ![0,0,1,1,2,2]⟩,
  ⟨2, ![0,0,1,2,0,0]⟩,
  ⟨4, ![0,0,1,2,0,1]⟩,
  ⟨2, ![0,0,1,2,0,2]⟩,
  ⟨2, ![0,0,1,2,1,0]⟩,
  ⟨4, ![0,0,1,2,1,1]⟩,
  ⟨2, ![0,0,1,2,1,2]⟩,
  ⟨1, ![0,0,2,0,0,0]⟩,
  ⟨2, ![0,0,2,0,0,1]⟩,
  ⟨1, ![0,0,2,0,0,2]⟩,
  ⟨2, ![0,0,2,0,1,0]⟩,
  ⟨4, ![0,0,2,0,1,1]⟩,
  ⟨2, ![0,0,2,0,1,2]⟩,
  ⟨1, ![0,0,2,0,2,0]⟩,
  ⟨2, ![0,0,2,0,2,1]⟩,
  ⟨1, ![0,0,2,0,2,2]⟩,
  ⟨2, ![0,0,2,1,0,0]⟩,
  ⟨4, ![0,0,2,1,0,1]⟩,
  ⟨2, ![0,0,2,1,0,2]⟩,
  ⟨2, ![0,0,2,1,1,0]⟩,
  ⟨4, ![0,0,2,1,1,1]⟩,
  ⟨2, ![0,0,2,1,1,2]⟩,
  ⟨1, ![0,0,2,2,0,0]⟩,
  ⟨2, ![0,0,2,2,0,1]⟩,
  ⟨1, ![0,0,2,2,0,2]⟩,
  ⟨2, ![0,1,0,0,0,0]⟩,
  ⟨4, ![0,1,0,0,0,1]⟩,
  ⟨2, ![0,1,0,0,0,2]⟩,
  ⟨4, ![0,1,0,0,1,0]⟩,
  ⟨8, ![0,1,0,0,1,1]⟩,
  ⟨4, ![0,1,0,0,1,2]⟩,
  ⟨2, ![0,1,0,0,2,0]⟩,
  ⟨4, ![0,1,0,0,2,1]⟩,
  ⟨2, ![0,1,0,0,2,2]⟩,
  ⟨4, ![0,1,0,1,0,0]⟩,
  ⟨6, ![0,1,0,1,0,1]⟩,
  ⟨2, ![0,1,0,1,0,2]⟩,
  ⟨8, ![0,1,0,1,1,0]⟩,
  ⟨12, ![0,1,0,1,1,1]⟩,
  ⟨4, ![0,1,0,1,1,2]⟩,
  ⟨4, ![0,1,0,1,2,0]⟩,
  ⟨6, ![0,1,0,1,2,1]⟩,
  ⟨2, ![0,1,0,1,2,2]⟩,
  ⟨2, ![0,1,0,2,0,0]⟩,
  ⟨2, ![0,1,0,2,0,1]⟩,
  ⟨4, ![0,1,0,2,1,0]⟩,
  ⟨4, ![0,1,0,2,1,1]⟩,
  ⟨2, ![0,1,0,2,2,0]⟩,
  ⟨2, ![0,1,0,2,2,1]⟩,
  ⟨4, ![0,1,1,0,0,0]⟩,
  ⟨8, ![0,1,1,0,0,1]⟩,
  ⟨4, ![0,1,1,0,0,2]⟩,
  ⟨8, ![0,1,1,0,1,0]⟩,
  ⟨14, ![0,1,1,0,1,1]⟩,
  ⟨6, ![0,1,1,0,1,2]⟩,
  ⟨4, ![0,1,1,0,2,0]⟩,
  ⟨6, ![0,1,1,0,2,1]⟩,
  ⟨2, ![0,1,1,0,2,2]⟩,
  ⟨8, ![0,1,1,1,0,0]⟩,
  ⟨12, ![0,1,1,1,0,1]⟩,
  ⟨4, ![0,1,1,1,0,2]⟩,
  ⟨12, ![0,1,1,1,1,0]⟩,
  ⟨12, ![0,1,1,1,1,1]⟩,
  ⟨4, ![0,1,1,1,2,0]⟩,
  ⟨-4, ![0,1,1,1,2,2]⟩,
  ⟨4, ![0,1,1,2,0,0]⟩,
  ⟨4, ![0,1,1,2,0,1]⟩,
  ⟨4, ![0,1,1,2,1,0]⟩,
  ⟨-4, ![0,1,1,2,1,2]⟩,
  ⟨-4, ![0,1,1,2,2,1]⟩,
  ⟨-4, ![0,1,1,2,2,2]⟩,
  ⟨2, ![0,1,2,0,0,0]⟩,
  ⟨4, ![0,1,2,0,0,1]⟩,
  ⟨2, ![0,1,2,0,0,2]⟩,
  ⟨4, ![0,1,2,0,1,0]⟩,
  ⟨6, ![0,1,2,0,1,1]⟩,
  ⟨2, ![0,1,2,0,1,2]⟩,
  ⟨2, ![0,1,2,0,2,0]⟩,
  ⟨2, ![0,1,2,0,2,1]⟩,
  ⟨4, ![0,1,2,1,0,0]⟩,
  ⟨6, ![0,1,2,1,0,1]⟩,
  ⟨2, ![0,1,2,1,0,2]⟩,
  ⟨4, ![0,1,2,1,1,0]⟩,
  ⟨-4, ![0,1,2,1,1,2]⟩,
  ⟨-4, ![0,1,2,1,2,1]⟩,
  ⟨-4, ![0,1,2,1,2,2]⟩,
  ⟨2, ![0,1,2,2,0,0]⟩,
  ⟨2, ![0,1,2,2,0,1]⟩,
  ⟨-4, ![0,1,2,2,1,1]⟩,
  ⟨-4, ![0,1,2,2,1,2]⟩,
  ⟨1, ![0,2,0,0,0,0]⟩,
  ⟨2, ![0,2,0,0,0,1]⟩,
  ⟨1, ![0,2,0,0,0,2]⟩,
  ⟨2, ![0,2,0,0,1,0]⟩,
  ⟨4, ![0,2,0,0,1,1]⟩,
  ⟨2, ![0,2,0,0,1,2]⟩,
  ⟨1, ![0,2,0,0,2,0]⟩,
  ⟨2, ![0,2,0,0,2,1]⟩,
  ⟨1, ![0,2,0,0,2,2]⟩,
  ⟨2, ![0,2,0,1,0,0]⟩,
  ⟨2, ![0,2,0,1,0,1]⟩,
  ⟨4, ![0,2,0,1,1,0]⟩,
  ⟨4, ![0,2,0,1,1,1]⟩,
  ⟨2, ![0,2,0,1,2,0]⟩,
  ⟨2, ![0,2,0,1,2,1]⟩,
  ⟨1, ![0,2,0,2,0,0]⟩,
  ⟨2, ![0,2,0,2,1,0]⟩,
  ⟨1, ![0,2,0,2,2,0]⟩,
  ⟨2, ![0,2,1,0,0,0]⟩,
  ⟨4, ![0,2,1,0,0,1]⟩,
  ⟨2, ![0,2,1,0,0,2]⟩,
  ⟨4, ![0,2,1,0,1,0]⟩,
  ⟨6, ![0,2,1,0,1,1]⟩,
  ⟨2, ![0,2,1,0,1,2]⟩,
  ⟨2, ![0,2,1,0,2,0]⟩,
  ⟨2, ![0,2,1,0,2,1]⟩,
  ⟨4, ![0,2,1,1,0,0]⟩,
  ⟨4, ![0,2,1,1,0,1]⟩,
  ⟨6, ![0,2,1,1,1,0]⟩,
  ⟨-4, ![0,2,1,1,1,2]⟩,
  ⟨2, ![0,2,1,1,2,0]⟩,
  ⟨-4, ![0,2,1,1,2,1]⟩,
  ⟨-4, ![0,2,1,1,2,2]⟩,
  ⟨2, ![0,2,1,2,0,0]⟩,
  ⟨2, ![0,2,1,2,1,0]⟩,
  ⟨-4, ![0,2,1,2,1,1]⟩,
  ⟨-4, ![0,2,1,2,2,1]⟩,
  ⟨1, ![0,2,2,0,0,0]⟩,
  ⟨2, ![0,2,2,0,0,1]⟩,
  ⟨1, ![0,2,2,0,0,2]⟩,
  ⟨2, ![0,2,2,0,1,0]⟩,
  ⟨2, ![0,2,2,0,1,1]⟩,
  ⟨1, ![0,2,2,0,2,0]⟩,
  ⟨2, ![0,2,2,1,0,0]⟩,
  ⟨2, ![0,2,2,1,0,1]⟩,
  ⟨2, ![0,2,2,1,1,0]⟩,
  ⟨-4, ![0,2,2,1,1,1]⟩,
  ⟨-4, ![0,2,2,1,1,2]⟩,
  ⟨-4, ![0,2,2,1,2,1]⟩,
  ⟨1, ![0,2,2,2,0,0]⟩,
  ⟨-4, ![0,2,2,2,1,1]⟩,
  ⟨1, ![1,0,0,0,0,0]⟩,
  ⟨2, ![1,0,0,0,0,1]⟩,
  ⟨1, ![1,0,0,0,0,2]⟩,
  ⟨2, ![1,0,0,0,1,0]⟩,
  ⟨4, ![1,0,0,0,1,1]⟩,
  ⟨2, ![1,0,0,0,1,2]⟩,
  ⟨1, ![1,0,0,0,2,0]⟩,
  ⟨2, ![1,0,0,0,2,1]⟩,
  ⟨1, ![1,0,0,0,2,2]⟩,
  ⟨2, ![1,0,0,1,0,0]⟩,
  ⟨4, ![1,0,0,1,0,1]⟩,
  ⟨2, ![1,0,0,1,0,2]⟩,
  ⟨4, ![1,0,0,1,1,0]⟩,
  ⟨8, ![1,0,0,1,1,1]⟩,
  ⟨4, ![1,0,0,1,1,2]⟩,
  ⟨2, ![1,0,0,1,2,0]⟩,
  ⟨4, ![1,0,0,1,2,1]⟩,
  ⟨2, ![1,0,0,1,2,2]⟩,
  ⟨1, ![1,0,0,2,0,0]⟩,
  ⟨2, ![1,0,0,2,0,1]⟩,
  ⟨1, ![1,0,0,2,0,2]⟩,
  ⟨2, ![1,0,0,2,1,0]⟩,
  ⟨4, ![1,0,0,2,1,1]⟩,
  ⟨2, ![1,0,0,2,1,2]⟩,
  ⟨1, ![1,0,0,2,2,0]⟩,
  ⟨2, ![1,0,0,2,2,1]⟩,
  ⟨1, ![1,0,0,2,2,2]⟩,
  ⟨2, ![1,0,1,0,0,0]⟩,
  ⟨4, ![1,0,1,0,0,1]⟩,
  ⟨2, ![1,0,1,0,0,2]⟩,
  ⟨4, ![1,0,1,0,1,0]⟩,
  ⟨8, ![1,0,1,0,1,1]⟩,
  ⟨4, ![1,0,1,0,1,2]⟩,
  ⟨2, ![1,0,1,0,2,0]⟩,
  ⟨4, ![1,0,1,0,2,1]⟩,
  ⟨2, ![1,0,1,0,2,2]⟩,
  ⟨4, ![1,0,1,1,0,0]⟩,
  ⟨8, ![1,0,1,1,0,1]⟩,
  ⟨4, ![1,0,1,1,0,2]⟩,
  ⟨6, ![1,0,1,1,1,0]⟩,
  ⟨12, ![1,0,1,1,1,1]⟩,
  ⟨6, ![1,0,1,1,1,2]⟩,
  ⟨2, ![1,0,1,1,2,0]⟩,
  ⟨4, ![1,0,1,1,2,1]⟩,
  ⟨2, ![1,0,1,1,2,2]⟩,
  ⟨2, ![1,0,1,2,0,0]⟩,
  ⟨4, ![1,0,1,2,0,1]⟩,
  ⟨2, ![1,0,1,2,0,2]⟩,
  ⟨2, ![1,0,1,2,1,0]⟩,
  ⟨4, ![1,0,1,2,1,1]⟩,
  ⟨2, ![1,0,1,2,1,2]⟩,
  ⟨1, ![1,0,2,0,0,0]⟩,
  ⟨2, ![1,0,2,0,0,1]⟩,
  ⟨1, ![1,0,2,0,0,2]⟩,
  ⟨2, ![1,0,2,0,1,0]⟩,
  ⟨4, ![1,0,2,0,1,1]⟩,
  ⟨2, ![1,0,2,0,1,2]⟩,
  ⟨1, ![1,0,2,0,2,0]⟩,
  ⟨2, ![1,0,2,0,2,1]⟩,
  ⟨1, ![1,0,2,0,2,2]⟩,
  ⟨2, ![1,0,2,1,0,0]⟩,
  ⟨4, ![1,0,2,1,0,1]⟩,
  ⟨2, ![1,0,2,1,0,2]⟩,
  ⟨2, ![1,0,2,1,1,0]⟩,
  ⟨4, ![1,0,2,1,1,1]⟩,
  ⟨2, ![1,0,2,1,1,2]⟩,
  ⟨1, ![1,0,2,2,0,0]⟩,
  ⟨2, ![1,0,2,2,0,1]⟩,
  ⟨1, ![1,0,2,2,0,2]⟩,
  ⟨2, ![1,1,0,0,0,0]⟩,
  ⟨4, ![1,1,0,0,0,1]⟩,
  ⟨2, ![1,1,0,0,0,2]⟩,
  ⟨4, ![1,1,0,0,1,0]⟩,
  ⟨8, ![1,1,0,0,1,1]⟩,
  ⟨4, ![1,1,0,0,1,2]⟩,
  ⟨2, ![1,1,0,0,2,0]⟩,
  ⟨4, ![1,1,0,0,2,1]⟩,
  ⟨2, ![1,1,0,0,2,2]⟩,
  ⟨4, ![1,1,0,1,0,0]⟩,
  ⟨6, ![1,1,0,1,0,1]⟩,
  ⟨2, ![1,1,0,1,0,2]⟩,
  ⟨8, ![1,1,0,1,1,0]⟩,
  ⟨12, ![1,1,0,1,1,1]⟩,
  ⟨4, ![1,1,0,1,1,2]⟩,
  ⟨4, ![1,1,0,1,2,0]⟩,
  ⟨6, ![1,1,0,1,2,1]⟩,
  ⟨2, ![1,1,0,1,2,2]⟩,
  ⟨2, ![1,1,0,2,0,0]⟩,
  ⟨2, ![1,1,0,2,0,1]⟩,
  ⟨4, ![1,1,0,2,1,0]⟩,
  ⟨4, ![1,1,0,2,1,1]⟩,
  ⟨2, ![1,1,0,2,2,0]⟩,
  ⟨2, ![1,1,0,2,2,1]⟩,
  ⟨4, ![1,1,1,0,0,0]⟩,
  ⟨8, ![1,1,1,0,0,1]⟩,
  ⟨4, ![1,1,1,0,0,2]⟩,
  ⟨8, ![1,1,1,0,1,0]⟩,
  ⟨14, ![1,1,1,0,1,1]⟩,
  ⟨6, ![1,1,1,0,1,2]⟩,
  ⟨4, ![1,1,1,0,2,0]⟩,
  ⟨6, ![1,1,1,0,2,1]⟩,
  ⟨2, ![1,1,1,0,2,2]⟩,
  ⟨8, ![1,1,1,1,0,0]⟩,
  ⟨12, ![1,1,1,1,0,1]⟩,
  ⟨4, ![1,1,1,1,0,2]⟩,
  ⟨12, ![1,1,1,1,1,0]⟩,
  ⟨12, ![1,1,1,1,1,1]⟩,
  ⟨4, ![1,1,1,1,2,0]⟩,
  ⟨-4, ![1,1,1,1,2,2]⟩,
  ⟨4, ![1,1,1,2,0,0]⟩,
  ⟨4, ![1,1,1,2,0,1]⟩,
  ⟨4, ![1,1,1,2,1,0]⟩,
  ⟨-4, ![1,1,1,2,1,2]⟩,
  ⟨-4, ![1,1,1,2,2,1]⟩,
  ⟨-4, ![1,1,1,2,2,2]⟩,
  ⟨2, ![1,1,2,0,0,0]⟩,
  ⟨4, ![1,1,2,0,0,1]⟩,
  ⟨2, ![1,1,2,0,0,2]⟩,
  ⟨4, ![1,1,2,0,1,0]⟩,
  ⟨6, ![1,1,2,0,1,1]⟩,
  ⟨2, ![1,1,2,0,1,2]⟩,
  ⟨2, ![1,1,2,0,2,0]⟩,
  ⟨2, ![1,1,2,0,2,1]⟩,
  ⟨4, ![1,1,2,1,0,0]⟩,
  ⟨6, ![1,1,2,1,0,1]⟩,
  ⟨2, ![1,1,2,1,0,2]⟩,
  ⟨4, ![1,1,2,1,1,0]⟩,
  ⟨-4, ![1,1,2,1,1,2]⟩,
  ⟨-4, ![1,1,2,1,2,1]⟩,
  ⟨-4, ![1,1,2,1,2,2]⟩,
  ⟨2, ![1,1,2,2,0,0]⟩,
  ⟨2, ![1,1,2,2,0,1]⟩,
  ⟨-4, ![1,1,2,2,1,1]⟩,
  ⟨-4, ![1,1,2,2,1,2]⟩,
  ⟨1, ![1,2,0,0,0,0]⟩,
  ⟨2, ![1,2,0,0,0,1]⟩,
  ⟨1, ![1,2,0,0,0,2]⟩,
  ⟨2, ![1,2,0,0,1,0]⟩,
  ⟨4, ![1,2,0,0,1,1]⟩,
  ⟨2, ![1,2,0,0,1,2]⟩,
  ⟨1, ![1,2,0,0,2,0]⟩,
  ⟨2, ![1,2,0,0,2,1]⟩,
  ⟨1, ![1,2,0,0,2,2]⟩,
  ⟨2, ![1,2,0,1,0,0]⟩,
  ⟨2, ![1,2,0,1,0,1]⟩,
  ⟨4, ![1,2,0,1,1,0]⟩,
  ⟨4, ![1,2,0,1,1,1]⟩,
  ⟨2, ![1,2,0,1,2,0]⟩,
  ⟨2, ![1,2,0,1,2,1]⟩,
  ⟨1, ![1,2,0,2,0,0]⟩,
  ⟨2, ![1,2,0,2,1,0]⟩,
  ⟨1, ![1,2,0,2,2,0]⟩,
  ⟨2, ![1,2,1,0,0,0]⟩,
  ⟨4, ![1,2,1,0,0,1]⟩,
  ⟨2, ![1,2,1,0,0,2]⟩,
  ⟨4, ![1,2,1,0,1,0]⟩,
  ⟨6, ![1,2,1,0,1,1]⟩,
  ⟨2, ![1,2,1,0,1,2]⟩,
  ⟨2, ![1,2,1,0,2,0]⟩,
  ⟨2, ![1,2,1,0,2,1]⟩,
  ⟨4, ![1,2,1,1,0,0]⟩,
  ⟨4, ![1,2,1,1,0,1]⟩,
  ⟨6, ![1,2,1,1,1,0]⟩,
  ⟨-4, ![1,2,1,1,1,2]⟩,
  ⟨2, ![1,2,1,1,2,0]⟩,
  ⟨-4, ![1,2,1,1,2,1]⟩,
  ⟨-4, ![1,2,1,1,2,2]⟩,
  ⟨2, ![1,2,1,2,0,0]⟩,
  ⟨2, ![1,2,1,2,1,0]⟩,
  ⟨-4, ![1,2,1,2,1,1]⟩,
  ⟨-4, ![1,2,1,2,2,1]⟩,
  ⟨1, ![1,2,2,0,0,0]⟩,
  ⟨2, ![1,2,2,0,0,1]⟩,
  ⟨1, ![1,2,2,0,0,2]⟩,
  ⟨2, ![1,2,2,0,1,0]⟩,
  ⟨2, ![1,2,2,0,1,1]⟩,
  ⟨1, ![1,2,2,0,2,0]⟩,
  ⟨2, ![1,2,2,1,0,0]⟩,
  ⟨2, ![1,2,2,1,0,1]⟩,
  ⟨2, ![1,2,2,1,1,0]⟩,
  ⟨-4, ![1,2,2,1,1,1]⟩,
  ⟨-4, ![1,2,2,1,1,2]⟩,
  ⟨-4, ![1,2,2,1,2,1]⟩,
  ⟨1, ![1,2,2,2,0,0]⟩,
  ⟨-4, ![1,2,2,2,1,1]⟩,
  ⟨1, ![2,0,0,1,0,0]⟩,
  ⟨2, ![2,0,0,1,0,1]⟩,
  ⟨1, ![2,0,0,1,0,2]⟩,
  ⟨2, ![2,0,0,1,1,0]⟩,
  ⟨4, ![2,0,0,1,1,1]⟩,
  ⟨2, ![2,0,0,1,1,2]⟩,
  ⟨1, ![2,0,0,1,2,0]⟩,
  ⟨2, ![2,0,0,1,2,1]⟩,
  ⟨1, ![2,0,0,1,2,2]⟩,
  ⟨1, ![2,0,0,2,0,0]⟩,
  ⟨2, ![2,0,0,2,0,1]⟩,
  ⟨1, ![2,0,0,2,0,2]⟩,
  ⟨2, ![2,0,0,2,1,0]⟩,
  ⟨4, ![2,0,0,2,1,1]⟩,
  ⟨2, ![2,0,0,2,1,2]⟩,
  ⟨1, ![2,0,0,2,2,0]⟩,
  ⟨2, ![2,0,0,2,2,1]⟩,
  ⟨1, ![2,0,0,2,2,2]⟩,
  ⟨2, ![2,0,1,1,0,0]⟩,
  ⟨4, ![2,0,1,1,0,1]⟩,
  ⟨2, ![2,0,1,1,0,2]⟩,
  ⟨4, ![2,0,1,1,1,0]⟩,
  ⟨8, ![2,0,1,1,1,1]⟩,
  ⟨4, ![2,0,1,1,1,2]⟩,
  ⟨2, ![2,0,1,1,2,0]⟩,
  ⟨4, ![2,0,1,1,2,1]⟩,
  ⟨2, ![2,0,1,1,2,2]⟩,
  ⟨2, ![2,0,1,2,0,0]⟩,
  ⟨4, ![2,0,1,2,0,1]⟩,
  ⟨2, ![2,0,1,2,0,2]⟩,
  ⟨3, ![2,0,1,2,1,0]⟩,
  ⟨6, ![2,0,1,2,1,1]⟩,
  ⟨3, ![2,0,1,2,1,2]⟩,
  ⟨1, ![2,0,1,2,2,0]⟩,
  ⟨2, ![2,0,1,2,2,1]⟩,
  ⟨1, ![2,0,1,2,2,2]⟩,
  ⟨1, ![2,0,2,1,0,0]⟩,
  ⟨2, ![2,0,2,1,0,1]⟩,
  ⟨1, ![2,0,2,1,0,2]⟩,
  ⟨2, ![2,0,2,1,1,0]⟩,
  ⟨4, ![2,0,2,1,1,1]⟩,
  ⟨2, ![2,0,2,1,1,2]⟩,
  ⟨1, ![2,0,2,1,2,0]⟩,
  ⟨2, ![2,0,2,1,2,1]⟩,
  ⟨1, ![2,0,2,1,2,2]⟩,
  ⟨1, ![2,0,2,2,0,0]⟩,
  ⟨2, ![2,0,2,2,0,1]⟩,
  ⟨1, ![2,0,2,2,0,2]⟩,
  ⟨1, ![2,0,2,2,1,0]⟩,
  ⟨2, ![2,0,2,2,1,1]⟩,
  ⟨1, ![2,0,2,2,1,2]⟩,
  ⟨2, ![2,1,0,1,0,0]⟩,
  ⟨4, ![2,1,0,1,0,1]⟩,
  ⟨2, ![2,1,0,1,0,2]⟩,
  ⟨4, ![2,1,0,1,1,0]⟩,
  ⟨8, ![2,1,0,1,1,1]⟩,
  ⟨4, ![2,1,0,1,1,2]⟩,
  ⟨2, ![2,1,0,1,2,0]⟩,
  ⟨4, ![2,1,0,1,2,1]⟩,
  ⟨2, ![2,1,0,1,2,2]⟩,
  ⟨2, ![2,1,0,2,0,0]⟩,
  ⟨3, ![2,1,0,2,0,1]⟩,
  ⟨1, ![2,1,0,2,0,2]⟩,
  ⟨4, ![2,1,0,2,1,0]⟩,
  ⟨6, ![2,1,0,2,1,1]⟩,
  ⟨2, ![2,1,0,2,1,2]⟩,
  ⟨2, ![2,1,0,2,2,0]⟩,
  ⟨3, ![2,1,0,2,2,1]⟩,
  ⟨1, ![2,1,0,2,2,2]⟩,
  ⟨4, ![2,1,1,1,0,0]⟩,
  ⟨8, ![2,1,1,1,0,1]⟩,
  ⟨4, ![2,1,1,1,0,2]⟩,
  ⟨8, ![2,1,1,1,1,0]⟩,
  ⟨14, ![2,1,1,1,1,1]⟩,
  ⟨6, ![2,1,1,1,1,2]⟩,
  ⟨4, ![2,1,1,1,2,0]⟩,
  ⟨6, ![2,1,1,1,2,1]⟩,
  ⟨2, ![2,1,1,1,2,2]⟩,
  ⟨4, ![2,1,1,2,0,0]⟩,
  ⟨6, ![2,1,1,2,0,1]⟩,
  ⟨2, ![2,1,1,2,0,2]⟩,
  ⟨6, ![2,1,1,2,1,0]⟩,
  ⟨8, ![2,1,1,2,1,1]⟩,
  ⟨2, ![2,1,1,2,1,2]⟩,
  ⟨2, ![2,1,1,2,2,0]⟩,
  ⟨2, ![2,1,1,2,2,1]⟩,
  ⟨2, ![2,1,2,1,0,0]⟩,
  ⟨4, ![2,1,2,1,0,1]⟩,
  ⟨2, ![2,1,2,1,0,2]⟩,
  ⟨4, ![2,1,2,1,1,0]⟩,
  ⟨6, ![2,1,2,1,1,1]⟩,
  ⟨2, ![2,1,2,1,1,2]⟩,
  ⟨2, ![2,1,2,1,2,0]⟩,
  ⟨2, ![2,1,2,1,2,1]⟩,
  ⟨2, ![2,1,2,2,0,0]⟩,
  ⟨3, ![2,1,2,2,0,1]⟩,
  ⟨1, ![2,1,2,2,0,2]⟩,
  ⟨2, ![2,1,2,2,1,0]⟩,
  ⟨2, ![2,1,2,2,1,1]⟩,
  ⟨1, ![2,2,0,1,0,0]⟩,
  ⟨2, ![2,2,0,1,0,1]⟩,
  ⟨1, ![2,2,0,1,0,2]⟩,
  ⟨2, ![2,2,0,1,1,0]⟩,
  ⟨4, ![2,2,0,1,1,1]⟩,
  ⟨2, ![2,2,0,1,1,2]⟩,
  ⟨1, ![2,2,0,1,2,0]⟩,
  ⟨2, ![2,2,0,1,2,1]⟩,
  ⟨1, ![2,2,0,1,2,2]⟩,
  ⟨1, ![2,2,0,2,0,0]⟩,
  ⟨1, ![2,2,0,2,0,1]⟩,
  ⟨2, ![2,2,0,2,1,0]⟩,
  ⟨2, ![2,2,0,2,1,1]⟩,
  ⟨1, ![2,2,0,2,2,0]⟩,
  ⟨1, ![2,2,0,2,2,1]⟩,
  ⟨2, ![2,2,1,1,0,0]⟩,
  ⟨4, ![2,2,1,1,0,1]⟩,
  ⟨2, ![2,2,1,1,0,2]⟩,
  ⟨4, ![2,2,1,1,1,0]⟩,
  ⟨6, ![2,2,1,1,1,1]⟩,
  ⟨2, ![2,2,1,1,1,2]⟩,
  ⟨2, ![2,2,1,1,2,0]⟩,
  ⟨2, ![2,2,1,1,2,1]⟩,
  ⟨2, ![2,2,1,2,0,0]⟩,
  ⟨2, ![2,2,1,2,0,1]⟩,
  ⟨3, ![2,2,1,2,1,0]⟩,
  ⟨2, ![2,2,1,2,1,1]⟩,
  ⟨1, ![2,2,1,2,2,0]⟩,
  ⟨1, ![2,2,2,1,0,0]⟩,
  ⟨2, ![2,2,2,1,0,1]⟩,
  ⟨1, ![2,2,2,1,0,2]⟩,
  ⟨2, ![2,2,2,1,1,0]⟩,
  ⟨2, ![2,2,2,1,1,1]⟩,
  ⟨1, ![2,2,2,1,2,0]⟩,
  ⟨1, ![2,2,2,2,0,0]⟩,
  ⟨1, ![2,2,2,2,0,1]⟩,
  ⟨1, ![2,2,2,2,1,0]⟩]

private def row101 : List (SectionPolynomial.Term 6) := [
  ⟨1, ![0,0,0,0,0,0]⟩,
  ⟨2, ![0,0,0,0,0,1]⟩,
  ⟨1, ![0,0,0,0,0,2]⟩,
  ⟨2, ![0,0,0,0,1,0]⟩,
  ⟨4, ![0,0,0,0,1,1]⟩,
  ⟨2, ![0,0,0,0,1,2]⟩,
  ⟨1, ![0,0,0,0,2,0]⟩,
  ⟨2, ![0,0,0,0,2,1]⟩,
  ⟨1, ![0,0,0,0,2,2]⟩,
  ⟨2, ![0,0,0,1,0,0]⟩,
  ⟨4, ![0,0,0,1,0,1]⟩,
  ⟨2, ![0,0,0,1,0,2]⟩,
  ⟨4, ![0,0,0,1,1,0]⟩,
  ⟨8, ![0,0,0,1,1,1]⟩,
  ⟨4, ![0,0,0,1,1,2]⟩,
  ⟨2, ![0,0,0,1,2,0]⟩,
  ⟨4, ![0,0,0,1,2,1]⟩,
  ⟨2, ![0,0,0,1,2,2]⟩,
  ⟨1, ![0,0,0,2,0,0]⟩,
  ⟨2, ![0,0,0,2,0,1]⟩,
  ⟨1, ![0,0,0,2,0,2]⟩,
  ⟨2, ![0,0,0,2,1,0]⟩,
  ⟨4, ![0,0,0,2,1,1]⟩,
  ⟨2, ![0,0,0,2,1,2]⟩,
  ⟨1, ![0,0,0,2,2,0]⟩,
  ⟨2, ![0,0,0,2,2,1]⟩,
  ⟨1, ![0,0,0,2,2,2]⟩,
  ⟨2, ![0,0,1,0,0,0]⟩,
  ⟨4, ![0,0,1,0,0,1]⟩,
  ⟨2, ![0,0,1,0,0,2]⟩,
  ⟨4, ![0,0,1,0,1,0]⟩,
  ⟨8, ![0,0,1,0,1,1]⟩,
  ⟨4, ![0,0,1,0,1,2]⟩,
  ⟨2, ![0,0,1,0,2,0]⟩,
  ⟨4, ![0,0,1,0,2,1]⟩,
  ⟨2, ![0,0,1,0,2,2]⟩,
  ⟨4, ![0,0,1,1,0,0]⟩,
  ⟨6, ![0,0,1,1,0,1]⟩,
  ⟨2, ![0,0,1,1,0,2]⟩,
  ⟨8, ![0,0,1,1,1,0]⟩,
  ⟨12, ![0,0,1,1,1,1]⟩,
  ⟨4, ![0,0,1,1,1,2]⟩,
  ⟨4, ![0,0,1,1,2,0]⟩,
  ⟨6, ![0,0,1,1,2,1]⟩,
  ⟨2, ![0,0,1,1,2,2]⟩,
  ⟨2, ![0,0,1,2,0,0]⟩,
  ⟨2, ![0,0,1,2,0,1]⟩,
  ⟨4, ![0,0,1,2,1,0]⟩,
  ⟨4, ![0,0,1,2,1,1]⟩,
  ⟨2, ![0,0,1,2,2,0]⟩,
  ⟨2, ![0,0,1,2,2,1]⟩,
  ⟨1, ![0,0,2,0,0,0]⟩,
  ⟨2, ![0,0,2,0,0,1]⟩,
  ⟨1, ![0,0,2,0,0,2]⟩,
  ⟨2, ![0,0,2,0,1,0]⟩,
  ⟨4, ![0,0,2,0,1,1]⟩,
  ⟨2, ![0,0,2,0,1,2]⟩,
  ⟨1, ![0,0,2,0,2,0]⟩,
  ⟨2, ![0,0,2,0,2,1]⟩,
  ⟨1, ![0,0,2,0,2,2]⟩,
  ⟨2, ![0,0,2,1,0,0]⟩,
  ⟨2, ![0,0,2,1,0,1]⟩,
  ⟨4, ![0,0,2,1,1,0]⟩,
  ⟨4, ![0,0,2,1,1,1]⟩,
  ⟨2, ![0,0,2,1,2,0]⟩,
  ⟨2, ![0,0,2,1,2,1]⟩,
  ⟨1, ![0,0,2,2,0,0]⟩,
  ⟨2, ![0,0,2,2,1,0]⟩,
  ⟨1, ![0,0,2,2,2,0]⟩,
  ⟨2, ![0,1,0,0,0,0]⟩,
  ⟨4, ![0,1,0,0,0,1]⟩,
  ⟨2, ![0,1,0,0,0,2]⟩,
  ⟨4, ![0,1,0,0,1,0]⟩,
  ⟨6, ![0,1,0,0,1,1]⟩,
  ⟨2, ![0,1,0,0,1,2]⟩,
  ⟨2, ![0,1,0,0,2,0]⟩,
  ⟨2, ![0,1,0,0,2,1]⟩,
  ⟨4, ![0,1,0,1,0,0]⟩,
  ⟨8, ![0,1,0,1,0,1]⟩,
  ⟨4, ![0,1,0,1,0,2]⟩,
  ⟨8, ![0,1,0,1,1,0]⟩,
  ⟨12, ![0,1,0,1,1,1]⟩,
  ⟨4, ![0,1,0,1,1,2]⟩,
  ⟨4, ![0,1,0,1,2,0]⟩,
  ⟨4, ![0,1,0,1,2,1]⟩,
  ⟨2, ![0,1,0,2,0,0]⟩,
  ⟨4, ![0,1,0,2,0,1]⟩,
  ⟨2, ![0,1,0,2,0,2]⟩,
  ⟨4, ![0,1,0,2,1,0]⟩,
  ⟨6, ![0,1,0,2,1,1]⟩,
  ⟨2, ![0,1,0,2,1,2]⟩,
  ⟨2, ![0,1,0,2,2,0]⟩,
  ⟨2, ![0,1,0,2,2,1]⟩,
  ⟨4, ![0,1,1,0,0,0]⟩,
  ⟨8, ![0,1,1,0,0,1]⟩,
  ⟨4, ![0,1,1,0,0,2]⟩,
  ⟨8, ![0,1,1,0,1,0]⟩,
  ⟨12, ![0,1,1,0,1,1]⟩,
  ⟨4, ![0,1,1,0,1,2]⟩,
  ⟨4, ![0,1,1,0,2,0]⟩,
  ⟨4, ![0,1,1,0,2,1]⟩,
  ⟨8, ![0,1,1,1,0,0]⟩,
  ⟨12, ![0,1,1,1,0,1]⟩,
  ⟨4, ![0,1,1,1,0,2]⟩,
  ⟨14, ![0,1,1,1,1,0]⟩,
  ⟨12, ![0,1,1,1,1,1]⟩,
  ⟨6, ![0,1,1,1,2,0]⟩,
  ⟨-4, ![0,1,1,1,2,2]⟩,
  ⟨4, ![0,1,1,2,0,0]⟩,
  ⟨4, ![0,1,1,2,0,1]⟩,
  ⟨6, ![0,1,1,2,1,0]⟩,
  ⟨-4, ![0,1,1,2,1,2]⟩,
  ⟨2, ![0,1,1,2,2,0]⟩,
  ⟨-4, ![0,1,1,2,2,1]⟩,
  ⟨-4, ![0,1,1,2,2,2]⟩,
  ⟨2, ![0,1,2,0,0,0]⟩,
  ⟨4, ![0,1,2,0,0,1]⟩,
  ⟨2, ![0,1,2,0,0,2]⟩,
  ⟨4, ![0,1,2,0,1,0]⟩,
  ⟨6, ![0,1,2,0,1,1]⟩,
  ⟨2, ![0,1,2,0,1,2]⟩,
  ⟨2, ![0,1,2,0,2,0]⟩,
  ⟨2, ![0,1,2,0,2,1]⟩,
  ⟨4, ![0,1,2,1,0,0]⟩,
  ⟨4, ![0,1,2,1,0,1]⟩,
  ⟨6, ![0,1,2,1,1,0]⟩,
  ⟨-4, ![0,1,2,1,1,2]⟩,
  ⟨2, ![0,1,2,1,2,0]⟩,
  ⟨-4, ![0,1,2,1,2,1]⟩,
  ⟨-4, ![0,1,2,1,2,2]⟩,
  ⟨2, ![0,1,2,2,0,0]⟩,
  ⟨2, ![0,1,2,2,1,0]⟩,
  ⟨-4, ![0,1,2,2,1,1]⟩,
  ⟨-4, ![0,1,2,2,2,1]⟩,
  ⟨1, ![0,2,0,0,0,0]⟩,
  ⟨2, ![0,2,0,0,0,1]⟩,
  ⟨1, ![0,2,0,0,0,2]⟩,
  ⟨2, ![0,2,0,0,1,0]⟩,
  ⟨2, ![0,2,0,0,1,1]⟩,
  ⟨1, ![0,2,0,0,2,0]⟩,
  ⟨2, ![0,2,0,1,0,0]⟩,
  ⟨4, ![0,2,0,1,0,1]⟩,
  ⟨2, ![0,2,0,1,0,2]⟩,
  ⟨4, ![0,2,0,1,1,0]⟩,
  ⟨4, ![0,2,0,1,1,1]⟩,
  ⟨2, ![0,2,0,1,2,0]⟩,
  ⟨1, ![0,2,0,2,0,0]⟩,
  ⟨2, ![0,2,0,2,0,1]⟩,
  ⟨1, ![0,2,0,2,0,2]⟩,
  ⟨2, ![0,2,0,2,1,0]⟩,
  ⟨2, ![0,2,0,2,1,1]⟩,
  ⟨1, ![0,2,0,2,2,0]⟩,
  ⟨2, ![0,2,1,0,0,0]⟩,
  ⟨4, ![0,2,1,0,0,1]⟩,
  ⟨2, ![0,2,1,0,0,2]⟩,
  ⟨4, ![0,2,1,0,1,0]⟩,
  ⟨4, ![0,2,1,0,1,1]⟩,
  ⟨2, ![0,2,1,0,2,0]⟩,
  ⟨4, ![0,2,1,1,0,0]⟩,
  ⟨6, ![0,2,1,1,0,1]⟩,
  ⟨2, ![0,2,1,1,0,2]⟩,
  ⟨6, ![0,2,1,1,1,0]⟩,
  ⟨-4, ![0,2,1,1,1,2]⟩,
  ⟨2, ![0,2,1,1,2,0]⟩,
  ⟨-4, ![0,2,1,1,2,1]⟩,
  ⟨2, ![0,2,1,2,0,0]⟩,
  ⟨2, ![0,2,1,2,0,1]⟩,
  ⟨2, ![0,2,1,2,1,0]⟩,
  ⟨-4, ![0,2,1,2,1,1]⟩,
  ⟨-4, ![0,2,1,2,1,2]⟩,
  ⟨-4, ![0,2,1,2,2,1]⟩,
  ⟨1, ![0,2,2,0,0,0]⟩,
  ⟨2, ![0,2,2,0,0,1]⟩,
  ⟨1, ![0,2,2,0,0,2]⟩,
  ⟨2, ![0,2,2,0,1,0]⟩,
  ⟨2, ![0,2,2,0,1,1]⟩,
  ⟨1, ![0,2,2,0,2,0]⟩,
  ⟨2, ![0,2,2,1,0,0]⟩,
  ⟨2, ![0,2,2,1,0,1]⟩,
  ⟨2, ![0,2,2,1,1,0]⟩,
  ⟨-4, ![0,2,2,1,1,1]⟩,
  ⟨-4, ![0,2,2,1,1,2]⟩,
  ⟨-4, ![0,2,2,1,2,1]⟩,
  ⟨1, ![0,2,2,2,0,0]⟩,
  ⟨-4, ![0,2,2,2,1,1]⟩,
  ⟨3, ![1,0,0,0,0,0]⟩,
  ⟨4, ![1,0,0,0,0,1]⟩,
  ⟨1, ![1,0,0,0,0,2]⟩,
  ⟨6, ![1,0,0,0,1,0]⟩,
  ⟨8, ![1,0,0,0,1,1]⟩,
  ⟨2, ![1,0,0,0,1,2]⟩,
  ⟨3, ![1,0,0,0,2,0]⟩,
  ⟨4, ![1,0,0,0,2,1]⟩,
  ⟨1, ![1,0,0,0,2,2]⟩,
  ⟨4, ![1,0,0,1,0,0]⟩,
  ⟨6, ![1,0,0,1,0,1]⟩,
  ⟨2, ![1,0,0,1,0,2]⟩,
  ⟨8, ![1,0,0,1,1,0]⟩,
  ⟨12, ![1,0,0,1,1,1]⟩,
  ⟨4, ![1,0,0,1,1,2]⟩,
  ⟨4, ![1,0,0,1,2,0]⟩,
  ⟨6, ![1,0,0,1,2,1]⟩,
  ⟨2, ![1,0,0,1,2,2]⟩,
  ⟨1, ![1,0,0,2,0,0]⟩,
  ⟨2, ![1,0,0,2,0,1]⟩,
  ⟨1, ![1,0,0,2,0,2]⟩,
  ⟨2, ![1,0,0,2,1,0]⟩,
  ⟨4, ![1,0,0,2,1,1]⟩,
  ⟨2, ![1,0,0,2,1,2]⟩,
  ⟨1, ![1,0,0,2,2,0]⟩,
  ⟨2, ![1,0,0,2,2,1]⟩,
  ⟨1, ![1,0,0,2,2,2]⟩,
  ⟨6, ![1,0,1,0,0,0]⟩,
  ⟨8, ![1,0,1,0,0,1]⟩,
  ⟨2, ![1,0,1,0,0,2]⟩,
  ⟨12, ![1,0,1,0,1,0]⟩,
  ⟨16, ![1,0,1,0,1,1]⟩,
  ⟨4, ![1,0,1,0,1,2]⟩,
  ⟨6, ![1,0,1,0,2,0]⟩,
  ⟨8, ![1,0,1,0,2,1]⟩,
  ⟨2, ![1,0,1,0,2,2]⟩,
  ⟨8, ![1,0,1,1,0,0]⟩,
  ⟨8, ![1,0,1,1,0,1]⟩,
  ⟨2, ![1,0,1,1,0,2]⟩,
  ⟨16, ![1,0,1,1,1,0]⟩,
  ⟨16, ![1,0,1,1,1,1]⟩,
  ⟨4, ![1,0,1,1,1,2]⟩,
  ⟨8, ![1,0,1,1,2,0]⟩,
  ⟨8, ![1,0,1,1,2,1]⟩,
  ⟨2, ![1,0,1,1,2,2]⟩,
  ⟨2, ![1,0,1,2,0,0]⟩,
  ⟨2, ![1,0,1,2,0,1]⟩,
  ⟨4, ![1,0,1,2,1,0]⟩,
  ⟨4, ![1,0,1,2,1,1]⟩,
  ⟨2, ![1,0,1,2,2,0]⟩,
  ⟨2, ![1,0,1,2,2,1]⟩,
  ⟨3, ![1,0,2,0,0,0]⟩,
  ⟨4, ![1,0,2,0,0,1]⟩,
  ⟨1, ![1,0,2,0,0,2]⟩,
  ⟨6, ![1,0,2,0,1,0]⟩,
  ⟨8, ![1,0,2,0,1,1]⟩,
  ⟨2, ![1,0,2,0,1,2]⟩,
  ⟨3, ![1,0,2,0,2,0]⟩,
  ⟨4, ![1,0,2,0,2,1]⟩,
  ⟨1, ![1,0,2,0,2,2]⟩,
  ⟨4, ![1,0,2,1,0,0]⟩,
  ⟨2, ![1,0,2,1,0,1]⟩,
  ⟨8, ![1,0,2,1,1,0]⟩,
  ⟨4, ![1,0,2,1,1,1]⟩,
  ⟨4, ![1,0,2,1,2,0]⟩,
  ⟨2, ![1,0,2,1,2,1]⟩,
  ⟨1, ![1,0,2,2,0,0]⟩,
  ⟨2, ![1,0,2,2,1,0]⟩,
  ⟨1, ![1,0,2,2,2,0]⟩,
  ⟨4, ![1,1,0,0,0,0]⟩,
  ⟨6, ![1,1,0,0,0,1]⟩,
  ⟨2, ![1,1,0,0,0,2]⟩,
  ⟨8, ![1,1,0,0,1,0]⟩,
  ⟨8, ![1,1,0,0,1,1]⟩,
  ⟨2, ![1,1,0,0,1,2]⟩,
  ⟨4, ![1,1,0,0,2,0]⟩,
  ⟨2, ![1,1,0,0,2,1]⟩,
  ⟨6, ![1,1,0,1,0,0]⟩,
  ⟨12, ![1,1,0,1,0,1]⟩,
  ⟨6, ![1,1,0,1,0,2]⟩,
  ⟨12, ![1,1,0,1,1,0]⟩,
  ⟨20, ![1,1,0,1,1,1]⟩,
  ⟨10, ![1,1,0,1,1,2]⟩,
  ⟨6, ![1,1,0,1,2,0]⟩,
  ⟨8, ![1,1,0,1,2,1]⟩,
  ⟨4, ![1,1,0,1,2,2]⟩,
  ⟨2, ![1,1,0,2,0,0]⟩,
  ⟨6, ![1,1,0,2,0,1]⟩,
  ⟨4, ![1,1,0,2,0,2]⟩,
  ⟨4, ![1,1,0,2,1,0]⟩,
  ⟨12, ![1,1,0,2,1,1]⟩,
  ⟨8, ![1,1,0,2,1,2]⟩,
  ⟨2, ![1,1,0,2,2,0]⟩,
  ⟨6, ![1,1,0,2,2,1]⟩,
  ⟨4, ![1,1,0,2,2,2]⟩,
  ⟨8, ![1,1,1,0,0,0]⟩,
  ⟨12, ![1,1,1,0,0,1]⟩,
  ⟨4, ![1,1,1,0,0,2]⟩,
  ⟨16, ![1,1,1,0,1,0]⟩,
  ⟨16, ![1,1,1,0,1,1]⟩,
  ⟨4, ![1,1,1,0,1,2]⟩,
  ⟨8, ![1,1,1,0,2,0]⟩,
  ⟨4, ![1,1,1,0,2,1]⟩,
  ⟨12, ![1,1,1,1,0,0]⟩,
  ⟨20, ![1,1,1,1,0,1]⟩,
  ⟨10, ![1,1,1,1,0,2]⟩,
  ⟨20, ![1,1,1,1,1,0]⟩,
  ⟨28, ![1,1,1,1,1,1]⟩,
  ⟨18, ![1,1,1,1,1,2]⟩,
  ⟨8, ![1,1,1,1,2,0]⟩,
  ⟨8, ![1,1,1,1,2,1]⟩,
  ⟨8, ![1,1,1,1,2,2]⟩,
  ⟨4, ![1,1,1,2,0,0]⟩,
  ⟨10, ![1,1,1,2,0,1]⟩,
  ⟨4, ![1,1,1,2,0,2]⟩,
  ⟨6, ![1,1,1,2,1,0]⟩,
  ⟨18, ![1,1,1,2,1,1]⟩,
  ⟨8, ![1,1,1,2,1,2]⟩,
  ⟨2, ![1,1,1,2,2,0]⟩,
  ⟨8, ![1,1,1,2,2,1]⟩,
  ⟨4, ![1,1,1,2,2,2]⟩,
  ⟨4, ![1,1,2,0,0,0]⟩,
  ⟨6, ![1,1,2,0,0,1]⟩,
  ⟨2, ![1,1,2,0,0,2]⟩,
  ⟨8, ![1,1,2,0,1,0]⟩,
  ⟨8, ![1,1,2,0,1,1]⟩,
  ⟨2, ![1,1,2,0,1,2]⟩,
  ⟨4, ![1,1,2,0,2,0]⟩,
  ⟨2, ![1,1,2,0,2,1]⟩,
  ⟨6, ![1,1,2,1,0,0]⟩,
  ⟨8, ![1,1,2,1,0,1]⟩,
  ⟨4, ![1,1,2,1,0,2]⟩,
  ⟨8, ![1,1,2,1,1,0]⟩,
  ⟨8, ![1,1,2,1,1,1]⟩,
  ⟨8, ![1,1,2,1,1,2]⟩,
  ⟨2, ![1,1,2,1,2,0]⟩,
  ⟨4, ![1,1,2,1,2,2]⟩,
  ⟨2, ![1,1,2,2,0,0]⟩,
  ⟨4, ![1,1,2,2,0,1]⟩,
  ⟨2, ![1,1,2,2,1,0]⟩,
  ⟨8, ![1,1,2,2,1,1]⟩,
  ⟨4, ![1,1,2,2,2,1]⟩,
  ⟨1, ![1,2,0,0,0,0]⟩,
  ⟨2, ![1,2,0,0,0,1]⟩,
  ⟨1, ![1,2,0,0,0,2]⟩,
  ⟨2, ![1,2,0,0,1,0]⟩,
  ⟨2, ![1,2,0,0,1,1]⟩,
  ⟨1, ![1,2,0,0,2,0]⟩,
  ⟨2, ![1,2,0,1,0,0]⟩,
  ⟨6, ![1,2,0,1,0,1]⟩,
  ⟨4, ![1,2,0,1,0,2]⟩,
  ⟨4, ![1,2,0,1,1,0]⟩,
  ⟨10, ![1,2,0,1,1,1]⟩,
  ⟨4, ![1,2,0,1,1,2]⟩,
  ⟨2, ![1,2,0,1,2,0]⟩,
  ⟨4, ![1,2,0,1,2,1]⟩,
  ⟨1, ![1,2,0,2,0,0]⟩,
  ⟨4, ![1,2,0,2,0,1]⟩,
  ⟨3, ![1,2,0,2,0,2]⟩,
  ⟨2, ![1,2,0,2,1,0]⟩,
  ⟨8, ![1,2,0,2,1,1]⟩,
  ⟨4, ![1,2,0,2,1,2]⟩,
  ⟨1, ![1,2,0,2,2,0]⟩,
  ⟨4, ![1,2,0,2,2,1]⟩,
  ⟨2, ![1,2,1,0,0,0]⟩,
  ⟨4, ![1,2,1,0,0,1]⟩,
  ⟨2, ![1,2,1,0,0,2]⟩,
  ⟨4, ![1,2,1,0,1,0]⟩,
  ⟨4, ![1,2,1,0,1,1]⟩,
  ⟨2, ![1,2,1,0,2,0]⟩,
  ⟨4, ![1,2,1,1,0,0]⟩,
  ⟨12, ![1,2,1,1,0,1]⟩,
  ⟨8, ![1,2,1,1,0,2]⟩,
  ⟨6, ![1,2,1,1,1,0]⟩,
  ⟨18, ![1,2,1,1,1,1]⟩,
  ⟨8, ![1,2,1,1,1,2]⟩,
  ⟨2, ![1,2,1,1,2,0]⟩,
  ⟨8, ![1,2,1,1,2,1]⟩,
  ⟨2, ![1,2,1,2,0,0]⟩,
  ⟨8, ![1,2,1,2,0,1]⟩,
  ⟨4, ![1,2,1,2,0,2]⟩,
  ⟨2, ![1,2,1,2,1,0]⟩,
  ⟨12, ![1,2,1,2,1,1]⟩,
  ⟨4, ![1,2,1,2,1,2]⟩,
  ⟨4, ![1,2,1,2,2,1]⟩,
  ⟨1, ![1,2,2,0,0,0]⟩,
  ⟨2, ![1,2,2,0,0,1]⟩,
  ⟨1, ![1,2,2,0,0,2]⟩,
  ⟨2, ![1,2,2,0,1,0]⟩,
  ⟨2, ![1,2,2,0,1,1]⟩,
  ⟨1, ![1,2,2,0,2,0]⟩,
  ⟨2, ![1,2,2,1,0,0]⟩,
  ⟨6, ![1,2,2,1,0,1]⟩,
  ⟨4, ![1,2,2,1,0,2]⟩,
  ⟨2, ![1,2,2,1,1,0]⟩,
  ⟨8, ![1,2,2,1,1,1]⟩,
  ⟨4, ![1,2,2,1,1,2]⟩,
  ⟨4, ![1,2,2,1,2,1]⟩,
  ⟨1, ![1,2,2,2,0,0]⟩,
  ⟨4, ![1,2,2,2,0,1]⟩,
  ⟨4, ![1,2,2,2,1,1]⟩,
  ⟨3, ![2,0,0,0,0,0]⟩,
  ⟨2, ![2,0,0,0,0,1]⟩,
  ⟨6, ![2,0,0,0,1,0]⟩,
  ⟨4, ![2,0,0,0,1,1]⟩,
  ⟨3, ![2,0,0,0,2,0]⟩,
  ⟨2, ![2,0,0,0,2,1]⟩,
  ⟨2, ![2,0,0,1,0,0]⟩,
  ⟨3, ![2,0,0,1,0,1]⟩,
  ⟨1, ![2,0,0,1,0,2]⟩,
  ⟨4, ![2,0,0,1,1,0]⟩,
  ⟨6, ![2,0,0,1,1,1]⟩,
  ⟨2, ![2,0,0,1,1,2]⟩,
  ⟨2, ![2,0,0,1,2,0]⟩,
  ⟨3, ![2,0,0,1,2,1]⟩,
  ⟨1, ![2,0,0,1,2,2]⟩,
  ⟨1, ![2,0,0,2,0,1]⟩,
  ⟨1, ![2,0,0,2,0,2]⟩,
  ⟨2, ![2,0,0,2,1,1]⟩,
  ⟨2, ![2,0,0,2,1,2]⟩,
  ⟨1, ![2,0,0,2,2,1]⟩,
  ⟨1, ![2,0,0,2,2,2]⟩,
  ⟨6, ![2,0,1,0,0,0]⟩,
  ⟨4, ![2,0,1,0,0,1]⟩,
  ⟨12, ![2,0,1,0,1,0]⟩,
  ⟨8, ![2,0,1,0,1,1]⟩,
  ⟨6, ![2,0,1,0,2,0]⟩,
  ⟨4, ![2,0,1,0,2,1]⟩,
  ⟨4, ![2,0,1,1,0,0]⟩,
  ⟨4, ![2,0,1,1,0,1]⟩,
  ⟨2, ![2,0,1,1,0,2]⟩,
  ⟨8, ![2,0,1,1,1,0]⟩,
  ⟨8, ![2,0,1,1,1,1]⟩,
  ⟨4, ![2,0,1,1,1,2]⟩,
  ⟨4, ![2,0,1,1,2,0]⟩,
  ⟨4, ![2,0,1,1,2,1]⟩,
  ⟨2, ![2,0,1,1,2,2]⟩,
  ⟨2, ![2,0,1,2,0,1]⟩,
  ⟨1, ![2,0,1,2,0,2]⟩,
  ⟨4, ![2,0,1,2,1,1]⟩,
  ⟨2, ![2,0,1,2,1,2]⟩,
  ⟨2, ![2,0,1,2,2,1]⟩,
  ⟨1, ![2,0,1,2,2,2]⟩,
  ⟨3, ![2,0,2,0,0,0]⟩,
  ⟨2, ![2,0,2,0,0,1]⟩,
  ⟨6, ![2,0,2,0,1,0]⟩,
  ⟨4, ![2,0,2,0,1,1]⟩,
  ⟨3, ![2,0,2,0,2,0]⟩,
  ⟨2, ![2,0,2,0,2,1]⟩,
  ⟨2, ![2,0,2,1,0,0]⟩,
  ⟨1, ![2,0,2,1,0,1]⟩,
  ⟨1, ![2,0,2,1,0,2]⟩,
  ⟨4, ![2,0,2,1,1,0]⟩,
  ⟨2, ![2,0,2,1,1,1]⟩,
  ⟨2, ![2,0,2,1,1,2]⟩,
  ⟨2, ![2,0,2,1,2,0]⟩,
  ⟨1, ![2,0,2,1,2,1]⟩,
  ⟨1, ![2,0,2,1,2,2]⟩,
  ⟨1, ![2,0,2,2,0,1]⟩,
  ⟨2, ![2,0,2,2,1,1]⟩,
  ⟨1, ![2,0,2,2,2,1]⟩,
  ⟨2, ![2,1,0,0,0,0]⟩,
  ⟨3, ![2,1,0,0,0,1]⟩,
  ⟨1, ![2,1,0,0,0,2]⟩,
  ⟨4, ![2,1,0,0,1,0]⟩,
  ⟨4, ![2,1,0,0,1,1]⟩,
  ⟨2, ![2,1,0,0,1,2]⟩,
  ⟨2, ![2,1,0,0,2,0]⟩,
  ⟨1, ![2,1,0,0,2,1]⟩,
  ⟨1, ![2,1,0,0,2,2]⟩,
  ⟨3, ![2,1,0,1,0,0]⟩,
  ⟨6, ![2,1,0,1,0,1]⟩,
  ⟨1, ![2,1,0,1,0,2]⟩,
  ⟨6, ![2,1,0,1,1,0]⟩,
  ⟨12, ![2,1,0,1,1,1]⟩,
  ⟨1, ![2,1,0,1,1,2]⟩,
  ⟨3, ![2,1,0,1,2,0]⟩,
  ⟨6, ![2,1,0,1,2,1]⟩,
  ⟨1, ![2,1,0,2,0,0]⟩,
  ⟨1, ![2,1,0,2,0,1]⟩,
  ⟨2, ![2,1,0,2,1,0]⟩,
  ⟨3, ![2,1,0,2,1,1]⟩,
  ⟨1, ![2,1,0,2,2,0]⟩,
  ⟨2, ![2,1,0,2,2,1]⟩,
  ⟨4, ![2,1,1,0,0,0]⟩,
  ⟨6, ![2,1,1,0,0,1]⟩,
  ⟨2, ![2,1,1,0,0,2]⟩,
  ⟨8, ![2,1,1,0,1,0]⟩,
  ⟨8, ![2,1,1,0,1,1]⟩,
  ⟨4, ![2,1,1,0,1,2]⟩,
  ⟨4, ![2,1,1,0,2,0]⟩,
  ⟨2, ![2,1,1,0,2,1]⟩,
  ⟨2, ![2,1,1,0,2,2]⟩,
  ⟨6, ![2,1,1,1,0,0]⟩,
  ⟨12, ![2,1,1,1,0,1]⟩,
  ⟨1, ![2,1,1,1,0,2]⟩,
  ⟨10, ![2,1,1,1,1,0]⟩,
  ⟨24, ![2,1,1,1,1,1]⟩,
  ⟨1, ![2,1,1,1,1,2]⟩,
  ⟨4, ![2,1,1,1,2,0]⟩,
  ⟨12, ![2,1,1,1,2,1]⟩,
  ⟨2, ![2,1,1,2,0,0]⟩,
  ⟨1, ![2,1,1,2,0,1]⟩,
  ⟨4, ![2,1,1,2,1,0]⟩,
  ⟨3, ![2,1,1,2,1,1]⟩,
  ⟨2, ![2,1,1,2,2,0]⟩,
  ⟨2, ![2,1,1,2,2,1]⟩,
  ⟨2, ![2,1,2,0,0,0]⟩,
  ⟨3, ![2,1,2,0,0,1]⟩,
  ⟨1, ![2,1,2,0,0,2]⟩,
  ⟨4, ![2,1,2,0,1,0]⟩,
  ⟨4, ![2,1,2,0,1,1]⟩,
  ⟨2, ![2,1,2,0,1,2]⟩,
  ⟨2, ![2,1,2,0,2,0]⟩,
  ⟨1, ![2,1,2,0,2,1]⟩,
  ⟨1, ![2,1,2,0,2,2]⟩,
  ⟨3, ![2,1,2,1,0,0]⟩,
  ⟨6, ![2,1,2,1,0,1]⟩,
  ⟨4, ![2,1,2,1,1,0]⟩,
  ⟨12, ![2,1,2,1,1,1]⟩,
  ⟨1, ![2,1,2,1,2,0]⟩,
  ⟨6, ![2,1,2,1,2,1]⟩,
  ⟨1, ![2,1,2,2,0,0]⟩,
  ⟨2, ![2,1,2,2,1,0]⟩,
  ⟨1, ![2,1,2,2,2,0]⟩,
  ⟨1, ![2,2,0,0,0,1]⟩,
  ⟨1, ![2,2,0,0,0,2]⟩,
  ⟨2, ![2,2,0,0,1,1]⟩,
  ⟨1, ![2,2,0,0,1,2]⟩,
  ⟨1, ![2,2,0,0,2,1]⟩,
  ⟨1, ![2,2,0,1,0,0]⟩,
  ⟨1, ![2,2,0,1,0,1]⟩,
  ⟨2, ![2,2,0,1,1,0]⟩,
  ⟨1, ![2,2,0,1,1,1]⟩,
  ⟨1, ![2,2,0,1,2,0]⟩,
  ⟨1, ![2,2,0,2,0,0]⟩,
  ⟨2, ![2,2,0,2,1,0]⟩,
  ⟨1, ![2,2,0,2,2,0]⟩,
  ⟨2, ![2,2,1,0,0,1]⟩,
  ⟨2, ![2,2,1,0,0,2]⟩,
  ⟨4, ![2,2,1,0,1,1]⟩,
  ⟨2, ![2,2,1,0,1,2]⟩,
  ⟨2, ![2,2,1,0,2,1]⟩,
  ⟨2, ![2,2,1,1,0,0]⟩,
  ⟨3, ![2,2,1,1,0,1]⟩,
  ⟨4, ![2,2,1,1,1,0]⟩,
  ⟨3, ![2,2,1,1,1,1]⟩,
  ⟨2, ![2,2,1,1,2,0]⟩,
  ⟨2, ![2,2,1,2,0,0]⟩,
  ⟨3, ![2,2,1,2,1,0]⟩,
  ⟨1, ![2,2,1,2,2,0]⟩,
  ⟨1, ![2,2,2,0,0,1]⟩,
  ⟨1, ![2,2,2,0,0,2]⟩,
  ⟨2, ![2,2,2,0,1,1]⟩,
  ⟨1, ![2,2,2,0,1,2]⟩,
  ⟨1, ![2,2,2,0,2,1]⟩,
  ⟨1, ![2,2,2,1,0,0]⟩,
  ⟨2, ![2,2,2,1,0,1]⟩,
  ⟨2, ![2,2,2,1,1,0]⟩,
  ⟨2, ![2,2,2,1,1,1]⟩,
  ⟨1, ![2,2,2,1,2,0]⟩,
  ⟨1, ![2,2,2,2,0,0]⟩,
  ⟨1, ![2,2,2,2,1,0]⟩,
  ⟨1, ![3,0,0,0,0,0]⟩,
  ⟨2, ![3,0,0,0,1,0]⟩,
  ⟨1, ![3,0,0,0,2,0]⟩,
  ⟨1, ![3,0,0,1,0,1]⟩,
  ⟨2, ![3,0,0,1,1,1]⟩,
  ⟨1, ![3,0,0,1,2,1]⟩,
  ⟨2, ![3,0,1,0,0,0]⟩,
  ⟨4, ![3,0,1,0,1,0]⟩,
  ⟨2, ![3,0,1,0,2,0]⟩,
  ⟨2, ![3,0,1,1,0,1]⟩,
  ⟨4, ![3,0,1,1,1,1]⟩,
  ⟨2, ![3,0,1,1,2,1]⟩,
  ⟨1, ![3,0,2,0,0,0]⟩,
  ⟨2, ![3,0,2,0,1,0]⟩,
  ⟨1, ![3,0,2,0,2,0]⟩,
  ⟨1, ![3,0,2,1,0,1]⟩,
  ⟨2, ![3,0,2,1,1,1]⟩,
  ⟨1, ![3,0,2,1,2,1]⟩,
  ⟨1, ![3,1,0,0,0,1]⟩,
  ⟨2, ![3,1,0,0,1,1]⟩,
  ⟨1, ![3,1,0,0,2,1]⟩,
  ⟨1, ![3,1,0,1,0,0]⟩,
  ⟨2, ![3,1,0,1,1,0]⟩,
  ⟨1, ![3,1,0,1,2,0]⟩,
  ⟨2, ![3,1,1,0,0,1]⟩,
  ⟨4, ![3,1,1,0,1,1]⟩,
  ⟨2, ![3,1,1,0,2,1]⟩,
  ⟨2, ![3,1,1,1,0,0]⟩,
  ⟨4, ![3,1,1,1,1,0]⟩,
  ⟨2, ![3,1,1,1,2,0]⟩,
  ⟨1, ![3,1,2,0,0,1]⟩,
  ⟨2, ![3,1,2,0,1,1]⟩,
  ⟨1, ![3,1,2,0,2,1]⟩,
  ⟨1, ![3,1,2,1,0,0]⟩,
  ⟨2, ![3,1,2,1,1,0]⟩,
  ⟨1, ![3,1,2,1,2,0]⟩]

def terms (j : Fin 103) : List (SectionPolynomial.Term 6) :=
  if j = 87 then row87 else if j = 88 then row88 else if j = 101 then row101 else []

end OMA.MDO4.SixSectionData

namespace OMA.MDO4.GaleNumeratorSection.Six

open GaleHeightNumerator (numerator)

open GaleMatchingCoordinates (extend)

open GalePackedHomogeneous (checkShifted)

open SixSectionData (axes terms)

def bits : ℕ := 69

def boundsCheck (j : Fin 103) : Bool :=
  fitsDegree (terms j) &&
    decide (fastMass (axes j) + comparisonMass (axes j) (terms j) < 2^bits)

end OMA.MDO4.GaleNumeratorSection.Six

namespace OMA.MDO4.GaleNumeratorSection.Six

open GaleHeightNumerator (numerator)

open GaleMatchingCoordinates (extend)

open GalePackedHomogeneous (SeparatesSubsets eval_eq_of_shifted_subset_checks)

open SixSectionData (axes terms)

theorem identity_of_subset_checks {m : ℕ} (w : Fin m → Fin 7 → ℕ)
    (hw : SeparatesSubsets w 10) (hz : ∀ r, w r (Fin.last 6) = 0)
    (j : Fin 103) (hb : boundsCheck j = true)
    (hp : ∀ r, fastCheck (axes j) (terms j) (w r) bits = true) (x : Fin 6 → ℝ) :
    numerator (sectionGap (axes j) x) =
      (-12:ℝ)*12^10*extend (sectionGap (axes j) x) 2*SectionPolynomial.value x (terms j) := by
  simp only [boundsCheck, Bool.and_eq_true, decide_eq_true_eq, fastMass_eq, comparisonMass_eq] at hb
  have he := eval_eq_of_shifted_subset_checks hw bits (sectionNumerator (axes j))
    (comparison (axes j) (terms j))
    (fun r => checkShifted_of_fastCheck _ _ _ _ (hz r) hb.1 hb.2 (hp r)) (Fin.snoc x 1)
  rwa [eval_sectionNumerator_at, eval_comparison _ _ hb.1] at he

end OMA.MDO4.GaleNumeratorSection.Six

namespace OMA.MDO4.GalePeelingCheck

open GalePackedHomogeneous (SeparatesSubsets listRepeated listRepeated_of_collision)

variable {A B : Type*}

private def multiplicities [AddMonoid A] (a : A) (tail : ℕ → A → List A) : ℕ → A → List A
  | 0, base => [base]
  | d+1, base => tail (d+1) base ++ multiplicities a tail d (base+a)

private def enumerate [AddMonoid A] : List A → ℕ → A → List A
  | [], 0, base => [base]
  | [], _+1, _ => []
  | a::l, d, base => multiplicities a (enumerate l) d base

private theorem enumerate_zero [AddMonoid A] (l : List A) (base : A) :
    enumerate l 0 base = [base] := by cases l <;> rfl

private theorem enumerate_succ [AddMonoid A] (a : A) (l : List A) (d : ℕ) (base : A) :
    enumerate (a::l) (d+1) base = enumerate l (d+1) base ++ enumerate (a::l) d (base+a) := rfl

private theorem map_multiplicities [AddMonoid A] [AddMonoid B] (f : A →+ B) (a : A)
    (p : ℕ → A → List A) (q : ℕ → B → List B)
    (h : ∀ d base, (p d base).map f = q d (f base)) (d : ℕ) (base : A) :
    (multiplicities a p d base).map f = multiplicities (f a) q d (f base) := by
  induction d generalizing base with
  | zero => rfl
  | succ d ih => simp only [multiplicities, List.map_append, h, ih, map_add]

private theorem map_enumerate [AddMonoid A] [AddMonoid B] (f : A →+ B)
    (l : List A) (d : ℕ) (base : A) :
    (enumerate l d base).map f = enumerate (l.map f) d (f base) := by
  induction l generalizing d base with
  | nil => cases d <;> rfl
  | cons a l ih => exact map_multiplicities f a _ _ ih d base

private theorem mem_enumerate (xs : List A) (d : ℕ) (s base : Multiset A)
    (hd : s.card = d) (hs : ∀ a ∈ s, a ∈ xs) :
    base+s ∈ enumerate (xs.map fun a => ({a} : Multiset A)) d base := by
  classical
  induction d generalizing xs s base with
  | zero =>
    rw [Multiset.card_eq_zero.mp hd, add_zero, enumerate_zero]
    exact List.mem_singleton_self base
  | succ d ih =>
    induction xs with
    | nil =>
      obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < s.card)
      exact False.elim (List.not_mem_nil (hs a ha))
    | cons a xs ihxs =>
      rw [List.map_cons, enumerate_succ, List.mem_append]
      by_cases ha : a ∈ s
      · right
        have hc : (s.erase a).card = d := by
          simpa only [hd, Nat.pred_succ] using Multiset.card_erase_of_mem ha
        have h := ih (a::xs) (s.erase a) (base+{a}) hc
          (fun x hx => hs x (Multiset.mem_of_mem_erase hx))
        simpa only [List.map_cons, add_assoc, Multiset.singleton_add, Multiset.cons_erase ha] using h
      · left
        exact ihxs fun x hx =>
          (List.mem_cons.mp (hs x hx)).resolve_left (fun eq => ha (eq ▸ hx))

private abbrev Key := ℕ × ℕ

private def key {n : ℕ} (w : Fin 2 → Fin n → ℕ) : Multiset (Fin n) →+ Key where
  toFun s := ((s.map (w 0)).sum, (s.map (w 1)).sum)
  map_zero' := rfl
  map_add' a b := by simp only [Multiset.map_add, Multiset.sum_add, Prod.mk_add_mk]

private def labelled (n d : ℕ) : List (Multiset (Fin n)) :=
  enumerate ((List.finRange n).map fun a => ({a} : Multiset (Fin n))) d 0

private def keys {n : ℕ} (w : Fin 2 → Fin n → ℕ) (d : ℕ) : List Key :=
  enumerate ((List.finRange n).map fun i => (w 0 i, w 1 i)) d 0

private theorem labelled_keys {n : ℕ} (w : Fin 2 → Fin n → ℕ) (d : ℕ) :
    (labelled n d).map (key w) = keys w d := by
  rw [labelled, map_enumerate, map_zero, List.map_map, keys]
  congr 1

private def forceNat (x : ℕ) (f : ℕ → A) : A :=
  match x with
  | 0 => f 0
  | n+1 => f (n+1)

@[simp] private theorem forceNat_eq (x : ℕ) (f : ℕ → A) : forceNat x f = f x := by
  cases x <;> rfl

private def peel (f : A → Key) (xs : List A) : List A :=
  forceNat (listRepeated (xs.map fun x => (f x).1)) fun left =>
    forceNat (listRepeated (xs.map fun x => (f x).2)) fun right =>
      xs.filter fun x => left.testBit (f x).1 && right.testBit (f x).2

private theorem map_peel (f : A → Key) (xs : List A) :
    (peel f xs).map f = peel id (xs.map f) := by
  simp only [peel, forceNat_eq, List.filter_map, List.map_map, Function.comp_def, id_eq]

private def peelAll (f : A → Key) : ℕ → List A → List A
  | 0, xs => xs
  | rounds+1, xs => peelAll f rounds (peel f xs)

private theorem map_peelAll (f : A → Key) (rounds : ℕ) (xs : List A) :
    (peelAll f rounds xs).map f = peelAll id rounds (xs.map f) := by
  induction rounds generalizing xs with
  | zero => rfl
  | succ rounds ih => rw [peelAll, ih, map_peel, peelAll]

private theorem peel_preserves (f : A → Key) (S : Finset A)
    (left : ∀ a ∈ S, ∃ b ∈ S, b ≠ a ∧ (f b).1 = (f a).1)
    (right : ∀ a ∈ S, ∃ b ∈ S, b ≠ a ∧ (f b).2 = (f a).2)
    (rounds : ℕ) (xs : List A) (h : ∀ a ∈ S, a ∈ xs) :
    ∀ a ∈ S, a ∈ peelAll f rounds xs := by
  induction rounds generalizing xs with
  | zero => exact h
  | succ rounds ih =>
    apply ih
    intro a ha
    obtain ⟨b,hb,hne,hkey⟩ := left a ha
    obtain ⟨c,hc,hne',hkey'⟩ := right a ha
    simpa only [peel, forceNat_eq, List.mem_filter, Bool.and_eq_true] using
      ⟨h a ha, listRepeated_of_collision (fun x => (f x).1) xs (h a ha) (h b hb) hne hkey,
        listRepeated_of_collision (fun x => (f x).2) xs (h a ha) (h c hc) hne' hkey'⟩

private theorem separates_of_empty {n : ℕ} (w : Fin 2 → Fin n → ℕ) (d rounds : ℕ)
    (h : peelAll id rounds (keys w d) = []) : SeparatesSubsets w d := by
  classical
  intro S hd hnonempty
  by_contra hn
  have coll (a : Multiset (Fin n)) (ha : a ∈ S) (j : Fin 2) :
      ∃ b ∈ S, b ≠ a ∧ (b.map (w j)).sum = (a.map (w j)).sum := by
    by_contra hb
    apply hn
    refine ⟨a,ha,j,?_⟩
    intro b hs hk
    by_contra ne
    exact hb ⟨b,hs,ne,hk⟩
  obtain ⟨a,ha⟩ := hnonempty
  have hin := peel_preserves (key w) S (fun a ha => coll a ha 0) (fun a ha => coll a ha 1)
    rounds (labelled n d) (fun a ha => by
      simpa only [labelled, zero_add] using
        mem_enumerate (List.finRange n) d a 0 (hd a ha) (fun i _ => List.mem_finRange i)) a ha
  have hmap : key w a ∈ (peelAll (key w) rounds (labelled n d)).map (key w) :=
    List.mem_map.mpr ⟨a,hin,rfl⟩
  rw [map_peelAll, labelled_keys, h] at hmap
  exact List.not_mem_nil hmap

def weights : Fin 2 → Fin 7 → ℕ :=
  ![![1181,1476,331,1026,167,636,0], ![678,1142,788,1186,773,1354,0]]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem empty_after_peeling : peelAll id 10 (keys weights 10) = [] := by
  decide +kernel

theorem separatesSubsets : SeparatesSubsets weights 10 :=
  separates_of_empty weights 10 10 empty_after_peeling

end OMA.MDO4.GalePeelingCheck

namespace OMA.MDO4.Principal87Scalar

def value (c₀ c₁ c₂ a : ℝ) : ℝ := c₀+a*c₁+a^2*c₂

private theorem mono (c₀ c₁ c₂ : ℝ) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : value c₀ c₁ c₂ a ≤ value c₀ c₁ c₂ b := by
  unfold value
  linarith only [mul_le_mul_of_nonneg_right hab h₁,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2) h₂]

private theorem concave_pos (c₀ c₁ c₂ : ℝ) (hc : c₂ ≤ 0) {l a r : ℝ}
    (hl : l ≤ a) (hr : a ≤ r) (hlr : l < r)
    (hL : 0 < value c₀ c₁ c₂ l) (hR : 0 < value c₀ c₁ c₂ r) : 0 < value c₀ c₁ c₂ a := by
  have hn := mul_nonneg (mul_nonneg (sub_nonneg.mpr hlr.le) (neg_nonneg.mpr hc))
    (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr))
  have hi : 0 < (r-a)*value c₀ c₁ c₂ l+(a-l)*value c₀ c₁ c₂ r := by
    by_cases ha : a = l
    · rw [ha,sub_self,zero_mul,add_zero]
      exact mul_pos (sub_pos.mpr hlr) hL
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr) hL.le)
        (mul_pos (sub_pos.mpr (lt_of_le_of_ne hl (Ne.symm ha))) hR)
  have he : (r-l)*value c₀ c₁ c₂ a = (r-a)*value c₀ c₁ c₂ l+(a-l)*value c₀ c₁ c₂ r +
      (r-l)*(-c₂)*((a-l)*(r-a)) := by
    unfold value
    ring
  have h := lt_of_lt_of_le hi (le_add_of_nonneg_right hn)
  rw [← he] at h
  exact pos_of_mul_pos_right h (sub_nonneg.mpr hlr.le)

theorem lower (c₀ c₁ c₂ a t : ℝ) (h₁ : 0 ≤ c₁) (ha : 0 ≤ a) (ha₁ : a < 1)
    (ht₀ : 0 ≤ t) (ht₁ : t < 1) (hOne : 0 < value c₀ c₁ c₂ 1) (hCut : 0 < value c₀ c₁ c₂ t)
    (hq : value c₀ c₁ c₂ a = 0) : a < t ∧ c₀ ≤ 0 := by
  rcases le_total 0 c₂ with hc|hc
  · refine ⟨?_,?_⟩
    · by_contra! h
      linarith only [hCut,mono c₀ c₁ c₂ h₁ hc ht₀ h,hq]
    · have hm := mono c₀ c₁ c₂ h₁ hc le_rfl ha
      simpa [value] using (show value c₀ c₁ c₂ 0 ≤ 0 from hq ▸ hm)
  · refine ⟨?_,?_⟩
    · by_contra! h
      linarith only [concave_pos c₀ c₁ c₂ hc h ha₁.le ht₁ hCut hOne,hq]
    · by_contra! h
      have hp : 0 < value c₀ c₁ c₂ 0 := by simpa [value] using h
      linarith only [concave_pos c₀ c₁ c₂ hc ha ha₁.le zero_lt_one hp hOne,hq]

theorem higher (c₀ c₁ c₂ a t : ℝ) (h₁ : 0 ≤ c₁) (ha₁ : 1 < a)
    (ht : 1 < t) (hOne : 0 < value c₀ c₁ c₂ 1) (hCut : 0 < value c₀ c₁ c₂ t)
    (hq : value c₀ c₁ c₂ a = 0) : c₂ < 0 ∧ t < a := by
  have hc : c₂ < 0 := by
    by_contra! h
    linarith only [hOne,mono c₀ c₁ c₂ h₁ h zero_le_one ha₁.le,hq]
  refine ⟨hc,?_⟩
  by_contra! h
  linarith only [concave_pos c₀ c₁ c₂ hc.le ha₁.le h ht hOne hCut,hq]

theorem residual_neg (q₀ q₁ q₂ d₀ d₁ d₂ a k l : ℝ)
    (hq : value q₀ q₁ q₂ a = 0) (hc : q₂ < 0)
    (hl : 0 < l) (ha : k < a*l)
    (hs : 0 < q₂*d₁-d₂*q₁)
    (ht : 0 < l*(q₂*d₀-d₂*q₀)+k*(q₂*d₁-d₂*q₁)) :
    value d₀ d₁ d₂ a < 0 := by
  have hp : 0 < l*((q₂*d₀-d₂*q₀)+a*(q₂*d₁-d₂*q₁)) := by
    have he := add_pos ht (mul_pos (sub_pos.mpr ha) hs)
    linarith only [he]
  have hp' := pos_of_mul_pos_right hp hl.le
  have he : q₂*value d₀ d₁ d₂ a = (q₂*d₀-d₂*q₀)+a*(q₂*d₁-d₂*q₁) := by
    unfold value at hq ⊢
    linear_combination d₂*hq
  rw [← he] at hp'
  exact neg_of_mul_pos_right hp' hc.le

end OMA.MDO4.Principal87Scalar

namespace OMA.MDO4.MixedPrincipalPositiveData

open SectionPolynomial (Term)

private def decode (radix : ℕ) (codes : List (ℕ × ℕ)) : List (Term 5) :=
  codes.map fun (coefficient, exponent) =>
    ⟨coefficient, fun i => exponent / radix^i.val % radix⟩

def atOne : List (Term 5) :=
  decode 3 [(2,0), (4,1), (2,2), (4,3), (8,4), (4,5), (2,6), (4,7), (2,8),
    (5,9), (10,10), (5,11), (10,12), (20,13), (10,14), (5,15), (10,16), (5,17),
    (3,18), (6,19), (3,20), (6,21), (12,22), (6,23), (3,24), (6,25), (3,26),
    (5,27), (10,28), (5,29), (10,30), (20,31), (10,32), (5,33), (10,34), (5,35),
    (8,36), (19,37), (11,38), (19,39), (40,40), (21,41), (11,42), (21,43), (10,44),
    (3,45), (9,46), (6,47), (9,48), (19,49), (10,50), (6,51), (10,52), (4,53),
    (3,54), (6,55), (3,56), (6,57), (12,58), (6,59), (3,60), (6,61), (3,62),
    (3,63), (9,64), (6,65), (9,66), (19,67), (10,68), (6,69), (10,70), (4,71),
    (3,73), (4,74), (3,75), (8,76), (4,77), (4,78), (4,79), (4,81), (8,82),
    (4,83), (8,84), (16,85), (8,86), (4,87), (8,88), (4,89), (10,90), (20,91),
    (10,92), (16,93), (32,94), (16,95), (6,96), (12,97), (6,98), (6,99), (12,100),
    (6,101), (7,102), (14,103), (7,104), (1,105), (2,106), (1,107), (10,108), (16,109),
    (6,110), (20,111), (32,112), (12,113), (10,114), (16,115), (6,116), (19,117), (34,118),
    (15,119), (34,120), (55,121), (21,122), (15,123), (21,124), (6,125), (9,126), (19,127),
    (10,128), (16,129), (24,130), (8,131), (4,132), (4,133), (6,135), (7,136), (1,137),
    (12,138), (14,139), (2,140), (6,141), (7,142), (1,143), (9,144), (16,145), (4,146),
    (19,147), (24,148), (4,149), (10,150), (8,151), (3,153), (8,154), (4,155), (8,156),
    (12,157), (4,159), (2,162), (4,163), (2,164), (4,165), (8,166), (4,167), (2,168),
    (4,169), (2,170), (5,171), (10,172), (5,173), (6,174), (12,175), (6,176), (1,177),
    (2,178), (1,179), (3,180), (6,181), (3,182), (1,183), (2,184), (1,185), (5,189),
    (6,190), (1,191), (10,192), (12,193), (2,194), (5,195), (6,196), (1,197), (11,198),
    (15,199), (4,200), (15,201), (19,202), (4,203), (4,204), (4,205), (6,207), (10,208),
    (4,209), (4,210), (4,211), (3,216), (1,217), (6,219), (2,220), (3,222), (1,223),
    (6,225), (4,226), (10,228), (4,229), (4,231), (4,234), (4,235), (4,237)]

def cutFirst : List (Term 5) :=
  decode 3 [(1,9), (1,10), (1,12), (1,13), (1,18), (1,19), (1,21), (1,22), (1,27),
    (1,28), (1,30), (1,31), (1,36), (1,37), (1,39), (2,40), (1,54), (1,55),
    (1,57), (1,58), (1,90), (1,91), (1,93), (1,94), (1,99), (1,100), (1,108),
    (1,109), (1,111), (1,112), (1,117), (1,135), (1,138)]

def cutSecond : List (Term 5) :=
  decode 4 [(2,0), (5,1), (4,2), (1,3), (5,4), (10,5), (6,6), (1,7), (4,8),
    (6,9), (2,10), (1,12), (1,13), (5,16), (11,17), (8,18), (2,19), (11,20),
    (21,21), (12,22), (2,23), (8,24), (12,25), (4,26), (2,28), (2,29), (3,32),
    (6,33), (4,34), (1,35), (6,36), (11,37), (6,38), (1,39), (4,40), (6,41),
    (2,42), (1,44), (1,45), (5,64), (11,65), (8,66), (2,67), (11,68), (21,69),
    (12,70), (2,71), (8,72), (12,73), (4,74), (2,76), (2,77), (8,80), (17,81),
    (11,82), (2,83), (17,84), (32,85), (16,86), (2,87), (11,88), (16,89), (4,90),
    (2,92), (2,93), (3,96), (6,97), (3,98), (6,100), (10,101), (4,102), (3,104),
    (4,105), (3,128), (6,129), (4,130), (1,131), (6,132), (11,133), (6,134), (1,135),
    (4,136), (6,137), (2,138), (1,140), (1,141), (3,144), (6,145), (3,146), (6,148),
    (10,149), (4,150), (3,152), (4,153), (5,256), (13,257), (11,258), (3,259), (13,260),
    (27,261), (17,262), (3,263), (11,264), (17,265), (6,266), (3,268), (3,269), (11,272),
    (24,273), (17,274), (4,275), (23,276), (43,277), (24,278), (4,279), (16,280), (24,281),
    (8,282), (4,284), (4,285), (6,288), (11,289), (6,290), (1,291), (9,292), (15,293),
    (7,294), (1,295), (5,296), (7,297), (2,298), (1,300), (1,301), (11,320), (23,321),
    (16,322), (4,323), (24,324), (43,325), (24,326), (4,327), (17,328), (24,329), (8,330),
    (4,332), (4,333), (17,336), (32,337), (18,338), (2,339), (32,340), (52,341), (22,342),
    (2,343), (18,344), (22,345), (4,346), (2,348), (2,349), (6,352), (10,353), (4,354),
    (10,356), (12,357), (4,358), (4,360), (4,361), (6,384), (9,385), (5,386), (1,387),
    (11,388), (15,389), (7,390), (1,391), (6,392), (7,393), (2,394), (1,396), (1,397),
    (6,400), (10,401), (4,402), (10,404), (12,405), (4,406), (4,408), (4,409), (4,512),
    (11,513), (10,514), (3,515), (11,516), (24,517), (16,518), (3,519), (10,520), (16,521),
    (6,522), (3,524), (3,525), (8,528), (17,529), (11,530), (2,531), (16,532), (28,533),
    (14,534), (2,535), (10,536), (14,537), (4,538), (2,540), (2,541), (4,544), (6,545),
    (2,546), (5,548), (7,549), (2,550), (2,552), (2,553), (8,576), (16,577), (10,578),
    (2,579), (17,580), (28,581), (14,582), (2,583), (11,584), (14,585), (4,586), (2,588),
    (2,589), (11,592), (18,593), (8,594), (18,596), (26,597), (8,598), (8,600), (8,601),
    (3,608), (4,609), (4,612), (4,613), (4,640), (5,641), (2,642), (6,644), (7,645),
    (2,646), (2,648), (2,649), (3,656), (4,657), (4,660), (4,661), (1,768), (3,769),
    (3,770), (1,771), (3,772), (7,773), (5,774), (1,775), (3,776), (5,777), (2,778),
    (1,780), (1,781), (2,784), (4,785), (2,786), (4,788), (6,789), (2,790), (2,792),
    (2,793), (1,800), (1,801), (1,804), (1,805), (2,832), (4,833), (2,834), (4,836),
    (6,837), (2,838), (2,840), (2,841), (2,848), (2,849), (2,852), (2,853), (1,896),
    (1,897), (1,900), (1,901)]

end OMA.MDO4.MixedPrincipalPositiveData

namespace OMA.MDO4.MixedSingletonPolynomial

open scoped BigOperators Matrix

open BlockGapCoordinates (exceptionalInt ordinaryInt)

open MvPolynomial PolynomialBounds SectionPolynomial SpectralMatching SpectralCubic

abbrev terms : List (Term 6) := SixSectionData.terms 101

private abbrev P := MvPolynomial (Fin 5) ℤ

private def selectPower (n : ℕ) : List (Term 6) → List (Term 5)
  | [] => []
  | t :: l =>
    if t.powers 0 = n then ⟨t.coefficient, t.powers ∘ Fin.succ⟩ :: selectPower n l
    else selectPower n l

def coeffAt {R : Type*} [CommRing R] (n : ℕ) (u : Fin 5 → R) : R :=
  value u (selectPower n terms)

private theorem split_aux {R : Type*} [CommRing R] (a : R) (u : Fin 5 → R)
    (l : List (Term 6)) (hd : ∀ t ∈ l, t.powers 0 ≤ 3) :
    value (Fin.cases a u) l = value u (selectPower 0 l) + a * value u (selectPower 1 l) +
      a^2 * value u (selectPower 2 l) + a^3 * value u (selectPower 3 l) := by
  induction l with
  | nil => simp [value, selectPower]
  | cons t l ih =>
    have hp := hd t (List.mem_cons_self)
    have hl (s : Term 6) (hs : s ∈ l) := hd s (List.mem_cons_of_mem _ hs)
    simp only [value, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ, ih hl]
    interval_cases h : t.powers 0 <;>
      simp [selectPower, h, value, Function.comp_apply, Fin.prod_univ_succ] <;> ring

def powerTerms (n : ℕ) (l : List (Term 6)) : List (Term 5) := selectPower n l

theorem split_value {R : Type*} [CommRing R] (a : R) (u : Fin 5 → R)
    (l : List (Term 6)) (hd : ∀ t ∈ l, t.powers 0 ≤ 3) :
    value (Fin.cases a u) l = value u (powerTerms 0 l) + a*value u (powerTerms 1 l) +
      a^2*value u (powerTerms 2 l) + a^3*value u (powerTerms 3 l) :=
  split_aux a u l hd

theorem coeffAt_eq_powerTerms {R : Type*} [CommRing R] (n : ℕ) (u : Fin 5 → R) :
    coeffAt n u = value u (powerTerms n terms) := rfl

private def pTerms : List (Term 5) :=
  [⟨1, ![0,0,0,0,0]⟩, ⟨1, ![1,0,0,0,0]⟩, ⟨1, ![0,1,0,0,0]⟩,
   ⟨1, ![0,0,1,0,0]⟩, ⟨1, ![0,0,0,1,0]⟩, ⟨1, ![0,0,0,0,1]⟩,
   ⟨1, ![1,1,0,0,0]⟩, ⟨1, ![1,0,1,0,0]⟩, ⟨1, ![1,0,0,1,0]⟩,
   ⟨1, ![1,0,0,0,1]⟩, ⟨1, ![0,1,1,0,0]⟩, ⟨1, ![0,1,0,1,0]⟩,
   ⟨1, ![0,1,0,0,1]⟩, ⟨1, ![0,0,1,1,0]⟩, ⟨1, ![0,0,1,0,1]⟩,
   ⟨1, ![0,0,0,1,1]⟩, ⟨1, ![1,1,1,0,0]⟩, ⟨1, ![1,1,0,1,0]⟩,
   ⟨1, ![1,1,0,0,1]⟩, ⟨1, ![1,0,1,1,0]⟩, ⟨1, ![1,0,1,0,1]⟩,
   ⟨1, ![0,1,1,1,0]⟩, ⟨1, ![0,1,0,1,1]⟩, ⟨1, ![0,0,1,1,1]⟩]

private def eTerms : List (Term 5) := [⟨1, fun _ => 1⟩]

def P₀ {R : Type*} [CommRing R] (u : Fin 5 → R) : R := value u pTerms

theorem P₀_pos (u : Fin 5 → ℝ) (hu : ∀ i, 0 ≤ u i) : 0 < P₀ u := by
  apply value_pos_of_constant u hu <;> decide +kernel

private theorem pDegrees : ∀ i, ∀ t ∈ pTerms, t.powers i ≤ 1 := by decide +kernel

set_option maxRecDepth 50000 in
private theorem zero_degrees : ∀ i, ∀ t ∈ selectPower 0 terms, t.powers i ≤ 2 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem constant_polynomial :
    polynomial (selectPower 0 terms) = polynomial pTerms * (polynomial pTerms - 4*polynomial eTerms) := by
  let p : P := polynomial pTerms
  let e : P := polynomial eTerms
  have hpd (i : Fin 5) : p.degreeOf i ≤ 1 := degreeOf_polynomial_le pTerms i 1 (pDegrees i)
  have hed (i : Fin 5) : e.degreeOf i ≤ 1 := degreeOf_polynomial_le eTerms i 1 (by
    intro t h
    have ht : t = (⟨1, fun _ => 1⟩ : Term 5) := List.mem_singleton.mp h
    rw [ht])
  have hpMass : Majorized p 24 := mono (majorized_polynomial pTerms) (by decide +kernel)
  have heMass : Majorized e 1 := mono (majorized_polynomial eTerms) (by decide +kernel)
  have hqMass : Majorized (p*(p-4*e)) (24*(24+4)) :=
    PolynomialBounds.mul hpMass (PolynomialBounds.sub hpMass
      (PolynomialBounds.mul (by simpa using natConstant (ι := Fin 5) 4) heMass))
  have hzeroMass : Majorized (polynomial (selectPower 0 terms)) 2272 :=
    mono (majorized_polynomial (selectPower 0 terms)) (by decide +kernel)
  apply KroneckerCertificate.eq_of_kronecker_eval_eq 2 _ _ (b := (2 : ℤ)^14) (by decide +kernel)
  · exact fun i => degreeOf_polynomial_le _ i 2 (zero_degrees i)
  · intro i
    have hfour : (4 * e).degreeOf i ≤ 1 := by
      rw [show (4 : P) = C (4 : ℤ) from by norm_num]
      exact (degreeOf_C_mul_le _ _ _).trans (hed i)
    exact (degreeOf_mul_le i p (p-4*e)).trans
      (Nat.add_le_add (hpd i) ((degreeOf_sub_le i p (4*e)).trans (max_le (hpd i) hfour)))
  · intro m
    exact (abs_sub _ _).trans_lt ((add_le_add (abs_coeff_le hzeroMass m) (abs_coeff_le hqMass m)).trans_lt
      (by decide +kernel))
  · simp only [map_mul, map_sub, map_ofNat, eval_polynomial]
    decide +kernel

theorem coeff_zero (u : Fin 5 → ℝ) :
    coeffAt 0 u = P₀ u * (P₀ u - 4 * ∏ i, u i) := by
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) u) constant_polynomial
  rw [map_mul, map_sub, map_mul, map_ofNat, eval₂_polynomial, eval₂_polynomial, eval₂_polynomial] at h
  simpa only [coeffAt, P₀, eTerms, value, Int.cast_one, pow_one, one_mul, add_zero] using h

end OMA.MDO4.MixedSingletonPolynomial

namespace OMA.MDO4.PackedSignCertificate

open scoped BigOperators Polynomial

private def base (w : ℕ) : ℕ := 2^(w+1)

private def midpoint (w : ℕ) : ℕ := 2^w

private theorem midpoint_lt (w : ℕ) : midpoint w < base w := by
  rw [base,midpoint,pow_succ]
  have h := Nat.two_pow_pos w
  omega

private def mask (w n : ℕ) : ℕ := ((1 <<< ((w+1)*n))-1)/(base w-1)*midpoint w

private def packed (b n : ℕ) (a : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range n, a i*b^i

private theorem mask_eq_packed (w n : ℕ) : mask w n = packed (base w) n (fun _ => midpoint w) := by
  have hb : 1 < base w := (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans_lt (midpoint_lt w)
  have h : (∑ i ∈ Finset.range n, (base w)^i) * (base w-1) = (base w)^n-1 :=
    geom_sum_mul_of_one_le hb.le n
  rw [mask, Nat.shiftLeft_eq, one_mul, pow_mul, ← show base w = 2^(w+1) from rfl,
    ← Nat.eq_div_of_mul_eq_left (by omega) h, packed, Finset.sum_mul]
  simp only [mul_comm]

private theorem packed_succ (b n : ℕ) (a : ℕ → ℕ) :
    packed b (n+1) a = b*packed b n (a ∘ Nat.succ)+a 0 := by
  rw [packed, Finset.sum_range_succ', packed, Finset.mul_sum]
  simp only [pow_zero,mul_one,Function.comp_apply,pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem packed_testBit (w n : ℕ) (a : ℕ → ℕ) (ha : ∀ i, a i < base w)
    (j : ℕ) (hj : j < n) :
    (packed (base w) n a).testBit ((w+1)*j+w) = (a j).testBit w := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    rw [packed_succ,base,Nat.testBit_two_pow_mul_add _ (ha 0)]
    cases j with
    | zero => simp
    | succ j =>
      have h : (w+1)*(j+1)+w ≥ w+1 := by simp only [Nat.mul_succ]; omega
      have he : (w+1)*(j+1)+w-(w+1) = (w+1)*j+w := by simp only [Nat.mul_succ]; omega
      rw [if_neg (not_lt_of_ge h),he]
      exact ih (a ∘ Nat.succ) (fun i => ha (i+1)) j (by omega)

def checkValue (w n : ℕ) (v : ℤ) : Bool :=
  let m := mask w n
  let shifted := v+(m : ℤ)
  decide (0 ≤ shifted) && decide (shifted.toNat &&& m = m)

theorem nonneg_coeff_of_check (w n : ℕ) (p : Polynomial ℤ) (hd : p.natDegree < n)
    (hc : ∀ j, |p.coeff j| < (midpoint w : ℤ))
    (hcheck : checkValue w n (p.eval (base w : ℤ)) = true) (j : ℕ) : 0 ≤ p.coeff j := by
  by_cases hj : j < n
  · let a : ℕ → ℕ := fun i => (p.coeff i+(midpoint w : ℤ)).toNat
    have ha (i : ℕ) : (a i : ℤ) = p.coeff i+(midpoint w : ℤ) :=
      Int.toNat_of_nonneg (by linarith only [(abs_lt.mp (hc i)).1])
    have hb (i : ℕ) : a i < base w := by
      have h : (base w : ℤ) = 2*(midpoint w : ℤ) := by simp only [base,midpoint,pow_succ,Nat.cast_mul,Nat.cast_pow]; ring
      have hp := (abs_lt.mp (hc i)).2
      exact_mod_cast (by rw [ha,h]; linarith only [hp] : (a i : ℤ) < (base w : ℤ))
    simp only [checkValue,Bool.and_eq_true,decide_eq_true_eq] at hcheck
    have hvalue : (p.eval (base w : ℤ)+(mask w n : ℤ)).toNat = packed (base w) n a := by
      apply Int.ofNat_inj.mp
      rw [Int.toNat_of_nonneg hcheck.1,mask_eq_packed,Polynomial.eval_eq_sum_range' hd]
      simp only [packed, Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,ha,add_mul,Finset.sum_add_distrib]
    have hbit := congrArg (fun m : ℕ => m.testBit ((w+1)*j+w)) hcheck.2
    rw [Nat.testBit_land,hvalue,mask_eq_packed,packed_testBit w n a hb j hj,
      packed_testBit w n _ (fun _ => midpoint_lt w) j hj] at hbit
    change (Nat.testBit (a j) w && Nat.testBit (2^w) w) = Nat.testBit (2^w) w at hbit
    rw [Nat.testBit_two_pow_self,Bool.and_true] at hbit
    have he : midpoint w ≤ a j := by
      by_contra! hn
      have ht := Nat.testBit_lt_two_pow hn
      rw [ht] at hbit
      contradiction
    have ht : (midpoint w : ℤ) ≤ a j := by exact_mod_cast he
    rw [ha] at ht
    linarith only [ht]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j)]

private def address : {s : ℕ} → (Fin s → ℕ) → (Fin s → ℕ) → ℕ
  | 0, _, _ => 0
  | _s+1, d, a => a 0+(d 0+1)*address (d ∘ Fin.succ) (a ∘ Fin.succ)

private def slots : {s : ℕ} → (Fin s → ℕ) → ℕ
  | 0, _ => 1
  | _s+1, d => (d 0+1)*slots (d ∘ Fin.succ)

private theorem slots_pos {s : ℕ} (d : Fin s → ℕ) : 0 < slots d := by
  induction s with
  | zero => exact Nat.zero_lt_one
  | succ s ih => exact Nat.mul_pos (by omega : 0 < d 0+1) (ih (d ∘ Fin.succ))

private theorem address_lt {s : ℕ} (d a : Fin s → ℕ) (h : ∀ i, a i ≤ d i) : address d a < slots d := by
  induction s with
  | zero => exact Nat.zero_lt_one
  | succ s ih =>
    have ht := ih (d ∘ Fin.succ) (a ∘ Fin.succ) (fun i => h i.succ)
    change a 0+(d 0+1)*address (d ∘ Fin.succ) (a ∘ Fin.succ) < (d 0+1)*slots (d ∘ Fin.succ)
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt ht))
    rw [Nat.mul_succ]
    linarith only [h 0]

private theorem address_injective {s : ℕ} (d a b : Fin s → ℕ) (ha : ∀ i, a i ≤ d i)
    (hb : ∀ i, b i ≤ d i) (he : address d a = address d b) : a = b := by
  induction s with
  | zero => funext i; exact Fin.elim0 i
  | succ s ih =>
    simp only [address] at he
    have h0 : a 0 = b 0 := by
      have hh := congrArg (· % (d 0+1)) he
      simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (ha 0)),
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hb 0))] using hh
    have ht : address (d ∘ Fin.succ) (a ∘ Fin.succ) = address (d ∘ Fin.succ) (b ∘ Fin.succ) := by
      rw [h0] at he
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_left_cancel he)
    have ih' := ih (d ∘ Fin.succ) (a ∘ Fin.succ) (b ∘ Fin.succ) (fun i => ha i.succ) (fun i => hb i.succ) ht
    funext i
    exact Fin.cases h0 (fun j => congrFun ih' j) i

private theorem address_zero {s : ℕ} (d : Fin s → ℕ) : address d (fun _ => 0) = 0 := by
  induction s with
  | zero => rfl
  | succ s ih => simp [address,Function.comp_def,ih]

def place {s : ℕ} (d : Fin s → ℕ) (i : Fin s) : ℕ := address d (fun j => if j = i then 1 else 0)

private theorem place_zero {s : ℕ} (d : Fin (s+1) → ℕ) : place d 0 = 1 := by
  simp [place,address,Function.comp_def,address_zero]

private theorem place_succ {s : ℕ} (d : Fin (s+1) → ℕ) (i : Fin s) :
    place d i.succ = (d 0+1)*place (d ∘ Fin.succ) i := by
  simp [place,address,Function.comp_def,(Fin.succ_ne_zero i).symm]

private theorem address_eq_sum {s : ℕ} (d a : Fin s → ℕ) : address d a = ∑ i, a i*place d i := by
  induction s with
  | zero => simp [address]
  | succ s ih =>
    rw [address,Fin.sum_univ_succ,place_zero,mul_one,ih,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [place_succ]
    simp only [Function.comp_def]
    ring

private noncomputable def encode {s : ℕ} (d : Fin s → ℕ) :
    MvPolynomial (Fin s) ℤ →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.X^(place d i))

private theorem encode_sum {s : ℕ} (d : Fin s → ℕ) (p : MvPolynomial (Fin s) ℤ) :
    encode d p = ∑ a ∈ p.support, Polynomial.monomial (address d a) (p.coeff a) := by
  conv_lhs => rw [p.as_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [encode,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [← pow_mul,Finset.prod_pow_eq_pow_sum,address_eq_sum,Nat.mul_comm,
    Polynomial.C_mul_X_pow_eq_monomial]

private theorem eval_encode {s : ℕ} (d : Fin s → ℕ) (p : MvPolynomial (Fin s) ℤ) (b : ℤ) :
    (encode d p).eval b = MvPolynomial.eval (fun i => b^(place d i)) p := by
  rw [encode_sum,Polynomial.eval_finsetSum,MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro m _
  simp only [Polynomial.eval_monomial,address_eq_sum,← pow_mul,Finset.prod_pow_eq_pow_sum,Nat.mul_comm]

private theorem coeff_encode {s : ℕ} (d : Fin s → ℕ) (p : MvPolynomial (Fin s) ℤ)
    (hd : ∀ i, p.degreeOf i ≤ d i) {m : Fin s →₀ ℕ} (hm : m ∈ p.support) :
    (encode d p).coeff (address d m) = p.coeff m := by
  rw [encode_sum,Polynomial.finsetSum_coeff,Finset.sum_eq_single m]
  · exact Polynomial.coeff_monomial_same _ _
  · intro n hn hnm
    apply Polynomial.coeff_monomial_of_ne
    intro h
    apply hnm
    exact DFunLike.coe_injective (address_injective d n m
      (fun i => MvPolynomial.degreeOf_le_iff.mp (hd i) n hn)
      (fun i => MvPolynomial.degreeOf_le_iff.mp (hd i) m hm) h.symm)
  · intro h; exact (h hm).elim

private theorem coeff_encode_zero {s : ℕ} (d : Fin s → ℕ) (p : MvPolynomial (Fin s) ℤ) (j : ℕ)
    (h : ¬ ∃ m ∈ p.support, address d m = j) : (encode d p).coeff j = 0 := by
  rw [encode_sum,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro m hm
  exact Polynomial.coeff_monomial_of_ne _ (fun h' => h ⟨m,hm,h'.symm⟩)

private theorem encode_degree {s : ℕ} (d : Fin s → ℕ) (p : MvPolynomial (Fin s) ℤ)
    (hd : ∀ i, p.degreeOf i ≤ d i) : (encode d p).natDegree < slots d := by
  have h : (encode d p).natDegree ≤ slots d-1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    apply coeff_encode_zero
    rintro ⟨m,hm,rfl⟩
    have ht := address_lt d m (fun i => MvPolynomial.degreeOf_le_iff.mp (hd i) m hm)
    omega
  have := slots_pos d
  omega

private theorem encoded_coeff_bound {s : ℕ} (d : Fin s → ℕ) (p : MvPolynomial (Fin s) ℤ)
    (hd : ∀ i, p.degreeOf i ≤ d i) {b : ℤ} (hb : 0 < b) (hc : ∀ m, |p.coeff m| < b)
    (j : ℕ) : |(encode d p).coeff j| < b := by
  by_cases h : ∃ m ∈ p.support, address d m = j
  · obtain ⟨a,ha,rfl⟩ := h
    rw [coeff_encode d p hd ha]
    exact hc a
  · rw [coeff_encode_zero d p j h,abs_zero]
    exact hb

def checkBox {s : ℕ} (d : Fin s → ℕ) (w : ℕ) (evalAt : (Fin s → ℤ) → ℤ) : Bool :=
  checkValue w (slots d) (evalAt (fun i => ((1 : ℕ) <<< ((w+1)*place d i) : ℕ)))

theorem nonneg_coeff_of_box {s : ℕ} (d : Fin s → ℕ) (w : ℕ) (p : MvPolynomial (Fin s) ℤ)
    (hd : ∀ i, p.degreeOf i ≤ d i) (hc : ∀ m, |p.coeff m| < (2:ℤ)^w)
    (hcheck : checkBox d w (fun x => MvPolynomial.eval x p) = true) (m : Fin s →₀ ℕ) : 0 ≤ p.coeff m := by
  by_cases hm : m ∈ p.support
  · have hcheck' : checkValue w (slots d) ((encode d p).eval (base w : ℤ)) = true := by
      rw [eval_encode]
      simpa only [checkBox,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul,base] using hcheck
    have hb : 0 < (midpoint w : ℤ) := by exact_mod_cast (Nat.two_pow_pos w)
    have hc' (m : Fin s →₀ ℕ) : |p.coeff m| < (midpoint w : ℤ) := by
      simpa only [midpoint,Nat.cast_pow,Nat.cast_ofNat] using hc m
    rw [← coeff_encode d p hd hm]
    exact nonneg_coeff_of_check w _ _ (encode_degree d p hd) (encoded_coeff_bound d p hd hb hc') hcheck' _
  · rw [MvPolynomial.notMem_support_iff.mp hm]

end OMA.MDO4.PackedSignCertificate

namespace OMA.MDO4.SectionExpression

open MvPolynomial PolynomialBounds SectionPolynomial

variable {s : ℕ}

inductive Expr (s : ℕ)
  | table (l : List (Term s))
  | add (a b : Expr s)
  | mul (a b : Expr s)
  | neg (a : Expr s)

namespace Expr

def value {R : Type*} [CommRing R] : Expr s → (Fin s → R) → R
  | .table l, x => SectionPolynomial.value x l
  | .add a b, x => a.value x + b.value x
  | .mul a b, x => a.value x * b.value x
  | .neg a, x => -a.value x

private noncomputable def poly : Expr s → MvPolynomial (Fin s) ℤ
  | .table l => polynomial l
  | .add a b => a.poly + b.poly
  | .mul a b => a.poly * b.poly
  | .neg a => -a.poly

private def bound : Expr s → ℕ
  | .table l => mass l
  | .add a b => a.bound + b.bound
  | .mul a b => a.bound * b.bound
  | .neg a => a.bound

private def deg (i : Fin s) : Expr s → ℕ
  | .table l => SectionFactorization.exponentBound i l
  | .add a b => max (a.deg i) (b.deg i)
  | .mul a b => a.deg i + b.deg i
  | .neg a => a.deg i

private theorem size (a : Expr s) : Majorized a.poly a.bound := by
  induction a with
  | table l => exact majorized_polynomial l
  | add a b ha hb => exact PolynomialBounds.add ha hb
  | mul a b ha hb => exact PolynomialBounds.mul ha hb
  | neg a ha => exact PolynomialBounds.neg ha

private theorem degree (i : Fin s) (a : Expr s) : a.poly.degreeOf i ≤ a.deg i := by
  induction a with
  | table l => exact SectionFactorization.degree_le_exponentBound i l
  | add a b ha hb => exact (degreeOf_add_le i _ _).trans (max_le_max ha hb)
  | mul a b ha hb => exact (degreeOf_mul_le i _ _).trans (Nat.add_le_add ha hb)
  | neg a ha => simpa only [poly, deg, degreeOf_neg] using ha

private theorem eval₂_poly {R : Type*} [CommRing R] (x : Fin s → R) (a : Expr s) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) x a.poly = a.value x := by
  induction a with
  | table l => exact eval₂_polynomial x l
  | add a b ha hb => simp only [poly, value, map_add, ha, hb]
  | mul a b ha hb => simp only [poly, value, map_mul, ha, hb]
  | neg a ha => simp only [poly, value, map_neg, ha]

private theorem eval_poly (x : Fin s → ℤ) (a : Expr s) :
    MvPolynomial.eval x a.poly = a.value x := by
  induction a with
  | table l => exact eval_polynomial x l
  | add a b ha hb => simp only [poly, value, map_add, ha, hb]
  | mul a b ha hb => simp only [poly, value, map_mul, ha, hb]
  | neg a ha => simp only [poly, value, map_neg, ha]

end Expr

private def base (a b : Expr s) : ℤ := ((a.bound + b.bound + 1 : ℕ) : ℤ)

def check (d : ℕ) (a b : Expr s) : Bool :=
  let x := fun i : Fin s => (base a b)^((d+1)^i.val)
  decide (∀ i, a.deg i ≤ d ∧ b.deg i ≤ d) && decide (a.value x = b.value x)

theorem value_eq_of_check {R : Type*} [CommRing R] (d : ℕ) (a b : Expr s)
    (h : check d a b = true) (x : Fin s → R) : a.value x = b.value x := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd, hv⟩ := h
  have he : a.poly = b.poly := by
    apply KroneckerCertificate.eq_of_kronecker_eval_eq d _ _ (b := base a b)
    · dsimp only [base]
      positivity
    · exact fun i => (a.degree i).trans (hd i).1
    · exact fun i => (b.degree i).trans (hd i).2
    · intro m
      have hm := (abs_sub _ _).trans (add_le_add (abs_coeff_le a.size m) (abs_coeff_le b.size m))
      exact hm.trans_lt (by simp [base])
    · simpa only [Expr.eval_poly] using hv
  rw [← Expr.eval₂_poly, ← Expr.eval₂_poly, he]

def checkNonnegativeAt (d : Fin s → ℕ) (w : ℕ) (e : Expr s) : Bool :=
  decide (e.bound < 2^w) && (decide (∀ i, e.deg i ≤ d i) && PackedSignCertificate.checkBox d w e.value)

def checkNonnegativeAtWith (d : Fin s → ℕ) (w : ℕ) (e : Expr s) (f : (Fin s → ℤ) → ℤ) : Bool :=
  decide (e.bound < 2^w) && (decide (∀ i, e.deg i ≤ d i) && PackedSignCertificate.checkBox d w f)

private theorem coeff_nonneg_of_box_test (d : Fin s → ℕ) (w : ℕ) (e : Expr s)
    (hw : e.bound < 2^w) (hd : ∀ i, e.deg i ≤ d i) (he : PackedSignCertificate.checkBox d w e.value = true)
    (m : Fin s →₀ ℕ) : 0 ≤ e.poly.coeff m := by
  have hc (m : Fin s →₀ ℕ) : |e.poly.coeff m| < (2:ℤ)^w :=
    (abs_coeff_le e.size m).trans_lt (by exact_mod_cast hw)
  exact PackedSignCertificate.nonneg_coeff_of_box d w e.poly (fun i => (e.degree i).trans (hd i)) hc
    (by simpa only [Expr.eval_poly] using he) m

private theorem coeff_nonneg_of_checkAt (d : Fin s → ℕ) (w : ℕ) (e : Expr s)
    (h : checkNonnegativeAt d w e = true) (m : Fin s →₀ ℕ) : 0 ≤ e.poly.coeff m := by
  simp only [checkNonnegativeAt,Bool.and_eq_true,decide_eq_true_eq] at h
  exact coeff_nonneg_of_box_test d w e h.1 h.2.1 h.2.2 m

private theorem nonneg_of_nonneg_coeff (e : Expr s) (h : ∀ m, 0 ≤ e.poly.coeff m)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ e.value x := by
  rw [← Expr.eval₂_poly,e.poly.as_sum,map_sum]
  apply Finset.sum_nonneg
  intro m _
  simp only [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Int.coe_castRingHom]
  exact mul_nonneg (by exact_mod_cast h m)
    (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _)

theorem nonneg_of_checkNonnegativeAt (d : Fin s → ℕ) (w : ℕ) (e : Expr s)
    (h : checkNonnegativeAt d w e = true) (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ e.value x :=
  nonneg_of_nonneg_coeff e (coeff_nonneg_of_checkAt d w e h) x hx

end OMA.MDO4.SectionExpression

namespace OMA.MDO4.MixedPrincipalData

open scoped BigOperators Matrix

open BlockGapCoordinates (exceptionalInt ordinaryInt)

open MixedSingletonPolynomial (powerTerms P₀)

open SectionExpression (Expr)

open SectionPolynomial (Term value)

open SpectralMatching SpectralCubic

abbrev axes : Fin 6 ↪ Fin 13 := SixSectionData.axes 87

abbrev terms : List (Term 6) := SixSectionData.terms 87

set_option maxRecDepth 50000 in
private theorem first_degree : ∀ t ∈ terms, t.powers 0 ≤ 2 := by decide +kernel

set_option maxRecDepth 50000 in
private theorem degree_three_empty : (powerTerms 3 terms).length = 0 := by decide +kernel

def coefficientTable (j : ℕ) : List (Term 5) := powerTerms j terms

def coefficient {R : Type*} [CommRing R] (j : ℕ) (u : Fin 5 → R) : R :=
  value u (coefficientTable j)

def q {R : Type*} [CommRing R] (u : Fin 5 → R) (a : R) : R :=
  coefficient 0 u + a*coefficient 1 u + a^2*coefficient 2 u

set_option maxRecDepth 10000 in
theorem value_eq {R : Type*} [CommRing R] (u : Fin 5 → R) (a : R) :
    value (Fin.cases a u) terms = q u a := by
  have h := List.length_eq_zero_iff.mp degree_three_empty
  rw [MixedSingletonPolynomial.split_value a u terms (fun t ht => (first_degree t ht).trans (by decide)), h]
  simp only [q, coefficient, coefficientTable, value, mul_zero, add_zero]

private def encode (t : Term 5) : ℤ × (Fin 5 → ℕ) := (t.coefficient, t.powers)

set_option maxRecDepth 50000 in
private theorem constant_table_check :
    (coefficientTable 0).map encode =
      (powerTerms 0 MixedSingletonPolynomial.terms).map encode := by decide +kernel

theorem coeff_zero (u : Fin 5 → ℝ) : coefficient 0 u = P₀ u * (P₀ u - 4 * ∏ i, u i) := by
  have hi : Function.Injective encode := by
    intro t s h
    cases t
    cases s
    unfold encode at h
    simp_all
  rw [coefficient, List.map_injective_iff.mpr hi constant_table_check,
    ← MixedSingletonPolynomial.coeffAt_eq_powerTerms, MixedSingletonPolynomial.coeff_zero]

theorem value_pos (l : List (Term 5)) (hl : l.length ≠ 0) (hp : ∀ t ∈ l, 0 < t.coefficient)
    (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) : 0 < value u l := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons t l =>
    exact add_pos_of_pos_of_nonneg
      (mul_pos (by exact_mod_cast hp t List.mem_cons_self) (Finset.prod_pos fun i _ => pow_pos (hu i) _))
      (SectionPolynomial.value_nonneg u (fun i => (hu i).le) l
        (fun v hv => (hp v (List.mem_cons_of_mem t hv)).le))

set_option maxRecDepth 50000 in
private theorem linear_table_check : (coefficientTable 1).length ≠ 0 ∧
    ∀ t ∈ coefficientTable 1, 0 < t.coefficient := by decide +kernel

theorem coeff_one_pos (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) : 0 < coefficient 1 u :=
  value_pos _ linear_table_check.1 linear_table_check.2 u hu

private def atOneExpr : Expr 5 :=
  .add (.add (.table (coefficientTable 0)) (.table (coefficientTable 1))) (.table (coefficientTable 2))

set_option maxRecDepth 72000 in
set_option maxHeartbeats 72000000 in
private theorem at_one_check : SectionExpression.check 2 atOneExpr (.table MixedPrincipalPositiveData.atOne) = true := by
  decide +kernel

set_option maxRecDepth 42000 in
private theorem at_one_positive : MixedPrincipalPositiveData.atOne.length ≠ 0 ∧
    ∀ t ∈ MixedPrincipalPositiveData.atOne, 0 < t.coefficient := by decide +kernel

theorem q_at_one_pos (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) : 0 < q u 1 := by
  have he := SectionExpression.value_eq_of_check 2 _ _ at_one_check u
  change coefficient 0 u + coefficient 1 u + coefficient 2 u = value u _ at he
  simpa only [q, one_mul, one_pow, he] using value_pos _ at_one_positive.1 at_one_positive.2 u hu

def crossSum {R : Type*} [CommRing R] (u : Fin 5 → R) : R := u 2 + u 3

def k₀ {R : Type*} [CommRing R] (u : Fin 5 → R) : R :=
  (1+u 0+u 1)*(1+u 2+u 3+u 4)+(u 2+u 3)*u 4

private def crossSumTable : List (Term 5) := [⟨1, ![0,0,1,0,0]⟩, ⟨1, ![0,0,0,1,0]⟩]

private def kTable : List (Term 5) :=
  [⟨1, ![0,0,0,0,0]⟩, ⟨1, ![1,0,0,0,0]⟩, ⟨1, ![0,1,0,0,0]⟩,
   ⟨1, ![0,0,1,0,0]⟩, ⟨1, ![0,0,0,1,0]⟩, ⟨1, ![0,0,0,0,1]⟩,
   ⟨1, ![1,0,1,0,0]⟩, ⟨1, ![1,0,0,1,0]⟩, ⟨1, ![1,0,0,0,1]⟩,
   ⟨1, ![0,1,1,0,0]⟩, ⟨1, ![0,1,0,1,0]⟩, ⟨1, ![0,1,0,0,1]⟩,
   ⟨1, ![0,0,1,0,1]⟩, ⟨1, ![0,0,0,1,1]⟩]

private theorem finThree : (2 : Fin 4).succ = (3 : Fin 5) := rfl

private theorem finFour : (2 : Fin 3).succ.succ = (4 : Fin 5) := rfl

private theorem value_cross_sum (u : Fin 5 → ℝ) : value u crossSumTable = crossSum u := by
  norm_num [crossSumTable, crossSum, value, Fin.prod_univ_succ, finThree]

private theorem value_k (u : Fin 5 → ℝ) : value u kTable = k₀ u := by
  norm_num [kTable, k₀, value, Fin.prod_univ_succ, finThree, finFour]
  ring

private def cutExpr : Expr 5 :=
  let D := Expr.table crossSumTable
  let K := Expr.table kTable
  .add (.add (.mul (.mul D D) (.table (coefficientTable 0)))
    (.mul (.mul D K) (.table (coefficientTable 1))))
    (.mul (.mul K K) (.table (coefficientTable 2)))

private def positiveCut : Expr 5 :=
  .mul (.table MixedPrincipalPositiveData.cutFirst) (.table MixedPrincipalPositiveData.cutSecond)

set_option maxRecDepth 90000 in
set_option maxHeartbeats 160000000 in
private theorem cut_check : SectionExpression.check 4 cutExpr positiveCut = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem positive_tables :
    (MixedPrincipalPositiveData.cutFirst.length ≠ 0 ∧
      ∀ t ∈ MixedPrincipalPositiveData.cutFirst, 0 < t.coefficient) ∧
    (MixedPrincipalPositiveData.cutSecond.length ≠ 0 ∧
      ∀ t ∈ MixedPrincipalPositiveData.cutSecond, 0 < t.coefficient) := by decide +kernel

theorem crossSum_pos (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) : 0 < crossSum u := by
  exact add_pos (hu 2) (hu 3)

theorem crossSum_lt_k (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) : crossSum u < k₀ u := by
  have h := mul_pos (show 0 < 1+u 0+u 1 by linarith [hu 0, hu 1]) (show 0 < 1+u 4 by linarith [hu 4])
  unfold crossSum k₀
  have hD := add_nonneg (hu 2).le (hu 3).le
  nlinarith only [h, mul_nonneg (add_nonneg (hu 0).le (hu 1).le) hD, mul_nonneg hD (hu 4).le]

theorem q_at_height_cut_pos (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) :
    0 < q u (k₀ u / crossSum u) := by
  have h := SectionExpression.value_eq_of_check 4 _ _ cut_check u
  change value u crossSumTable * value u crossSumTable * coefficient 0 u +
    value u crossSumTable * value u kTable * coefficient 1 u +
    value u kTable * value u kTable * coefficient 2 u =
      value u MixedPrincipalPositiveData.cutFirst * value u MixedPrincipalPositiveData.cutSecond at h
  rw [value_cross_sum, value_k] at h
  have hc := (crossSum_pos u hu).ne'
  apply (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hc)).mp
  calc
    0 < value u MixedPrincipalPositiveData.cutFirst * value u MixedPrincipalPositiveData.cutSecond :=
      mul_pos (value_pos _ positive_tables.1.1 positive_tables.1.2 u hu)
        (value_pos _ positive_tables.2.1 positive_tables.2.2 u hu)
    _ = crossSum u * crossSum u * coefficient 0 u +
        crossSum u * k₀ u * coefficient 1 u + k₀ u * k₀ u * coefficient 2 u := h.symm
    _ = crossSum u ^ 2 * q u (k₀ u / crossSum u) := by
      unfold q
      field_simp [hc]

end OMA.MDO4.MixedPrincipalData

namespace OMA.MDO4.FiveChamberCertificate

open scoped BigOperators

open SectionExpression (Expr)

open SectionPolynomial (Term value value_nonneg)

variable {s n : ℕ}

def constant (c : ℤ) : Expr s := .table [⟨c, fun _ => 0⟩]

def coordinate (i : Fin s) : Expr s := .table [⟨1, fun j => if j = i then 1 else 0⟩]

def sub (a b : Expr s) : Expr s := .add a (.neg b)

@[simp] theorem constant_value {R : Type*} [CommRing R] (x : Fin s → R) (c : ℤ) :
    (constant c : Expr s).value x = (c : R) := by simp [constant, Expr.value, value]

@[simp] theorem coordinate_value {R : Type*} [CommRing R] (x : Fin s → R) (i : Fin s) :
    (coordinate i).value x = x i := by
  simp [coordinate, Expr.value, value]

@[simp] theorem sub_value {R : Type*} [CommRing R] (a b : Expr s) (x : Fin s → R) :
    (sub a b).value x = a.value x-b.value x := by simp [sub, Expr.value, sub_eq_add_neg]

end OMA.MDO4.FiveChamberCertificate

namespace OMA.MDO4.FiveChamberCoordinates

open scoped BigOperators

open SectionExpression (Expr)

open SectionPolynomial (Term value)

open FiveChamberCertificate (constant coordinate)

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost expectation exceptional)

variable {s n : ℕ}

def power (a : Expr s) : ℕ → Expr s
  | 0 => constant 1
  | k+1 => .mul (power a k) a

@[simp] theorem power_value {R : Type*} [CommRing R] (a : Expr s) (k : ℕ) (x : Fin s → R) :
    (power a k).value x = (a.value x)^k := by
  induction k with
  | zero => simp [power]
  | succ k ih => simp [power, Expr.value, ih, pow_succ]

end OMA.MDO4.FiveChamberCoordinates

namespace OMA.MDO4.PairedPackedValue

open SectionExpression (Expr checkNonnegativeAtWith checkNonnegativeAt)

open PackedSignCertificate (place)

variable {s : ℕ}

private def point (d : Fin s → ℕ) (w : ℕ) (i : Fin s) : ℤ :=
  Nat.shiftLeft 1 ((w+1)*place d i)

private def exponent (d : Fin s → ℕ) (t : SectionPolynomial.Term s) : ℕ :=
  ((List.finRange s).map fun i => place d i*t.powers i).sum

private def table (d : Fin s → ℕ) (w : ℕ) : List (SectionPolynomial.Term s) → ℤ
  | [] => 0
  | t :: l => t.coefficient * (Nat.shiftLeft 1 ((w+1)*exponent d t) : ℕ) + table d w l

private theorem shift_eq (n : ℕ) : ((Nat.shiftLeft 1 n : ℕ) : ℤ) = (2:ℤ)^n := by
  change ((1 <<< n : ℕ) : ℤ) = (2:ℤ)^n
  rw [Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat]

private theorem table_eq (d : Fin s → ℕ) (w : ℕ) (l : List (SectionPolynomial.Term s)) :
    table d w l = SectionPolynomial.value (point d w) l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have h : exponent d t = ∑ i, place d i*t.powers i := by
      simp only [exponent,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
    simp only [SectionPolynomial.value,table,ih,point,shift_eq,Int.cast_id,h,
      Finset.mul_sum,← Finset.prod_pow_eq_pow_sum,← pow_mul,Nat.mul_assoc]

def value (d : Fin s → ℕ) (w : ℕ) : Expr s → ℤ
  | .table l => table d w l
  | .add a b => value d w a + value d w b
  | .mul a b => value d w a * value d w b
  | .neg a => -value d w a

private theorem value_eq (d : Fin s → ℕ) (w : ℕ) (e : Expr s) : value d w e = e.value (point d w) := by
  induction e with
  | table l => exact table_eq d w l
  | add a b ha hb => simp only [value,Expr.value,ha,hb]
  | mul a b ha hb => simp only [value,Expr.value,ha,hb]
  | neg a ha => simp only [value,Expr.value,ha]

def check (d : Fin s → ℕ) (w : ℕ) (e : Expr s) : Bool :=
  checkNonnegativeAtWith d w e fun _ => value d w e

theorem check_eq (d : Fin s → ℕ) (w : ℕ) (e : Expr s) :
    check d w e = checkNonnegativeAt d w e := by
  simp only [check,checkNonnegativeAtWith,checkNonnegativeAt,PackedSignCertificate.checkBox,value_eq]
  rfl

end OMA.MDO4.PairedPackedValue

namespace OMA.MDO4.Principal87Forms

open Matrix

open SectionExpression (Expr checkNonnegativeAt)

open FiveChamberCertificate (constant coordinate sub)

open FiveChamberCoordinates (power)

open MixedPrincipalData (coefficientTable k₀ crossSum)

open MixedSingletonPolynomial (P₀)

def coord (x : Fin 5 → Expr s) : Expr s := .add (x 2) (x 3)

def height (x : Fin 5 → Expr s) : Expr s :=
  let o := constant 1
  .add (.mul (.add (.add o (x 0)) (x 1)) (.add (.add (.add o (x 2)) (x 3)) (x 4))) (.mul (coord x) (x 4))

def heightNumerator (x : Fin 5 → Expr s) : Expr s :=
  let o := constant 1
  let b := x 0
  let c := x 1
  let d := x 2
  let e := x 3
  let f := x 4
  .add (.add (.add (.add (height x)
    (.mul (.mul b c) (.add (.add (.add o d) e) f))) (.mul (.mul d e) (.add (.add (.add o b) c) f)))
    (.mul (.mul b d) f)) (.mul (.mul c e) f)

def tail : Fin 5 → Expr 5 := coordinate

def lowTail : Fin 5 → Expr 6 := coordinate ∘ Fin.succ

def qt (j : ℕ) : Expr 5 := .table (coefficientTable j)

def cutoffNum : Expr 5 := .mul (tail 0) (tail 4)

def cutoffDen : Expr 5 := .mul (.add (constant 1) (tail 0)) (.add (constant 1) (tail 4))

def qAtCutoff : Expr 5 := .add (.add (.mul (power cutoffDen 2) (qt 0))
  (.mul (.mul cutoffNum cutoffDen) (qt 1))) (.mul (power cutoffNum 2) (qt 2))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 53000000 in
theorem cutoff_checked : checkNonnegativeAt ![4,2,2,2,4] 32 (sub qAtCutoff (constant 1)) = true := by
  rw [← PairedPackedValue.check_eq]
  decide +kernel

def bLow {R : Type*} [CommRing R] (v n b e f : R) : R :=
  (b*(e+f)+e*f+e)*((b*(1+e+f)+e*f)*v-e*n)

def cLow {R : Type*} [CommRing R] (v n c d f : R) : R :=
  ((1+c)*(1+d+f)+d*f)*((c*(d+f)+d*f+f)*v-d*n)

def aLow {R : Type*} [CommRing R] (u : Fin 5 → R) (v n : R) : R :=
  let b := u 0
  let c := u 1
  let d := u 2
  let e := u 3
  (k₀ u*v-crossSum u*n)*(k₀ u-b*d-c*e+b*c+d*e) - (P₀ u*v-d*e*n)*(1+b+c+d+e)

def lowProducts {R : Type*} [CommRing R] (u : Fin 5 → R) (a : R) : Fin 3 → R :=
  ![aLow u 1 a, bLow 1 a (u 0) (u 3) (u 4), cLow 1 a (u 1) (u 2) (u 4)]

def discriminant {R : Type*} [CommRing R] (p : Fin 3 → R) : R := (p 0-p 1-p 2)^2-4*p 1*p 2

def lowMargin : Expr 6 :=
  let x := lowTail
  let t := coordinate 0
  let o := constant 1
  let b := x 0
  let c := x 1
  let d := x 2
  let e := x 3
  let f := x 4
  let k := height x
  let p := heightNumerator x
  let v := Expr.mul (.mul (.add o b) (.add o f)) (.add o t)
  let n := Expr.mul (.mul b f) t
  let A := sub (.mul (sub (.mul k v) (.mul (coord x) n))
    (.add (.add (sub (sub k (.mul b d)) (.mul c e)) (.mul b c)) (.mul d e)))
    (.mul (sub (.mul p v) (.mul (.mul d e) n)) (.add (.add (.add (.add o b) c) d) e))
  let B := Expr.mul (.add (.add (.mul b (.add e f)) (.mul e f)) e)
    (sub (.mul (.add (.mul b (.add (.add o e) f)) (.mul e f)) v) (.mul e n))
  let C := Expr.mul (.add (.mul (.add o c) (.add (.add o d) f)) (.mul d f))
    (sub (.mul (.add (.add (.mul c (.add d f)) (.mul d f)) f) v) (.mul d n))
  let H := sub (.mul (.mul (.mul (.mul (.mul (constant 4) b) c) d) e) f) p
  sub (sub (.mul (.mul (constant 4) B) C) (power (sub (sub A B) C) 2))
    (.mul (.mul (.mul (.mul (.mul (power t 2) (power b 3)) d) (power f 2)) (.add o f)) H)

def lowAnchor : Expr 6 := .mul (.mul (lowTail 0) (lowTail 3)) (lowTail 4)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 55000000 in
theorem low_checked : checkNonnegativeAt ![2,6,4,4,4,6] 34 (sub lowMargin lowAnchor) = true := by
  rw [← PairedPackedValue.check_eq]
  decide +kernel

def highProducts {R : Type*} [CommRing R] (u : Fin 5 → R) (a : R) : Fin 3 → R :=
  let b := u 0
  let c := u 1
  let d := u 2
  let e := u 3
  let f := u 4
  ![-((a*(d+e)+(1+d)*(1+e))*(k₀ u-a*crossSum u)-(d+e)*(P₀ u-a*d*e)),
    (a*d-b*d-b)*(a*d-c*d-c*f-c-d*f),
    (-a*e+c*e)*(-a*e+b*e+b*f+e*f+f)]

def highCoefficients : Fin 3 → Expr 5 :=
  let o := constant 1
  let b := tail 0
  let c := tail 1
  let d := tail 2
  let e := tail 3
  let f := tail 4
  let k := height tail
  let p := heightNumerator tail
  let de := Expr.mul d e
  let A₀ := sub (.mul (coord tail) p) (.mul (.mul (.add o d) (.add o e)) k)
  let A₁ := Expr.mul (coord tail) (sub (.add (.add o d) e) k)
  let L := Expr.mul b (.add o d)
  let M := Expr.add (.mul c (.add (.add o d) f)) (.mul d f)
  let N := Expr.mul c e
  let P := Expr.add (.add (.mul b (.add e f)) (.mul e f)) f
  let B₀ := Expr.mul L M
  let B₁ := Expr.neg (.mul d (.add L M))
  let C₀ := Expr.mul N P
  let C₁ := Expr.neg (.mul e (.add N P))
  let W := sub (sub A₀ B₀) C₀
  let Z := sub (sub A₁ B₁) C₁
  ![sub (power W 2) (.mul (.mul (constant 4) B₀) C₀),
    sub (.mul (.mul (constant 2) W) Z) (.mul (constant 4) (.add (.mul B₁ C₀) (.mul B₀ C₁))),
    sub (.add (power Z 2) (.mul (.mul (constant 4) de) W))
      (.mul (constant 4) (.add (.add (.mul (power d 2) C₀) (.mul B₁ C₁)) (.mul B₀ (power e 2))))]

def residual (j : Fin 2) : Expr 5 :=
  sub (.mul (qt 2) (highCoefficients j.castSucc)) (.mul (highCoefficients 2) (qt j.val))

def highAtCut : Expr 5 := .add (.mul (coord tail) (residual 0)) (.mul (height tail) (residual 1))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 76000000 in
theorem high_slope_checked : checkNonnegativeAt ![4,4,6,6,4] 34
    (sub (residual 1) (.mul (tail 2) (tail 3))) = true := by
  rw [← PairedPackedValue.check_eq]
  decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 96000000 in
theorem high_cut_checked : checkNonnegativeAt ![5,5,7,7,5] 36 (sub highAtCut (power (tail 3) 2)) = true := by
  rw [← PairedPackedValue.check_eq]
  decide +kernel

end OMA.MDO4.Principal87Forms

namespace OMA.MDO4.Principal87Signs

open Matrix

open Principal87Forms

open SectionExpression (Expr nonneg_of_checkNonnegativeAt)

open FiveChamberCertificate (constant coordinate sub constant_value coordinate_value sub_value)

open FiveChamberCoordinates (power power_value)

open MixedPrincipalData (coefficient q k₀ crossSum)

open MixedSingletonPolynomial (P₀)

private theorem value_height (u : Fin 5 → ℝ) : (height coordinate).value u = k₀ u := by
  simp [height,coord,Expr.value,constant_value,coordinate_value,k₀]

theorem P₀_formula (u : Fin 5 → ℝ) : P₀ u = k₀ u+u 0*u 1*(1+u 2+u 3+u 4)+
    u 2*u 3*(1+u 0+u 1+u 4)+u 0*u 2*u 4+u 1*u 3*u 4 := by
  change SectionPolynomial.value u
    [⟨1, ![0,0,0,0,0]⟩, ⟨1, ![1,0,0,0,0]⟩, ⟨1, ![0,1,0,0,0]⟩, ⟨1, ![0,0,1,0,0]⟩,
     ⟨1, ![0,0,0,1,0]⟩, ⟨1, ![0,0,0,0,1]⟩, ⟨1, ![1,1,0,0,0]⟩, ⟨1, ![1,0,1,0,0]⟩,
     ⟨1, ![1,0,0,1,0]⟩, ⟨1, ![1,0,0,0,1]⟩, ⟨1, ![0,1,1,0,0]⟩, ⟨1, ![0,1,0,1,0]⟩,
     ⟨1, ![0,1,0,0,1]⟩, ⟨1, ![0,0,1,1,0]⟩, ⟨1, ![0,0,1,0,1]⟩, ⟨1, ![0,0,0,1,1]⟩,
     ⟨1, ![1,1,1,0,0]⟩, ⟨1, ![1,1,0,1,0]⟩, ⟨1, ![1,1,0,0,1]⟩, ⟨1, ![1,0,1,1,0]⟩,
     ⟨1, ![1,0,1,0,1]⟩, ⟨1, ![0,1,1,1,0]⟩, ⟨1, ![0,1,0,1,1]⟩, ⟨1, ![0,0,1,1,1]⟩] = _
  simp [SectionPolynomial.value,Fin.prod_univ_succ,k₀]
  ring

private theorem value_heightNumerator (u : Fin 5 → ℝ) : (heightNumerator coordinate).value u = P₀ u := by
  rw [P₀_formula]
  simp [heightNumerator,value_height,Expr.value,constant_value,coordinate_value]

private noncomputable def cutoff (u : Fin 5 → ℝ) : ℝ := u 0*u 4/((1+u 0)*(1+u 4))

private theorem qt_val (j : ℕ) (u : Fin 5 → ℝ) : (qt j).value u = coefficient j u := rfl

private theorem qAtCutoff_value (u : Fin 5 → ℝ) :
    qAtCutoff.value u = ((1+u 0)*(1+u 4))^2*coefficient 0 u+
      (u 0*u 4)*((1+u 0)*(1+u 4))*coefficient 1 u+(u 0*u 4)^2*coefficient 2 u := by
  simp only [qAtCutoff,cutoffDen,cutoffNum,tail,Expr.value,constant_value,coordinate_value,
    power_value,Int.cast_one,qt_val]

private theorem q_cutoff_pos (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) : 0 < q u (cutoff u) := by
  have hn := nonneg_of_checkNonnegativeAt ![4,2,2,2,4] 32 (sub qAtCutoff (constant 1))
    cutoff_checked u (fun i => (hu i).le)
  have hv : 0 < (1+u 0)*(1+u 4) := by
    have := hu 0
    have := hu 4
    positivity
  have hmul : cutoff u*((1+u 0)*(1+u 4)) = u 0*u 4 := div_mul_cancel₀ _ hv.ne'
  have h : qAtCutoff.value u = ((1+u 0)*(1+u 4))^2 * q u (cutoff u) := by
    rw [qAtCutoff_value, q, ← hmul]
    ring
  simp only [sub_value,constant_value,Int.cast_one,h] at hn
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (sub_nonneg.mp hn)) (sq_nonneg _)

private theorem low_conditions (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) {a : ℝ}
    (ha : 0 ≤ a) (ha₁ : a < 1) (hq : q u a = 0) :
    a < cutoff u ∧ 0 ≤ 4*(u 0*u 1*u 2*u 3*u 4) - P₀ u := by
  have hb := hu 0
  have hf := hu 4
  have ht₀ : 0 ≤ cutoff u := by unfold cutoff; positivity
  have ht₁ : cutoff u < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < (1+u 0)*(1+u 4))).mpr
    nlinarith only [hb,hf]
  obtain ⟨hh,hC⟩ := Principal87Scalar.lower (coefficient 0 u) (coefficient 1 u) (coefficient 2 u) a (cutoff u)
    (MixedPrincipalData.coeff_one_pos u hu).le ha ha₁ ht₀ ht₁ (MixedPrincipalData.q_at_one_pos u hu) (q_cutoff_pos u hu) hq
  rw [MixedPrincipalData.coeff_zero] at hC
  have h := nonpos_of_mul_nonpos_right hC (MixedSingletonPolynomial.P₀_pos u (fun i => (hu i).le))
  refine ⟨hh, sub_nonneg.mpr ?_⟩
  simpa [Fin.prod_univ_succ,mul_assoc] using sub_nonpos.mp h

private theorem high_conditions (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) {a : ℝ}
    (ha : 1 < a) (hq : q u a = 0) : coefficient 2 u < 0 ∧ k₀ u < a*crossSum u := by
  have hc := MixedPrincipalData.crossSum_pos u hu
  have ht : 1 < k₀ u/crossSum u := (lt_div_iff₀ hc).mpr (by
    simpa only [one_mul] using MixedPrincipalData.crossSum_lt_k u hu)
  obtain ⟨h₁,h₂⟩ := Principal87Scalar.higher (coefficient 0 u) (coefficient 1 u) (coefficient 2 u) a _
    (MixedPrincipalData.coeff_one_pos u hu).le ha ht (MixedPrincipalData.q_at_one_pos u hu)
    (MixedPrincipalData.q_at_height_cut_pos u hu) hq
  exact ⟨h₁,(div_lt_iff₀ hc).mp h₂⟩

private def lowTriple (u : Fin 5 → ℝ) (v n : ℝ) : Fin 3 → ℝ :=
  ![aLow u v n, bLow v n (u 0) (u 3) (u 4), cLow v n (u 1) (u 2) (u 4)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 15000000 in
private theorem low_margin_value (u : Fin 5 → ℝ) (t : ℝ) :
    let v := (1+u 0)*(1+u 4)*(1+t)
    let n := u 0*u 4*t
    lowMargin.value (Fin.cases t u) = -discriminant (lowTriple u v n) -
      t^2*(u 0)^3*u 2*(u 4)^2*(1+u 4)*(4*(u 0*u 1*u 2*u 3*u 4)-P₀ u) := by
  simp only [lowMargin,lowTail,Expr.value,constant_value,coordinate_value,power_value,sub_value,
    Matrix.cons_val,Function.comp_apply,Fin.cases_zero,Fin.cases_succ,
    height,heightNumerator,coord,k₀,P₀_formula,aLow,bLow,cLow,crossSum,lowTriple,discriminant,
    Int.cast_ofNat,Int.cast_one]
  ring

private theorem low_homogeneous (u : Fin 5 → ℝ) (v a : ℝ) :
    discriminant (lowTriple u v (a*v)) = v^2*discriminant (lowProducts u a) := by
  simp only [lowTriple,lowProducts,discriminant,aLow,bLow,cLow,Matrix.cons_val]
  ring

theorem low_neg (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) {a : ℝ}
    (ha : 0 ≤ a) (ha₁ : a < 1) (hq : q u a = 0) : discriminant (lowProducts u a) < 0 := by
  obtain ⟨hc,hh⟩ := low_conditions u hu ha ha₁ hq
  let v := (1+u 0)*(1+u 4)
  let n := u 0*u 4
  have hb := hu 0
  have he := hu 3
  have hf := hu 4
  have hd := hu 2
  have hv : 0 < v := by dsimp [v]; positivity
  have hn : 0 < n-a*v := sub_pos.mpr ((lt_div_iff₀ hv).mp hc)
  let t := a*v/(n-a*v)
  have ht : 0 ≤ t := div_nonneg (mul_nonneg ha hv.le) hn.le
  have ht' : t*(n-a*v) = a*v := div_mul_cancel₀ _ hn.ne'
  have hat : a*(v*(1+t)) = n*t := by linear_combination -ht'
  have hvec (i : Fin 6) : 0 ≤ (Fin.cases t u : Fin 6 → ℝ) i := Fin.cases ht (fun j => (hu j).le) i
  have h := nonneg_of_checkNonnegativeAt ![2,6,4,4,4,6] 34 (sub lowMargin lowAnchor) low_checked _ hvec
  simp only [sub_value,lowAnchor,lowTail,Expr.value,coordinate_value,Function.comp_apply,Fin.cases_succ] at h
  have hs : 0 < lowMargin.value (Fin.cases t u) :=
    lt_of_lt_of_le (by positivity : 0 < u 0*u 3*u 4) (sub_nonneg.mp h)
  rw [low_margin_value] at hs
  change 0 < -discriminant (lowTriple u (v*(1+t)) (n*t)) -
    t^2*(u 0)^3*u 2*(u 4)^2*(1+u 4)*(4*(u 0*u 1*u 2*u 3*u 4)-P₀ u) at hs
  rw [← hat,low_homogeneous] at hs
  have hfee : 0 ≤ t^2*(u 0)^3*u 2*(u 4)^2*(1+u 4)*(4*(u 0*u 1*u 2*u 3*u 4)-P₀ u) := by
    positivity
  have hp : 0 < -((v*(1+t))^2)*discriminant (lowProducts u a) := by
    simpa only [neg_mul] using lt_of_le_of_lt hfee (sub_pos.mp hs)
  exact neg_of_mul_pos_right hp (neg_nonpos.mpr (sq_nonneg _))

set_option maxRecDepth 15000 in
set_option maxHeartbeats 18000000 in
private theorem high_value (u : Fin 5 → ℝ) (a : ℝ) :
    discriminant (highProducts u a) = Principal87Scalar.value
      ((highCoefficients 0).value u) ((highCoefficients 1).value u) ((highCoefficients 2).value u) a := by
  simp only [highCoefficients,discriminant,highProducts,Expr.value,constant_value,coordinate_value,
    power_value,sub_value,Matrix.cons_val,tail,value_height,value_heightNumerator,coord,crossSum,k₀,
    Principal87Scalar.value,Int.cast_one,Int.cast_ofNat]
  ring

private theorem residual_value (j : Fin 2) (u : Fin 5 → ℝ) : (residual j).value u =
    coefficient 2 u*(highCoefficients j.castSucc).value u-(highCoefficients 2).value u*coefficient j.val u := by
  simp only [Principal87Forms.residual,sub_value,Expr.value,qt_val]

theorem high_neg (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) {a : ℝ}
    (ha : 1 < a) (hq : q u a = 0) : discriminant (highProducts u a) < 0 := by
  obtain ⟨hq₂,hheight⟩ := high_conditions u hu ha hq
  have hs := nonneg_of_checkNonnegativeAt ![4,4,6,6,4] 34
    (sub (residual 1) (Expr.mul (tail 2) (tail 3))) high_slope_checked u (fun i => (hu i).le)
  have hb := nonneg_of_checkNonnegativeAt ![5,5,7,7,5] 36
    (sub highAtCut (power (tail 3) 2)) high_cut_checked u (fun i => (hu i).le)
  simp only [sub_value,Expr.value,tail,coordinate_value] at hs
  simp only [sub_value,Expr.value,tail,coordinate_value,power_value,highAtCut,
    value_height,coord] at hb
  have hs' : 0 < (residual 1).value u :=
    lt_of_lt_of_le (mul_pos (hu 2) (hu 3)) (sub_nonneg.mp hs)
  have ht' : 0 < crossSum u*(residual 0).value u + k₀ u*(residual 1).value u :=
    lt_of_lt_of_le (sq_pos_of_pos (hu 3)) (sub_nonneg.mp hb)
  rw [residual_value] at hs'
  rw [residual_value,residual_value] at ht'
  rw [high_value]
  exact Principal87Scalar.residual_neg _ _ _ _ _ _ a (k₀ u) (crossSum u) hq hq₂
    (MixedPrincipalData.crossSum_pos u hu) hheight hs' ht'

end OMA.MDO4.Principal87Signs

namespace OMA.MDO4.PairedMatchingReference

open Matrix PairedMatchingDiscriminant

open RelaxedOrders (permutation)

open scoped BigOperators

abbrev Points := Fin 8 → Fin 2 → ℂ

private def left (i : Fin 4) : Fin 8 := Fin.castAdd 4 i

private def right (i : Fin 4) : Fin 8 := Fin.natAdd 4 i

private def bipartite (P : Points) (p : Fin 24) : ℂ :=
  ∏ i, bracket P (left i) (right (permutation p i))

private def firstSet : Fin 6 → Four (Fin 8) :=
  ![![0,3,1,2],![0,3,4,5],![0,3,1,4],![0,3,2,5],![0,3,1,5],![0,3,2,4]]

private def secondSet : Fin 6 → Four (Fin 8) :=
  ![![6,7,4,5],![6,7,1,2],![6,7,2,5],![6,7,1,4],![6,7,2,4],![6,7,1,5]]

def expansion : Fin 6 → Fin 4 → List (Fin 24 × ℤ) :=
  ![![[⟨12,1⟩,⟨14,-1⟩,⟨18,-1⟩,⟨20,1⟩],[⟨1,1⟩,⟨4,-1⟩,⟨15,-1⟩,⟨17,1⟩],
      [⟨16,-1⟩,⟨17,1⟩,⟨22,1⟩,⟨23,-1⟩],[⟨2,-1⟩,⟨3,1⟩,⟨12,1⟩,⟨13,-1⟩]],
    ![[⟨3,1⟩,⟨5,-1⟩,⟨9,-1⟩,⟨11,1⟩],[⟨3,1⟩,⟨9,-1⟩],[⟨3,1⟩,⟨5,-1⟩],[⟨3,1⟩]],
    ![[⟨12,1⟩,⟨18,-1⟩],[⟨6,1⟩,⟨19,-1⟩],[⟨17,1⟩,⟨23,-1⟩],[⟨11,1⟩,⟨21,-1⟩]],
    ![[⟨12,1⟩,⟨18,-1⟩],[⟨2,1⟩,⟨23,-1⟩],[⟨13,1⟩,⟨19,-1⟩],[⟨3,1⟩,⟨22,-1⟩]],
    ![[⟨14,1⟩,⟨20,-1⟩],[⟨0,1⟩,⟨21,-1⟩],[⟨16,1⟩,⟨22,-1⟩],[⟨5,1⟩,⟨19,-1⟩]],
    ![[⟨14,1⟩,⟨20,-1⟩],[⟨8,1⟩,⟨22,-1⟩],[⟨15,1⟩,⟨21,-1⟩],[⟨9,1⟩,⟨23,-1⟩]]]

private def cell (P : Points) (j : Fin 6) : Fin 4 → ℂ :=
  let I := firstSet j
  let J := secondSet j
  ![firstPair P I * firstPair P J, firstPair P I * secondPair P J,
    secondPair P I * firstPair P J, secondPair P I * secondPair P J]

private def rightIndex : Fin 24 → Fin 4 → Fin 8 :=
  ![![4,5,6,7],![4,5,7,6],![4,6,5,7],![4,6,7,5],![4,7,5,6],![4,7,6,5],
    ![5,4,6,7],![5,4,7,6],![5,6,4,7],![5,6,7,4],![5,7,4,6],![5,7,6,4],
    ![6,4,5,7],![6,4,7,5],![6,5,4,7],![6,5,7,4],![6,7,4,5],![6,7,5,4],
    ![7,4,5,6],![7,4,6,5],![7,5,4,6],![7,5,6,4],![7,6,4,5],![7,6,5,4]]

private theorem right_eq : ∀ (p : Fin 24) (i : Fin 4), right (permutation p i) = rightIndex p i := by
  decide +kernel

private theorem left_eq : ∀ i : Fin 4, left i = (![0,1,2,3] : Fin 4 → Fin 8) i := by decide +kernel

private theorem reverse_bracket (P : Points) (a b : Fin 8) :
    bracket P a b = -bracket P b a := by
  unfold bracket
  ring

private theorem bracket_relation (P : Points) (a b c d : Fin 8) :
    bracket P a b * bracket P c d = bracket P a c * bracket P b d - bracket P a d * bracket P b c := by
  unfold bracket
  ring

private theorem cell_expansion (P : Points) (j : Fin 6) (k : Fin 4) :
    cell P j k = ((expansion j k).map (fun r => (r.2 : ℂ) * bipartite P r.1)).sum := by
  fin_cases j <;> fin_cases k
  all_goals
    simp only [cell,firstSet,secondSet,firstPair,secondPair,expansion,
      Matrix.cons_val_succ',Matrix.cons_val_zero',Matrix.cons_val]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bipartite,
      Fin.prod_univ_four,left_eq,right_eq,rightIndex,Matrix.cons_val]
    norm_num
  · linear_combination (bracket P 1 2 * bracket P 4 5) * bracket_relation P 0 3 6 7
      + (bracket P 0 6 * bracket P 3 7 - bracket P 0 7 * bracket P 3 6) * bracket_relation P 1 2 4 5
  · rw [reverse_bracket P 6 4,reverse_bracket P 7 5]; linear_combination (bracket P 1 2 * bracket P 5 7) * bracket_relation P 0 3 4 6
      + (bracket P 0 4 * bracket P 3 6 - bracket P 0 6 * bracket P 3 4) * bracket_relation P 1 2 5 7
  · rw [reverse_bracket P 3 2]; linear_combination -(bracket P 2 3 * bracket P 4 5) * bracket_relation P 0 1 6 7
      - (bracket P 0 6 * bracket P 1 7 - bracket P 0 7 * bracket P 1 6) * bracket_relation P 2 3 4 5
  · rw [reverse_bracket P 3 2,reverse_bracket P 6 4,reverse_bracket P 7 5]; linear_combination -(bracket P 2 3 * bracket P 5 7) * bracket_relation P 0 1 4 6
      - (bracket P 0 4 * bracket P 1 6 - bracket P 0 6 * bracket P 1 4) * bracket_relation P 2 3 5 7
  · linear_combination (bracket P 1 2 * bracket P 6 7) * bracket_relation P 0 3 4 5
      + (bracket P 0 4 * bracket P 3 5 - bracket P 0 5 * bracket P 3 4) * bracket_relation P 1 2 6 7
  · rw [reverse_bracket P 6 1,reverse_bracket P 7 2]; linear_combination (bracket P 1 6 * bracket P 2 7) * bracket_relation P 0 3 4 5
  · linear_combination (bracket P 0 4 * bracket P 3 5) * bracket_relation P 1 2 6 7
  · rw [reverse_bracket P 6 1,reverse_bracket P 7 2]; ring
  · linear_combination (bracket P 1 4 * bracket P 2 5) * bracket_relation P 0 3 6 7
  · rw [reverse_bracket P 6 2,reverse_bracket P 7 5]; linear_combination (bracket P 1 4 * bracket P 2 6) * bracket_relation P 0 3 5 7
  · linear_combination (bracket P 3 4 * bracket P 2 5) * bracket_relation P 0 1 6 7
  · rw [reverse_bracket P 6 2,reverse_bracket P 7 5]; linear_combination (bracket P 3 4 * bracket P 2 6) * bracket_relation P 0 1 5 7
  · linear_combination (bracket P 2 5 * bracket P 1 4) * bracket_relation P 0 3 6 7
  · rw [reverse_bracket P 6 1,reverse_bracket P 7 4]; linear_combination (bracket P 2 5 * bracket P 1 6) * bracket_relation P 0 3 4 7
  · linear_combination (bracket P 3 5 * bracket P 1 4) * bracket_relation P 0 2 6 7
  · rw [reverse_bracket P 6 1,reverse_bracket P 7 4]; linear_combination (bracket P 3 5 * bracket P 1 6) * bracket_relation P 0 2 4 7
  · linear_combination (bracket P 1 5 * bracket P 2 4) * bracket_relation P 0 3 6 7
  · rw [reverse_bracket P 6 2,reverse_bracket P 7 4]; linear_combination (bracket P 1 5 * bracket P 2 6) * bracket_relation P 0 3 4 7
  · linear_combination (bracket P 3 5 * bracket P 2 4) * bracket_relation P 0 1 6 7
  · rw [reverse_bracket P 6 2,reverse_bracket P 7 4]; linear_combination (bracket P 3 5 * bracket P 2 6) * bracket_relation P 0 1 4 7
  · linear_combination (bracket P 2 4 * bracket P 1 5) * bracket_relation P 0 3 6 7
  · rw [reverse_bracket P 6 1,reverse_bracket P 7 5]; linear_combination (bracket P 2 4 * bracket P 1 6) * bracket_relation P 0 3 5 7
  · linear_combination (bracket P 3 4 * bracket P 1 5) * bracket_relation P 0 2 6 7
  · rw [reverse_bracket P 6 1,reverse_bracket P 7 5]; linear_combination (bracket P 3 4 * bracket P 1 6) * bracket_relation P 0 2 5 7

private theorem sum_re (P : Points) (l : List (Fin 24 × ℤ)) :
    (((l.map fun r => (r.2 : ℂ) * bipartite P r.1)).sum).re =
      (l.map fun r => (r.2 : ℝ) * (bipartite P r.1).re).sum := by
  induction l with
  | nil => simp
  | cons r l ih => simp [Complex.add_re, Complex.mul_re, ih]

def cellValue (h : Fin 24 → ℝ) (j : Fin 6) (k : Fin 4) : ℝ :=
  ((expansion j k).map fun r => (r.2 : ℝ) * h r.1).sum

def rectangleValue (h : Fin 24 → ℝ) (j : Fin 6) : ℝ :=
  cellValue h j 1 * cellValue h j 2 - cellValue h j 0 * cellValue h j 3

def scoreDiscriminant (h : Fin 24 → ℝ) : ℝ :=
  discriminant (rectangleValue h 0 * rectangleValue h 1)
    (rectangleValue h 2 * rectangleValue h 3) (rectangleValue h 4 * rectangleValue h 5)

theorem nonneg_of_rank_two (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2) :
    0 ≤ scoreDiscriminant (fun p => (SpectralCubic.products A p).re) := by
  obtain ⟨L,R,rfl⟩ := RankTwoSupport.exists_two_factors A hA
  let P : Points := Fin.append L (fun j => ![-R 1 j,R 0 j])
  have hB (i j : Fin 4) : bracket P (left i) (right j) = (L*R) i j := by
    have hleft : P (left i) = L i := Fin.append_left (n := 4) L (fun j => ![-R 1 j,R 0 j]) i
    have hright : P (right j) = ![-R 1 j,R 0 j] := Fin.append_right (m := 4) L (fun j => ![-R 1 j,R 0 j]) j
    rw [bracket,hleft,hright]
    simp [Matrix.mul_apply,Fin.sum_univ_two]
  let h (p : Fin 24) := (SpectralCubic.products (L*R) p).re
  have he (j k) : (cell P j k).re = cellValue h j k := by
    rw [cell_expansion,sum_re]
    simp only [cellValue, h, bipartite, hB, SpectralCubic.products]
  have hr (j : Fin 6) : rectangle P (firstSet j) (secondSet j) = rectangleValue h j := by
    change (cell P j 1).re*(cell P j 2).re-(cell P j 0).re*(cell P j 3).re = _
    simp only [he,rectangleValue]
  have hp := nonneg P 0 3 6 7 1 2 4 5
  let r (j : Fin 6) := rectangle P (firstSet j) (secondSet j)
  change 0 ≤ discriminant (r 0*r 1) (r 2*r 3) (r 4*r 5) at hp
  simpa only [r,hr,scoreDiscriminant] using hp

end OMA.MDO4.PairedMatchingReference

namespace OMA.MDO4.PairedPrincipalCycle

open Matrix SpectralCubic

open Principal87Forms (lowProducts highProducts aLow bLow cLow)

open Principal87Signs (P₀_formula low_neg high_neg)

open PairedMatchingReference (rectangleValue scoreDiscriminant)

open MixedPrincipalData (axes terms k₀ crossSum q)

open MixedSingletonPolynomial (P₀)

open BlockGapCoordinates (ordinary exceptional ordinaryInt exceptionalInt)

open BlockGapRelabel (Mat rankTwoGap)

open BudgetSymmetry (BudgetOn)

open SevenContactTarget (positiveSupport)

open RelaxedOrders (permutation)

open scoped BigOperators Matrix

private def gap (x : Fin 6 → ℝ) (p : Fin 24) : ℝ := exceptional p + ∑ i, x i * ordinary (axes i) p

private def score (m : ℝ) (x : Fin 6 → ℝ) (p : Fin 24) : ℝ := m - gap x p

private def charge (u : Fin 5 → ℝ) (a : ℝ) : ℝ := k₀ u-a*crossSum u

private def mass (u : Fin 5 → ℝ) (a : ℝ) : ℝ := P₀ u-a*u 2*u 3

private theorem axes_eq : (axes : Fin 6 → Fin 13) = ![0,7,8,9,10,11] := by decide +kernel

private theorem gap_vector (a b c d e f : ℝ) :
    gap ![a,b,c,d,e,f] = ![a+2,a+d+1,b+1,b+d+f+1,0,f+1,a+e+1,a,0,f,c,c+e+f+1,
      b+e+1,b,1,0,0,e,0,0,c+d+1,c+1,d,0] := by
  funext p
  fin_cases p <;>
    simp only [gap,axes_eq,ordinary,ordinaryInt,exceptional,exceptionalInt,Fin.sum_univ_six,
      Matrix.cons_val_succ',Matrix.cons_val_zero',Matrix.cons_val] <;> norm_num <;> ring

private theorem coefficient_vector (a b c d e f : ℝ) : gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex =
    ![a+2,a+d+1,b+1,b+d+f+1,0,a+e+1,a,0,f,c,b+e+1,b,0,0] := by
  rw [gap_vector]
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 16000 in
private theorem height_polynomials (a b c d e f : ℝ) :
    quadratic (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) = 2*charge ![b,c,d,e,f] a ∧
    cubic (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) = 6*mass ![b,c,d,e,f] a := by
  rw [coefficient_vector]
  constructor <;> simp [quadratic,cubic,polar,ones,charge,mass,k₀,crossSum,P₀_formula,
    SpectralMatching.hessian,Matrix.mulVec,dotProduct,SpectralMatching.sum14,Matrix.cons_val] <;> ring

private theorem height_relation (A : Mat) (hA : A.rank ≤ 2) (m : ℝ) (x : Fin 6 → ℝ)
    (h : ∀ p, (products A p).re = score m x p) : m*charge (x ∘ Fin.succ) (x 0) = mass (x ∘ Fin.succ) (x 0) := by
  have hs : (fun i => (coordinates A i).re) = m • (ones : Fin 14 → ℝ)-gap x ∘ SpectralMatching.basisIndex := by
    funext i
    simpa only [coordinates,ones,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_one,Function.comp_apply,score]
      using h (SpectralMatching.basisIndex i)
  have hC := (real_constraints_of_rank_le_two A hA).1
  rw [hs,cubic_negShift] at hC
  have hv : (![x 0,x 1,x 2,x 3,x 4,x 5] : Fin 6 → ℝ) = x := by funext i; fin_cases i <;> rfl
  have hu : (![x 1,x 2,x 3,x 4,x 5] : Fin 5 → ℝ) = x ∘ Fin.succ := by funext i; fin_cases i <;> rfl
  obtain ⟨hK,hP⟩ := height_polynomials (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  rw [hv,hu] at hK hP
  rw [hK,hP] at hC
  linarith only [hC]

private def row (high : Bool) : Equiv.Perm (Fin 4) :=
  if high then Equiv.swap 1 2 * Equiv.swap 2 3 else Equiv.swap 0 1 * Equiv.swap 2 3

private def col (high : Bool) : Equiv.Perm (Fin 4) :=
  if high then 1 else Equiv.swap 0 2 * Equiv.swap 1 3

private def index (high : Bool) : Fin 24 → Fin 24 :=
  if high then ![4,2,5,0,3,1,10,8,11,6,9,7,16,14,17,12,15,13,22,20,23,18,21,19]
  else ![23,22,2,3,8,9,17,16,4,5,10,11,12,13,18,19,7,6,14,15,20,21,1,0]

private theorem index_correct (b : Bool) : ∀ j, permutation (index b j) =
    BlockGapRelabel.relabelPerm (row b) (col b) (permutation j) := by
  cases b <;> decide +kernel

private def rectangles (hi : Bool) (m a b c d e f : ℝ) : Fin 6 → ℝ :=
  let k := charge ![b,c,d,e,f] a
  if hi then ![-k,-m*(d+e)+a*(d+e)+(1+d)*(1+e), a*d-b*d-b,
    a*d-c*d-c*f-c-d*f, -a*e+c*e, -a*e+b*e+b*f+e*f+f]
  else ![-k,m*(1+b+c+d+e)-(k₀ ![b,c,d,e,f]-b*d-c*e+b*c+d*e),
    -(b*(e+f)+e*f+e), -(b*(1+e+f)+e*f-a*e), (1+c)*(1+d+f)+d*f, c*(d+f)+d*f+f-a*d]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16000 in
private theorem rectangles_eq (hi : Bool) (m a b c d e f : ℝ) (i : Fin 6) :
    rectangleValue (score m ![a,b,c,d,e,f] ∘ index hi) i = rectangles hi m a b c d e f i := by
  cases hi <;> fin_cases i <;>
    simp only [rectangles,PairedMatchingReference.rectangleValue,PairedMatchingReference.cellValue,
      PairedMatchingReference.expansion,gap_vector,score,Matrix.cons_val_succ',Matrix.cons_val_zero',
      Matrix.cons_val,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,index,Function.comp_apply,
      charge,k₀,crossSum,Bool.false_eq_true,↓reduceIte] <;> norm_num <;> ring

set_option maxHeartbeats 14000000 in
private theorem discriminant_eq (hi : Bool) (m a b c d e f : ℝ)
    (h : m*charge ![b,c,d,e,f] a = mass ![b,c,d,e,f] a) :
    scoreDiscriminant (score m ![a,b,c,d,e,f] ∘ index hi) =
      Principal87Forms.discriminant
        (if hi then highProducts ![b,c,d,e,f] a else lowProducts ![b,c,d,e,f] a) := by
  let v := if hi then highProducts ![b,c,d,e,f] a else lowProducts ![b,c,d,e,f] a
  let r := rectangleValue (score m ![a,b,c,d,e,f] ∘ index hi)
  have hp (j : Fin 3) : r (![0,2,4] j) * r (![1,3,5] j) = v j := by
    cases hi <;> fin_cases j <;>
      simp only [r,v,rectangles_eq,rectangles,highProducts,lowProducts,aLow,bLow,cLow,
        Matrix.cons_val_succ',Matrix.cons_val_zero',Matrix.cons_val,charge,mass,k₀,crossSum,
        Bool.false_eq_true,↓reduceIte] at h ⊢ <;> norm_num
    all_goals first
      | exact Or.inl trivial
      | exact Or.inr trivial
      | linear_combination -(1+b+c+d+e)*h
      | linear_combination (d+e)*h
      | ring_nf <;> simp
  change PairedMatchingDiscriminant.discriminant (r 0*r 1) (r 2*r 3) (r 4*r 5) = _
  rw [show r 0*r 1 = v 0 from hp 0, show r 2*r 3 = v 1 from hp 1, show r 4*r 5 = v 2 from hp 2]
  unfold PairedMatchingDiscriminant.discriminant Principal87Forms.discriminant
  ring

private theorem no_matching (A : Mat) (hA : A.rank ≤ 2) (m : ℝ) (x : Fin 6 → ℝ)
    (hx : ∀ i, 0 < x i) (hq : q (x ∘ Fin.succ) (x 0) = 0)
    (h : ∀ p, (products A p).re = score m x p) : False := by
  have hM := height_relation A hA m x h
  have hv : (![x 0,x 1,x 2,x 3,x 4,x 5] : Fin 6 → ℝ) = x := by funext i; fin_cases i <;> rfl
  have hu : (![x 1,x 2,x 3,x 4,x 5] : Fin 5 → ℝ) = x ∘ Fin.succ := by funext i; fin_cases i <;> rfl
  have hn (hi : Bool) : 0 ≤ Principal87Forms.discriminant
      (if hi then highProducts (x ∘ Fin.succ) (x 0) else lowProducts (x ∘ Fin.succ) (x 0)) := by
    let B := A.submatrix (row hi) (col hi)
    have hB : B.rank ≤ 2 := (Matrix.rank_submatrix A (row hi) (col hi)).le.trans hA
    have he (j : Fin 24) : (products B j).re = (score m x ∘ index hi) j := by
      change (∏ i, B i (permutation j i)).re = score m x (index hi j)
      rw [BlockGapRelabel.prod_submatrix, ← index_correct hi j]
      exact h (index hi j)
    have hn := PairedMatchingReference.nonneg_of_rank_two B hB
    have hD := discriminant_eq hi m (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (hu.symm ▸ hM)
    rw [hv,hu] at hD
    rwa [funext he,hD] at hn
  by_cases h₁ : x 0 = 1
  · rw [h₁] at hq
    exact (MixedPrincipalData.q_at_one_pos _ (fun i => hx i.succ)).ne' hq
  · rcases lt_or_gt_of_ne h₁ with hlt|hgt
    · exact (not_lt_of_ge (hn false)) (low_neg _ (fun i => hx i.succ) (hx 0).le hlt hq)
    · exact (not_lt_of_ge (hn true)) (high_neg _ (fun i => hx i.succ) hgt hq)

theorem no_matching_of_zero (A : Mat) (hA : A.rank ≤ 2) (m : ℝ) (x : Fin 6 → ℝ)
    (hx : ∀ i, 0 < x i)
    (hgap : ∀ p, (products A p).re = m-(exceptional p+∑ i, x i*ordinary (axes i) p))
    (hq : SectionPolynomial.value x terms = 0) : False := by
  have hu : Fin.cases (x 0) (x ∘ Fin.succ) = x := by funext i; exact Fin.cases rfl (fun _ => rfl) i
  rw [← hu,MixedPrincipalData.value_eq] at hq
  exact no_matching A hA m x hx hq hgap

end OMA.MDO4.PairedPrincipalCycle

namespace OMA.MDO4.MixedCycleThirdValues

open SpectralCubic (quadratic)

def axes : Fin 6 → Fin 13 := ![0,7,8,9,11,12]

def heightPart {R : Type*} [CommRing R] (b c e f : R) : R :=
  (1 + b) * (1 + c) * (1 + e + f) + (1 + b + c) * e * f

def cubicPart {R : Type*} [CommRing R] (b c d e f : R) : R :=
  heightPart b c e f + d * (1 + b + f) * (1 + c + e)

def signedPart {R : Type*} [CommRing R] (a b c d e f : R) : R :=
  (1 + a) * (cubicPart b c d e f - 4 * b * c * d * e * f) + a ^ 2 * d * heightPart b c e f

def factor {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  cubicPart (x 1) (x 2) (x 3) (x 4) (x 5) *
    signedPart (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

section Checks

end Checks

end OMA.MDO4.MixedCycleThirdValues

namespace OMA.MDO4.PairedPrincipalCrossCycles

open Matrix SpectralCubic

open BlockGapCoordinates (exceptional exceptionalInt ordinary ordinaryInt)

open BlockGapRelabel (Mat rankTwoGap)

open BudgetSymmetry (BudgetOn)

open MixedCycleThirdValues (axes heightPart cubicPart signedPart factor)

open PairedMatchingReference (rectangleValue scoreDiscriminant)

open RelaxedOrders (permutation)

open SevenContactTarget (positiveSupport)

open scoped BigOperators Matrix

private def gap (x : Fin 6 → ℝ) (p : Fin 24) : ℝ := exceptional p + ∑ i, x i * ordinary (axes i) p

private def score (m : ℝ) (x : Fin 6 → ℝ) (p : Fin 24) : ℝ := m - gap x p

private def K (a b c d e f : ℝ) : ℝ := (1+b+c)*(1+d+e+f)+d*(e+f-a)

private theorem gap_vector (a b c d e f : ℝ) :
    gap ![a,b,c,d,e,f] = ![a+2,a+d+1,b+1,b+d+e+1,0,e+1,a+1,a,0,e,c,c+e+1,
      b+f+1,b,f+1,0,0,0,f,0,c+d+f+1,c+1,d,0] := by
  funext p
  fin_cases p <;>
    simp only [gap,axes,ordinary,ordinaryInt,exceptional,exceptionalInt,Fin.sum_univ_six,
      Matrix.cons_val_succ',Matrix.cons_val_zero',Matrix.cons_val] <;> norm_num <;> ring

private theorem coefficient_vector (a b c d e f : ℝ) : gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex =
    ![a+2,a+d+1,b+1,b+d+e+1,0,a+1,a,0,e,c,b+f+1,b,0,f] := by
  rw [gap_vector]
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 22000000 in
private theorem height_polynomials (a b c d e f : ℝ) :
    quadratic (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) = 2*K a b c d e f ∧
    cubic (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) = 6*cubicPart b c d e f := by
  rw [coefficient_vector]
  constructor <;> simp [quadratic,cubic,polar,ones,K,cubicPart,heightPart,
    SpectralMatching.hessian,Matrix.mulVec,dotProduct,SpectralMatching.sum14] <;> ring

private theorem height (A : Mat) (hA : A.rank ≤ 2) (m a b c d e f : ℝ)
    (h : ∀ p, (products A p).re = score m ![a,b,c,d,e,f] p) : m*K a b c d e f = cubicPart b c d e f := by
  have hs : (fun i => (coordinates A i).re) = m • (ones : Fin 14 → ℝ)-
      gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex := by
    funext i
    simpa only [coordinates,ones,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_one,Function.comp_apply,score]
      using h (SpectralMatching.basisIndex i)
  have hC := (real_constraints_of_rank_le_two A hA).1
  obtain ⟨hK,hP⟩ := height_polynomials a b c d e f
  rw [hs,cubic_negShift,hK,hP] at hC
  linarith only [hC]

private def row : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3

private def col : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

private def index : Fin 24 → Fin 24 := ![15,13,14,16,12,17,21,19,20,22,18,23,0,5,1,3,4,2,6,11,7,9,10,8]

private theorem index_correct : ∀ j, permutation (index j) =
    BlockGapRelabel.relabelPerm row col (permutation j) := by decide +kernel

private def rectangles (m a b c d e f : ℝ) : Fin 6 → ℝ :=
  ![-K a b c d e f,-m*d,-b*e,-c*f,(1+c)*(1+d+e)+d*e,(1+b)*(1+d+f)+d*f]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem rectangles_eq (m a b c d e f : ℝ) (i : Fin 6) :
    rectangleValue (score m ![a,b,c,d,e,f] ∘ index) i = rectangles m a b c d e f i := by
  fin_cases i <;>
    simp only [rectangles,PairedMatchingReference.rectangleValue,PairedMatchingReference.cellValue,
      PairedMatchingReference.expansion,gap_vector,score,Matrix.cons_val_succ',Matrix.cons_val_zero',
      Matrix.cons_val,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,index,Function.comp_apply,K] <;>
    norm_num <;> ring

set_option maxHeartbeats 12000000 in
private theorem discriminant_eq (m a b c d e f : ℝ) (h : m*K a b c d e f = cubicPart b c d e f) :
    scoreDiscriminant (score m ![a,b,c,d,e,f] ∘ index) = cubicPart b c d e f *
      (cubicPart b c d e f-4*b*c*d*e*f) := by
  simp only [scoreDiscriminant,rectangles_eq,rectangles,Matrix.cons_val]
  have h' : (-K a b c d e f)*(-m*d) = d*cubicPart b c d e f := by linear_combination d*h
  rw [h']
  unfold PairedMatchingDiscriminant.discriminant cubicPart heightPart
  ring

theorem factor_pos_of_matching (A : Mat) (hA : A.rank ≤ 2) (m a b c d e f : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h : ∀ p, (products A p).re = m - gap ![a,b,c,d,e,f] p) :
    0 < factor (![a,b,c,d,e,f] : Fin 6 → ℝ) := by
  let B := A.submatrix row col
  have hB : B.rank ≤ 2 := (Matrix.rank_submatrix A row col).le.trans hA
  have he' (j : Fin 24) : (products B j).re = (score m ![a,b,c,d,e,f] ∘ index) j := by
    change (∏ i, B i (permutation j i)).re = score m ![a,b,c,d,e,f] (index j)
    rw [BlockGapRelabel.prod_submatrix, ← index_correct j]
    exact h (index j)
  have hp : 0 < cubicPart b c d e f := by unfold cubicPart heightPart; positivity
  have hN := PairedMatchingReference.nonneg_of_rank_two B hB
  rw [funext he',discriminant_eq _ _ _ _ _ _ _ (height A hA m a b c d e f h)] at hN
  have hD := nonneg_of_mul_nonneg_right hN hp
  simp only [factor,signedPart,Matrix.cons_val]
  exact mul_pos hp (add_pos_of_nonneg_of_pos (by positivity) (by unfold heightPart; positivity))

end OMA.MDO4.PairedPrincipalCrossCycles

namespace OMA.MDO4.PairedPrincipalCrossFactor

open scoped BigOperators

open BlockGapCoordinates (ordinary exceptional)

open BlockGapRelabel (Mat)

open FiveChamberCertificate (constant coordinate sub constant_value coordinate_value sub_value)

open MixedCycleThirdValues (heightPart cubicPart signedPart factor)

open SectionExpression (Expr)

open SixSectionData (axes terms)

open SpectralCubic (products)


private def factorExpr : Expr 6 :=
  let one := constant 1
  let a := coordinate 0
  let b := coordinate 1
  let c := coordinate 2
  let d := coordinate 3
  let e := coordinate 4
  let f := coordinate 5
  let height := Expr.add
    (Expr.mul (Expr.mul (Expr.add one b) (Expr.add one c)) (Expr.add (Expr.add one e) f))
    (Expr.mul (Expr.mul (Expr.add (Expr.add one b) c) e) f)
  let cubic := Expr.add height
    (Expr.mul (Expr.mul d (Expr.add (Expr.add one b) f)) (Expr.add (Expr.add one c) e))
  Expr.mul cubic (Expr.add (Expr.mul (Expr.add one a)
    (sub cubic (Expr.mul (Expr.mul (Expr.mul (Expr.mul (Expr.mul (constant 4) b) c) d) e) f)))
    (Expr.mul (Expr.mul (Expr.mul a a) d) height))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem checked : SectionExpression.check 2 (.table (terms 88)) factorExpr = true := by
  decide +kernel

theorem value_eq_factor (x : Fin 6 → ℝ) : SectionPolynomial.value x (terms 88) = factor x := by
  have he := SectionExpression.value_eq_of_check 2 _ _ checked x
  simpa only [factorExpr, Expr.value, constant_value, coordinate_value, sub_value, Int.cast_one,
    Int.cast_ofNat, factor, signedPart, cubicPart, heightPart, pow_two] using he

private theorem axes_eq : ((axes 88 : Fin 6 ↪ Fin 13) : Fin 6 → Fin 13) = MixedCycleThirdValues.axes :=
  by decide +kernel

theorem no_matching_of_zero (A : Mat) (hA : A.rank ≤ 2) (m : ℝ) (x : Fin 6 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (ha : 0 < x 0) (hd : 0 < x 3)
    (h : ∀ p, (products A p).re = m-(exceptional p+∑ i, x i*ordinary (axes 88 i) p))
    (hz : SectionPolynomial.value x (terms 88) = 0) : False := by
  have hv : (![x 0,x 1,x 2,x 3,x 4,x 5] : Fin 6 → ℝ) = x := by funext i; fin_cases i <;> rfl
  have hp := PairedPrincipalCrossCycles.factor_pos_of_matching A hA m (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    ha (hx 1) (hx 2) hd (hx 4) (hx 5) (by
      intro p
      change (products A p).re = m-(exceptional p+∑ i, (![x 0,x 1,x 2,x 3,x 4,x 5] : Fin 6 → ℝ) i*
        ordinary (MixedCycleThirdValues.axes i) p)
      rw [hv, ← axes_eq]
      exact h p)
  rw [hv] at hp
  exact hp.ne' ((value_eq_factor x).symm.trans hz)

end OMA.MDO4.PairedPrincipalCrossFactor

namespace OMA.MDO4.PrincipalDenseMatching

open BudgetSymmetry (BudgetOn)

open SixSectionData (axes terms)

open PrincipalDenseCoded (Raw code use_budget)

open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem bounds87 : boundsCheck 87 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem comparison87 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 87) (terms 87) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem identity87 : GaleNumeratorBudget.SectionIdentity (axes 87)
    (fun x => SectionPolynomial.value x (terms 87)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 87 bounds87 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison87

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem bounds88 : boundsCheck 88 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem comparison88 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 88) (terms 88) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem identity88 : GaleNumeratorBudget.SectionIdentity (axes 88)
    (fun x => SectionPolynomial.value x (terms 88)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 88 bounds88 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison88

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem budget87 : BudgetOn (Finset.univ.map (axes 87)) := by
  apply GaleNumeratorBudget.budgetOn_of_excluded (axes 87) (Finset.Subset.refl _) identity87
  intro _ A m x hA _ hx _ h hz
  exact PairedPrincipalCycle.no_matching_of_zero A hA m x
    (fun i => hx i (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)) h hz

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem budget88 : BudgetOn (Finset.univ.map (axes 88)) := by
  apply GaleNumeratorBudget.budgetOn_of_excluded (axes 88) (Finset.Subset.refl _) identity88
  intro _ A m x hA hx hp _ h hz
  exact PairedPrincipalCrossFactor.no_matching_of_zero A hA m x hx
    (hp 0 (Finset.mem_map.mpr ⟨0,Finset.mem_univ _,rfl⟩))
    (hp 3 (Finset.mem_map.mpr ⟨3,Finset.mem_univ _,rfl⟩)) h hz

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem code87 : code (Finset.univ.map (axes 87)) = 4158 := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem code88 : code (Finset.univ.map (axes 88)) = 4155 := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem certified : Raw [4158,4155] := by
  intro V A M μ x hA hμ hx hg hn hcode
  rcases List.mem_cons.mp hcode with h | h
  · exact use_budget budget87 V A M μ x hA hμ hx hg hn (h.trans code87.symm)
  · exact use_budget budget88 V A M μ x hA hμ hx hg hn ((List.mem_singleton.mp h).trans code88.symm)

end OMA.MDO4.PrincipalDenseMatching


theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := OMA.MDO4.PrincipalDenseMatching.certified
