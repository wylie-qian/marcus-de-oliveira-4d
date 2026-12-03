import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.MDO4.SpectralMatching

open scoped BigOperators Matrix

open Matrix

set_option maxRecDepth 8000 in
def basisIndex : Fin 14 → Fin 24 := ![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 16, 18]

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

namespace MDO4.Certificate

open scoped BigOperators

abbrev Perm := Equiv.Perm (Fin 4)

def code (σ : Perm) : ℕ :=
  1111 + 1000 * (σ 0).val + 100 * (σ 1).val + 10 * (σ 2).val + (σ 3).val

noncomputable section

end

end MDO4.Certificate

namespace OMA.MDO4.RelaxedOrders

abbrev Perm := Equiv.Perm (Fin 4)

def permutation : Fin 24 → Perm := ![
  ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩,
  ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩,
  ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩,
  ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩,
  ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩,
  ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩,
  ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩,
  ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩,
  ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩,
  ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩,
  ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩,
  ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩,
  ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩,
  ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩,
  ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩,
  ⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩,
  ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩,
  ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩,
  ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩,
  ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩,
  ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩,
  ⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩,
  ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩,
  ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩]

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

namespace OMA.MDO4.PolynomialBounds

open scoped BigOperators

open MvPolynomial

variable {ι : Type*}

private noncomputable abbrev liftNat := MvPolynomial.map (σ := ι) (Nat.castRingHom ℤ)

private noncomputable abbrev weightOne (p : MvPolynomial ι ℕ) := eval (fun _ => 1) p

def Majorized (p : MvPolynomial ι ℤ) (n : ℕ) : Prop :=
  ∃ a b : MvPolynomial ι ℕ, p = liftNat a - liftNat b ∧ weightOne a + weightOne b ≤ n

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

namespace OMA.MDO4.DisjointCoefficientTable

open scoped BigOperators
open SectionPolynomial (Term)

def positions (bits : ℕ) : List ℕ :=
  (List.range (bits.log2 + 1)).filter (fun i => bits.testBit i)

private def entries (width : ℕ) : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | packed, k :: ks => (k, packed % (2^width)) :: entries width (packed >>> width) ks

private def powers {s : ℕ} (bases strides : Fin s → ℕ) (k : ℕ) : Fin s → ℕ :=
  fun i => k / strides i % bases i

def signed {s : ℕ} (bases strides : Fin s → ℕ) (least : ℤ) (w : ℕ)
    (places : List ℕ) (packed : ℕ) : List (Term s) :=
  (entries w packed places).map fun pair =>
    ⟨least + (pair.2 : ℤ), powers bases strides pair.1⟩

def natCodes (bases strides : Fin 5 → ℕ) (least w : ℕ)
    (places : List ℕ) (packed : ℕ) : List ℕ :=
  (entries w packed places).map fun pair =>
    (least + pair.2) * 12^5 + ∑ i : Fin 5, powers bases strides pair.1 i * 12^i.val

def tagged {s n : ℕ} [NeZero n] (l : List (Term (s+1))) : List (Term s × Fin n) :=
  l.map fun t => (⟨t.coefficient, fun i => t.powers i.castSucc⟩, Fin.ofNat n (t.powers (Fin.last s)))

end OMA.MDO4.DisjointCoefficientTable


namespace OMA.MDO4.QuaternionCover

open scoped Quaternion Matrix BigOperators

abbrev Quat := ℍ[ℝ]

abbrev Vec := Fin 4 → ℝ

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

def coords (q : Quat) : Vec := ![q.re, q.imI, q.imJ, q.imK]

def ofCoords (x : Vec) : Quat := ⟨x 0, x 1, x 2, x 3⟩

theorem coords_ofCoords (x : Vec) : coords (ofCoords x) = x := by
  funext i
  fin_cases i <;> rfl

theorem ofCoords_coords (q : Quat) : ofCoords (coords q) = q := by
  ext <;> rfl

def twist (b : Bool) (x : Quat) : Quat := if b then star x else x

def basisVec (j : Fin 4) : Vec := Pi.single j 1

noncomputable def spin (q r : Quat) (b : Bool) : Mat :=
  fun i j => coords (q * twist b (ofCoords (basisVec j)) * star r) i

theorem spin_mulVec (q r : Quat) (b : Bool) (x : Vec) :
    spin q r b *ᵥ x = coords (q * twist b (ofCoords x) * star r) := by
  funext i
  cases b <;> fin_cases i <;>
    simp [spin, twist, Matrix.mulVec, dotProduct, Fin.sum_univ_four, coords] <;>
    simp [ofCoords, basisVec] <;> ring

theorem spin_one : spin 1 1 false = 1 := by
  ext i j
  have h := congrFun (spin_mulVec 1 1 false (basisVec j)) i
  simpa [basisVec, twist, coords_ofCoords, Matrix.mulVec_single_one, Pi.single_apply,
    Matrix.one_apply] using h

private theorem matrix_eq_of_mulVec_eq (A B : Mat) (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B := by
  ext i j
  simpa [Matrix.mulVec_single_one] using congrFun (h (Pi.single j 1)) i

theorem spin_mul (q r s t : Quat) (b c : Bool) :
    spin q r b * spin s t c =
      spin (q * (if b then t else s)) (r * (if b then s else t)) (b ^^ c) := by
  apply matrix_eq_of_mulVec_eq
  intro x
  rw [← Matrix.mulVec_mulVec, spin_mulVec, spin_mulVec, ofCoords_coords, spin_mulVec]
  cases b <;> cases c <;> simp [twist, mul_assoc, star_mul]

theorem normSq_ofCoords (x : Vec) : Quaternion.normSq (ofCoords x) = x ⬝ᵥ x := by
  rw [Quaternion.normSq_def']
  simp [ofCoords, dotProduct, Fin.sum_univ_four, sq]

theorem spin_preserves_sq (q r : Quat) (b : Bool)
    (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1) (x : Vec) :
    (spin q r b *ᵥ x) ⬝ᵥ (spin q r b *ᵥ x) = x ⬝ᵥ x := by
  rw [spin_mulVec, ← normSq_ofCoords, ofCoords_coords, ← normSq_ofCoords, map_mul, map_mul,
    Quaternion.normSq_star, hq, hr, one_mul, mul_one]
  cases b <;> simp [twist]

theorem reflection_spin (u : Quat) (hu : Quaternion.normSq u = 1) (v : Vec) :
    spin (-u) (star u) true *ᵥ v = v - (2 * (coords u ⬝ᵥ v)) • coords u := by
  rw [spin_mulVec]
  rw [Quaternion.normSq_def'] at hu
  funext i
  fin_cases i <;>
    simp [twist, coords, dotProduct, Fin.sum_univ_four, smul_eq_mul] <;> simp [ofCoords] <;>
    first | linear_combination v 0 * hu | linear_combination v 1 * hu |
      linear_combination v 2 * hu | linear_combination v 3 * hu

def PreservesDot (A : Mat) : Prop := ∀ x y : Vec, (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y

private theorem preservesDot_mul {A B : Mat} (hA : PreservesDot A) (hB : PreservesDot B) :
    PreservesDot (A * B) := by
  intro x y
  simp only [PreservesDot] at hA hB
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA, hB]

theorem spin_preserves_dot (q r : Quat) (b : Bool)
    (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1) :
    PreservesDot (spin q r b) := by
  intro x y
  have hxy := spin_preserves_sq q r b hq hr (x+y)
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    spin_preserves_sq q r b hq hr x, spin_preserves_sq q r b hq hr y,
    dotProduct_comm (spin q r b *ᵥ y) (spin q r b *ᵥ x), dotProduct_comm y x] at hxy
  linarith

private theorem dot_basis (i j : Fin 4) :
    basisVec i ⬝ᵥ basisVec j = if i = j then 1 else 0 := by
  change Pi.single i 1 ⬝ᵥ Pi.single j 1 = _
  rw [dotProduct_single_one, Pi.single_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

private theorem negative_spin_send (x e : Vec) (hx : x ⬝ᵥ x = 1) (he : e ⬝ᵥ e = 1)
    (hxe : x ≠ e) : ∃ u : Quat, Quaternion.normSq u = 1 ∧
      spin (-u) (star u) true *ᵥ x = e ∧
      ∀ z : Vec, (x - e) ⬝ᵥ z = 0 → spin (-u) (star u) true *ᵥ z = z := by
  let d := x - e
  let a := Real.sqrt (d ⬝ᵥ d)
  have ha₀ : 0 < d ⬝ᵥ d := by
    simpa only [star_trivial] using Matrix.dotProduct_self_star_pos_iff.mpr (sub_ne_zero.mpr hxe)
  have ha : 0 < a := Real.sqrt_pos.2 ha₀
  have haa : a ^ 2 = d ⬝ᵥ d := Real.sq_sqrt ha₀.le
  let u := ofCoords (a⁻¹ • d)
  have hunit : Quaternion.normSq u = 1 := by
    simp only [u, normSq_ofCoords, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← haa]
    field_simp [ha.ne']
  have hdx : 2 * (d ⬝ᵥ x) = d ⬝ᵥ d := by
    simp only [d, sub_dotProduct, dotProduct_sub, hx, he, dotProduct_comm e x]
    ring
  refine ⟨u, hunit, ?_, ?_⟩
  · have hc : (2 * (a⁻¹ * (d ⬝ᵥ x))) * a⁻¹ = 1 := by
      field_simp [ha.ne']
      linarith
    rw [reflection_spin u hunit]
    dsimp only [u]
    simp only [coords_ofCoords]
    rw [smul_dotProduct, smul_eq_mul, smul_smul, hc, one_smul]
    exact sub_sub_cancel _ _
  · intro z hz
    rw [reflection_spin u hunit]
    dsimp only [u]
    simp only [coords_ofCoords]
    rw [smul_dotProduct, hz, smul_zero, mul_zero,
      zero_smul, sub_zero]

private theorem align_columns (O : Mat) (hO : PreservesDot O) (S : Finset (Fin 4)) :
    ∃ (q r : Quat) (b : Bool), Quaternion.normSq q = 1 ∧ Quaternion.normSq r = 1 ∧
      ∀ j ∈ S, (spin q r b * O) *ᵥ basisVec j = basisVec j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, 1, false, by simp, by simp, by simp⟩
  | @insert k S hk ih =>
    obtain ⟨q, r, b, hq, hr, hcols⟩ := ih
    let B := spin q r b * O
    have hB : PreservesDot B := preservesDot_mul (spin_preserves_dot q r b hq hr) hO
    let x := B *ᵥ basisVec k
    by_cases hxe : x = basisVec k
    · refine ⟨q, r, b, hq, hr, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hxe
      · exact hcols j hj
    · have hx : x ⬝ᵥ x = 1 := (hB _ _).trans (by simp [dot_basis])
      obtain ⟨u, hu, hsend, hfix⟩ :=
        negative_spin_send x (basisVec k) hx (by simp [dot_basis]) hxe
      refine ⟨(-u) * r, star u * q, !b, ?_, ?_, fun j hj => ?_⟩
      · simp [hu, hr]
      · simp [hu, hq]
      have hcomp : spin ((-u) * r) (star u * q) (!b) * O = spin (-u) (star u) true * B := by
        dsimp only [B]
        rw [← mul_assoc, spin_mul]
        cases b <;> rfl
      rw [hcomp, ← Matrix.mulVec_mulVec]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hsend
      · have he := hcols j hj
        change B *ᵥ basisVec j = basisVec j at he
        rw [he]
        have hinner : x ⬝ᵥ basisVec j = basisVec k ⬝ᵥ basisVec j := by
          simpa only [he] using hB (basisVec k) (basisVec j)
        exact hfix _ (by rw [sub_dotProduct, hinner, sub_self])

theorem exists_spin_of_preservesDot (O : Mat) (hO : PreservesDot O) :
    ∃ (q r : Quat) (b : Bool), Quaternion.normSq q = 1 ∧ Quaternion.normSq r = 1 ∧ O = spin q r b := by
  obtain ⟨q, r, b, hq, hr, hcols⟩ := align_columns O hO Finset.univ
  have hid : spin q r b * O = 1 := by
    ext i j
    have h := congrFun (hcols j (Finset.mem_univ j)) i
    simpa [basisVec, Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  let qi := star (if b then r else q)
  let ri := star (if b then q else r)
  have hinv : spin qi ri b * spin q r b = 1 := by
    rw [spin_mul]
    cases b <;> simp [qi, ri, Quaternion.star_mul_self, hq, hr, spin_one]
  refine ⟨qi, ri, b, ?_, ?_, ?_⟩
  · cases b <;> simp [qi, hq, hr]
  · cases b <;> simp [ri, hq, hr]
  · rw [← one_mul O, ← hinv, mul_assoc, hid, mul_one]

theorem preservesDot_of_orthogonal (O : Matrix.orthogonalGroup (Fin 4) ℝ) : PreservesDot O.val := by
  intro x y
  have hO := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp O.property
  rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hO,
    Matrix.one_mulVec]

theorem exists_spin_of_orthogonal (O : Matrix.orthogonalGroup (Fin 4) ℝ) :
    ∃ (q r : Quat) (b : Bool), Quaternion.normSq q = 1 ∧ Quaternion.normSq r = 1 ∧
      O.val = spin q r b :=
  exists_spin_of_preservesDot O.val (preservesDot_of_orthogonal O)

private theorem transpose_mul_self_of_preservesDot (M : Mat) (hM : PreservesDot M) :
    M.transpose * M = 1 := by
  ext i j
  have hh := hM (basisVec i) (basisVec j)
  rw [dot_basis] at hh
  simpa only [basisVec, Matrix.mulVec_single_one, Matrix.mul_apply, Matrix.one_apply,
    Matrix.transpose_apply, Matrix.col, dotProduct] using hh

theorem spin_conjugation : spin 1 1 true = Matrix.diagonal ![1, -1, -1, -1] := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [spin_mulVec]
  funext i
  fin_cases i <;> simp [twist, coords, Matrix.mulVec_diagonal] <;> simp [ofCoords]

noncomputable def orthogonalSpin (q r : Quat) (b : Bool)
    (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1) : Matrix.orthogonalGroup (Fin 4) ℝ :=
  ⟨spin q r b, (Matrix.mem_orthogonalGroup_iff' _ _).mpr
    (transpose_mul_self_of_preservesDot _ (spin_preserves_dot q r b hq hr))⟩

theorem spin_conj_eq_mul_diagonal (q r : Quat) :
    spin q r true = spin q r false * Matrix.diagonal ![1, -1, -1, -1] := by
  rw [← spin_conjugation]
  simp [spin_mul]

end OMA.MDO4.QuaternionCover

namespace OMA.MDO4

open scoped BigOperators ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def weight (U : unitary (Matrix n n ℂ)) (σ : Equiv.Perm n) : ℝ :=
  (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ r, U.val r (σ r)) * (star U.val).det).re

noncomputable def rowMarginal (U : unitary (Matrix n n ℂ)) (i j : n) : ℝ :=
  ∑ σ : Equiv.Perm n, if σ i = j then weight U σ else 0

theorem rowMarginal_eq_normSq (U : unitary (Matrix n n ℂ)) (i j : n) :
    rowMarginal U i j = Complex.normSq (U.val i j) := by
  let v (t : n) : ℂ := if t = j then U.val i j else 0
  let A := U.val.updateRow i v
  let c (r : n) : ℂ := U.val i j * (star U.val) j r
  have hstarMul : star U.val * U.val = 1 := Unitary.coe_star_mul_self U
  have hmulStar : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
  have hv : v = ∑ r, c r • U.val r := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, mul_assoc, ← Finset.mul_sum,
      ← Matrix.mul_apply, hstarMul, Matrix.one_apply, mul_ite, mul_one, mul_zero, v]
    by_cases ht : t = j
    · simp [ht]
    · simp [ht, Ne.symm ht]
  have hdet : A.det = c i * U.val.det := by
    change (U.val.updateRow i v).det = _
    rw [hv]
    simpa only [smul_eq_mul] using Matrix.det_updateRow_sum U.val i c
  have hm : A.det * (star U.val).det = (Complex.normSq (U.val i j) : ℂ) := by
    rw [hdet, mul_assoc, ← Matrix.det_mul, hmulStar, Matrix.det_one, mul_one]
    simpa only [c, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def]
      using Complex.mul_conj (U.val i j)
  have hsum : A.det * (star U.val).det = ∑ σ : Equiv.Perm n,
      if σ i = j then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ r, U.val r (σ r)) * (star U.val).det
      else 0 := by
    rw [← Matrix.det_transpose A, Matrix.det_apply', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Matrix.transpose_apply]
    by_cases h : σ i = j
    · rw [if_pos h]
      congr 2
      apply Finset.prod_congr rfl
      intro r _
      by_cases hr : r = i
      · subst r
        simp [A, v, h]
      · simp [A, hr]
    · rw [if_neg h]
      have hzero : (∏ r, A r (σ r)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [A, v, h])
      rw [hzero, mul_zero, zero_mul]
  simpa only [rowMarginal, weight, Complex.re_sum, apply_ite Complex.re, Complex.zero_re,
    Complex.ofReal_re] using congrArg Complex.re (hsum.symm.trans hm)

end OMA.MDO4

namespace OMA.MDO4

open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem blockMarginal_eq_normSq_det {k : Type*} [Fintype k] [DecidableEq k]
    (U : unitary (Matrix n n ℂ)) (I J : Finset n) (row : k ≃ I) (col : k ≃ J) :
    (∑ σ : Equiv.Perm n, if I.image σ = J then weight U σ else 0) =
      Complex.normSq (U.val.submatrix (fun r => (row r : n)) (fun r => (col r : n))).det := by
  classical
  let W := star U.val
  let A : Matrix n n ℂ := Matrix.of fun p q =>
    if p ∈ I then (if q ∈ J then U.val p q else 0) else U.val p q
  let M : Matrix n n ℂ := Matrix.of fun p q => ∑ t ∈ J, U.val p t * W t q
  let B : Matrix k k ℂ := U.val.submatrix (fun r => (row r : n)) (fun r => (col r : n))
  have hunit : U.val * W = 1 := Unitary.coe_mul_star_self U
  have hmask : A * W = Matrix.of (I.piecewise M.row (1 : Matrix n n ℂ).row) := by
    ext p q
    by_cases hp : p ∈ I
    · simp only [Matrix.mul_apply, A, M, Matrix.of_apply, Finset.piecewise, if_pos hp, ite_mul,
        zero_mul, Matrix.row_apply]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    · rw [Matrix.of_apply, Finset.piecewise_eq_of_notMem I _ _ hp, Matrix.row_apply]
      simpa only [Matrix.mul_apply, A, Matrix.of_apply, if_neg hp] using
        congrArg (fun N : Matrix n n ℂ => N p q) hunit
  have hgram : M.submatrix (fun r => (row r : n)) (fun r => (row r : n)) =
      B * B.conjTranspose := by
    ext p q
    simp only [Matrix.submatrix_apply, M, B, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, W, Matrix.star_eq_conjTranspose]
    rw [← Finset.sum_coe_sort]
    exact (col.sum_comp fun t : J => U.val (row p) t * star (U.val (row q) t)).symm
  have hdet : A.det * W.det = (Complex.normSq B.det : ℂ) := by
    rw [← Matrix.det_mul, hmask, Matrix.det_piecewise_one_eq_submatrix_det,
      ← Matrix.det_submatrix_equiv_self row]
    change (M.submatrix (fun r => (row r : n)) (fun r => (row r : n))).det = _
    rw [hgram, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj]
  have hcard : I.card = J.card := by
    rw [← Fintype.card_coe I, ← Fintype.card_coe J]
    exact Fintype.card_congr (row.symm.trans col)
  have himage (σ : Equiv.Perm n) : (∀ p ∈ I, σ p ∈ J) ↔ I.image σ = J := by
    constructor
    · intro h
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
        exact h p hp
      · rw [Finset.card_image_of_injective I σ.injective, hcard]
    · intro h p hp
      rw [← h]
      exact Finset.mem_image_of_mem σ hp
  have hsum : A.det * W.det = ∑ σ : Equiv.Perm n,
      if I.image σ = J then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ p, U.val p (σ p)) * W.det
      else 0 := by
    rw [← Matrix.det_transpose A, Matrix.det_apply', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Matrix.transpose_apply]
    by_cases h : ∀ p ∈ I, σ p ∈ J
    · rw [if_pos ((himage σ).mp h)]
      congr 2
      apply Finset.prod_congr rfl
      intro p _
      by_cases hp : p ∈ I
      · simp [A, hp, h p hp]
      · simp [A, hp]
    · rw [if_neg (mt (himage σ).mpr h)]
      obtain ⟨p, hp⟩ := not_forall.mp h
      obtain ⟨hpI, hpJ⟩ := Classical.not_imp.mp hp
      have hf : (∏ p, A p (σ p)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ p) (by simp [A, hpI, hpJ])
      rw [hf, mul_zero, zero_mul]
  simpa only [weight, W, B, Complex.re_sum, apply_ite Complex.re, Complex.zero_re,
    Complex.ofReal_re] using congrArg Complex.re (hsum.symm.trans hdet)

private def pairEquiv (i j : n) (hij : i ≠ j) : Fin 2 ≃ ({i, j} : Finset n) where
  toFun t := if t = 0 then ⟨i, by simp⟩ else ⟨j, by simp⟩
  invFun t := if (t : n) = i then 0 else 1
  left_inv := by
    rw [Function.LeftInverse, Fin.forall_fin_two]
    constructor
    · simp
    · simp [Ne.symm hij]
  right_inv x := by
    apply Subtype.ext
    rcases Finset.mem_insert.mp x.property with h | h
    · simp [h]
    · have hx := Finset.mem_singleton.mp h
      simp [hx, Ne.symm hij]

theorem pairMarginal_eq_normSq (U : unitary (Matrix n n ℂ)) (i j a b : n)
    (hij : i ≠ j) (hab : a ≠ b) :
    (∑ σ : Equiv.Perm n, if ({σ i, σ j} : Finset n) = {a, b} then weight U σ else 0) =
      Complex.normSq (U.val i a * U.val j b - U.val i b * U.val j a) := by
  simpa [Finset.image_insert, Finset.image_singleton, Matrix.det_fin_two, Matrix.submatrix_apply,
    pairEquiv] using
    blockMarginal_eq_normSq_det U {i, j} {a, b} (pairEquiv i j hij) (pairEquiv a b hab)

end OMA.MDO4

namespace OMA.MDO4

open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem det_rankOne_affine {R : Type*} [CommRing R] (A : Matrix n n R) (u v : n → R)
    (z : R) : (A + z • Matrix.vecMulVec u v).det =
      A.det + z * ((A + Matrix.vecMulVec u v).det - A.det) := by
  classical
  let D := (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R)
  let base (s : Finset n) := s.piecewise (fun _ => v) (fun i => A i)
  let coeff (x : R) (s : Finset n) := ∏ i, if i ∈ s then x * u i else 1
  have expansion (x : R) : (A + x • Matrix.vecMulVec u v).det =
      ∑ s : Finset n, coeff x s * D (base s) := by
    have he : A + x • Matrix.vecMulVec u v =
        Matrix.of ((fun i => (x * u i) • v) + fun i => A i) := by
      ext i j
      simp [Matrix.vecMulVec, mul_assoc, add_comm]
    rw [he]
    change D ((fun i => (x * u i) • v) + fun i => A i) = _
    rw [D.map_add_univ]
    apply Finset.sum_congr rfl
    intro s _
    have hw : s.piecewise (fun i => (x * u i) • v) (fun i => A i) =
        fun i => (if i ∈ s then x * u i else 1) • base s i := by
      funext i
      by_cases hi : i ∈ s <;> simp [base, Finset.piecewise, hi]
    rw [hw, D.map_smul_univ]
    rfl
  have vanish (s : Finset n) (hs : 1 < s.card) : D (base s) = 0 := by
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hs
    apply D.map_eq_zero_of_eq (base s) _ hij
    simp [base, hi, hj]
  have eq : (A + z • Matrix.vecMulVec u v).det =
      (1 - z) * (A + (0 : R) • Matrix.vecMulVec u v).det +
        z * (A + (1 : R) • Matrix.vecMulVec u v).det := by
    simp only [expansion, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : 1 < s.card
    · simp [vanish s h]
    · have h' : s.card = 0 ∨ s.card = 1 := by omega
      rcases h' with h' | h'
      · obtain rfl := Finset.card_eq_zero.mp h'
        simp [coeff]
        ring
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h'
        simp [coeff]
        ring
  simp only [zero_smul, one_smul, add_zero] at eq
  rw [eq]
  ring

theorem normSq_real_phase (a b : ℝ) (z : ℂ) (hz : Complex.normSq z = 1) :
    Complex.normSq ((a : ℂ) + z * (b : ℂ)) =
      (1 + z.re) / 2 * (a + b)^2 + (1 - z.re) / 2 * (a - b)^2 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at *
  linear_combination (b ^ 2) * hz

theorem normSq_det_rankOne_phase (A : Matrix n n ℝ) (u v : n → ℝ)
    (z : ℂ) (hz : Complex.normSq z = 1) :
    Complex.normSq (A.map Complex.ofReal +
      z • Matrix.vecMulVec (fun i => (u i : ℂ)) (fun j => (v j : ℂ))).det =
      (1 + z.re) / 2 * (A + Matrix.vecMulVec u v).det ^ 2 +
      (1 - z.re) / 2 * (A - Matrix.vecMulVec u v).det ^ 2 := by
  let m := Matrix.vecMulVec u v
  have hdet (X : Matrix n n ℝ) : (X.map Complex.ofReal).det = (X.det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom X).symm
  have hm : A.map Complex.ofReal + Matrix.vecMulVec (fun i => (u i : ℂ)) (fun j => (v j : ℂ)) =
      (A + m).map Complex.ofReal := by
    ext i j
    simp [m, Matrix.vecMulVec]
  have hn := det_rankOne_affine A u v (-1)
  change (A + (-1 : ℝ) • m).det = A.det + -1 * ((A + m).det - A.det) at hn
  simp only [neg_one_smul, ← sub_eq_add_neg, neg_one_mul] at hn
  rw [det_rankOne_affine, hm, hdet, hdet, ← Complex.ofReal_sub, normSq_real_phase _ _ z hz]
  change _ = (1 + z.re) / 2 * (A + m).det ^ 2 + (1 - z.re) / 2 * (A - m).det ^ 2
  rw [hn]
  ring

end OMA.MDO4

namespace OMA.MDO4

open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def blockMass (w : Equiv.Perm n → ℝ) (I J : Finset n) : ℝ :=
  ∑ σ : Equiv.Perm n, if I.image σ = J then w σ else 0

theorem weight_eq_of_phase_gauge (U V : unitary (Matrix n n ℂ)) (p q : n → ℂ)
    (hp : ∀ i, Complex.normSq (p i) = 1) (hq : ∀ j, Complex.normSq (q j) = 1)
    (hV : ∀ i j, V.val i j = p i * U.val i j * q j) (σ : Equiv.Perm n) :
    weight V σ = weight U σ := by
  classical
  let d := (∏ i, p i) * ∏ j, q j
  have hd : d * star d = 1 := by
    rw [Complex.star_def, Complex.mul_conj]
    simp [d, Complex.normSq_mul, map_prod, hp, hq]
  have hmatrix : V.val = Matrix.diagonal p * U.val * Matrix.diagonal q := by
    ext i j
    simpa using hV i j
  have hdet : V.val.det = d * U.val.det := by
    rw [hmatrix, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    dsimp [d]
    ring
  have hprod : (∏ i, V.val i (σ i)) = d * ∏ i, U.val i (σ i) := by
    have hqperm : (∏ i, q (σ i)) = ∏ i, q i := Equiv.prod_comp σ q
    simp only [hV, Finset.prod_mul_distrib, hqperm]
    dsimp [d]
    ring
  simp only [weight, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hdet, hprod, star_mul]
  congr 1
  linear_combination (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * star U.val.det) * hd

theorem blockMass_zero_of_card_ne (w : Equiv.Perm n → ℝ) (I J : Finset n)
    (h : I.card ≠ J.card) : blockMass w I J = 0 := by
  apply Finset.sum_eq_zero
  intro σ _
  have he : I.image σ ≠ J := by
    intro h'
    exact h ((Finset.card_image_of_injective I σ.injective).symm.trans (congrArg Finset.card h'))
  simp [he]

theorem blockMass_of_phase_pencil (U posU negU : unitary (Matrix n n ℂ))
    (A : Matrix n n ℝ) (u v : n → ℝ) (z : ℂ) (hz : Complex.normSq z = 1)
    (hU : ∀ i j, U.val i j = (A i j : ℂ) + z * ((u i : ℂ) * (v j : ℂ)))
    (hp : ∀ i j, posU.val i j = ((A i j + u i * v j : ℝ) : ℂ))
    (hm : ∀ i j, negU.val i j = ((A i j - u i * v j : ℝ) : ℂ))
    (I J : Finset n) :
    blockMass (weight U) I J = (1 + z.re) / 2 * blockMass (weight posU) I J +
      (1 - z.re) / 2 * blockMass (weight negU) I J := by
  classical
  by_cases he : I.card = J.card
  · let e : I ≃ J := Fintype.equivOfCardEq (by simpa using he)
    let r (k : I) : n := k
    let c (k : I) : n := e k
    let N := A.submatrix r c
    let p := u ∘ r
    let q := v ∘ c
    have h1 : U.val.submatrix r c = N.map Complex.ofReal +
        z • Matrix.vecMulVec (fun i => (p i : ℂ)) (fun j => (q j : ℂ)) := by
      ext i j
      exact hU _ _
    have h2 : posU.val.submatrix r c = (N + Matrix.vecMulVec p q).map Complex.ofReal := by
      ext i j
      exact hp _ _
    have h3 : negU.val.submatrix r c = (N - Matrix.vecMulVec p q).map Complex.ofReal := by
      ext i j
      exact hm _ _
    have hdet (B : Matrix I I ℝ) : Complex.normSq (B.map Complex.ofReal).det = B.det ^ 2 := by
      rw [show (B.map Complex.ofReal).det = (B.det : ℂ) from (RingHom.map_det Complex.ofRealHom B).symm]
      simp [sq]
    have hx (V : unitary (Matrix n n ℂ)) :
        blockMass (weight V) I J = Complex.normSq (V.val.submatrix r c).det :=
      blockMarginal_eq_normSq_det V I J (Equiv.refl I) e
    rw [hx, hx, hx, h1, h2, h3, hdet, hdet]
    exact normSq_det_rankOne_phase N p q z hz
  · simp [blockMass_zero_of_card_ne _ I J he]

end OMA.MDO4

namespace OMA.MDO4.RealReduction

open scoped BigOperators Matrix

theorem exists_common_normal_of_sum_zero (n : Fin 3 → Fin 3 → ℝ)
    (h : ∑ i, n i = 0) : ∃ t : Fin 3 → ℝ, t ≠ 0 ∧ ∀ i, t ⬝ᵥ n i = 0 := by
  let F : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun t => (t ⬝ᵥ n 0, t ⬝ᵥ n 1)
      map_add' := fun x y => Prod.ext (add_dotProduct x y _) (add_dotProduct x y _)
      map_smul' := fun c x => Prod.ext (smul_dotProduct c x _) (smul_dotProduct c x _) }
  have hn : ¬ Function.Injective F := by
    intro hi
    have hd := LinearMap.finrank_le_finrank_of_injective hi
    norm_num [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at hd
  have hker : F.ker ≠ ⊥ := fun he => hn (LinearMap.ker_eq_bot.mp he)
  obtain ⟨t, ht, htne⟩ := (Submodule.ne_bot_iff F.ker).mp hker
  change (t ⬝ᵥ n 0, t ⬝ᵥ n 1) = (0, 0) at ht
  have ht0 : t ⬝ᵥ n 0 = 0 := congrArg Prod.fst ht
  have ht1 : t ⬝ᵥ n 1 = 0 := congrArg Prod.snd ht
  have ht2 : t ⬝ᵥ n 2 = 0 := by
    have hs : t ⬝ᵥ (n 0 + n 1 + n 2) = 0 := by rw [← Fin.sum_univ_three, h, dotProduct_zero]
    simpa only [dotProduct_add, ht0, ht1, zero_add] using hs
  refine ⟨t, htne, fun i => ?_⟩
  fin_cases i <;> first | exact ht0 | exact ht1 | exact ht2

theorem sum_unitary_row_normals (V : unitary (Matrix (Fin 3) (Fin 3) ℂ)) :
    ∑ i, (fun j => (V.val i j).re) ⨯₃ (fun j => (V.val i j).im) = 0 := by
  have h (j k : Fin 3) :
      ∑ i, ((V.val i j).re * (V.val i k).im - (V.val i j).im * (V.val i k).re) = 0 := by
    have hu := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M j k).im)
      (Unitary.coe_star_mul_self V)
    change (∑ i, star (V.val i j) * V.val i k).im = ((1 : Matrix _ _ ℂ) j k).im at hu
    simpa [Complex.im_sum, Complex.mul_im, Complex.star_def, Matrix.one_apply, apply_ite Complex.im,
      neg_mul, add_comm, sub_eq_add_neg] using hu
  funext k
  fin_cases k
  · simpa [cross_apply, Pi.zero_apply, Pi.add_apply, Finset.sum_apply, mul_comm] using h 1 2
  · simpa [cross_apply, Pi.zero_apply, Pi.add_apply, Finset.sum_apply, mul_comm] using h 2 0
  · simpa [cross_apply, Pi.zero_apply, Pi.add_apply, Finset.sum_apply, mul_comm] using h 0 1

end OMA.MDO4.RealReduction

namespace OMA.MDO4.ThreePhase

open scoped BigOperators Matrix ComplexConjugate

open Matrix

private def realRow (A : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) (j : Fin 3) : ℝ := (A i j).re

private def imagRow (A : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) (j : Fin 3) : ℝ := (A i j).im

private def rowNormal (A : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) : Fin 3 → ℝ :=
  realRow A i ⨯₃ imagRow A i

private theorem exists_unit_perpendicular (v : Fin 3 → Fin 3 → ℝ) (hv : (∑ i, v i) = 0) :
    ∃ t : Fin 3 → ℝ, t ⬝ᵥ t = 1 ∧ ∀ i, t ⬝ᵥ v i = 0 := by
  obtain ⟨x, hx0, hx⟩ := RealReduction.exists_common_normal_of_sum_zero v hv
  have hpos : 0 < x ⬝ᵥ x := by
    have hn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
    exact lt_of_le_of_ne hn (Ne.symm (mt dotProduct_self_eq_zero.mp hx0))
  let r := Real.sqrt (x ⬝ᵥ x)
  have hr : r ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : r ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hpos.le
  refine ⟨r⁻¹ • x, ?_, ?_⟩
  · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, ← hsq]
    field_simp [hr]
  · intro i
    rw [smul_dotProduct, hx i, smul_zero]

private theorem exists_row_phase {a b t : Fin 3 → ℝ}
    (ht : t ≠ 0) (h : t ⬝ᵥ (a ⨯₃ b) = 0) :
    ∃ p : ℂ, Complex.normSq p = 1 ∧
      ∃ s : ℝ, ∀ j, (p * (⟨a j, b j⟩ : ℂ)).im = s * t j := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![t, a, b]
  have hd : M.det = 0 := (triple_product_eq_det t a b).symm.trans h
  have hnot : ¬ Function.Injective M.vecMul := by
    rw [Matrix.vecMul_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det M, hd]
    exact not_isUnit_zero
  obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp hnot
  let w := u - v
  have hw0 : w ≠ 0 := sub_ne_zero.mpr hne
  have hwM : w ᵥ* M = 0 := by
    change (u - v) ᵥ* M = 0
    rw [Matrix.sub_vecMul, huv, sub_self]
  have hw (j : Fin 3) : w 0 * t j + w 1 * a j + w 2 * b j = 0 := by
    have he := congrFun hwM j
    change (∑ i, w i * M i j) = 0 at he
    rw [Fin.sum_univ_three] at he
    exact he
  let z : ℂ := ⟨w 2, w 1⟩
  have hz : z ≠ 0 := by
    intro he
    have h2 : w 2 = 0 := congrArg Complex.re he
    have h1 : w 1 = 0 := congrArg Complex.im he
    have h0 : w 0 = 0 := by
      by_contra h0
      apply ht
      funext j
      have hj : w 0 * t j = 0 := by simpa only [h1, h2, zero_mul, add_zero] using hw j
      exact (mul_eq_zero.mp hj).resolve_left h0
    apply hw0
    funext j
    fin_cases j <;> assumption
  let r := Real.sqrt (Complex.normSq z)
  have hpos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hr : r ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : r ^ 2 = Complex.normSq z := Real.sq_sqrt hpos.le
  refine ⟨((r⁻¹ : ℝ) : ℂ) * z, ?_, -(r⁻¹) * w 0, ?_⟩
  · rw [Complex.normSq_mul, Complex.normSq_ofReal, ← hsq]
    field_simp [hr]
  · intro j
    rw [mul_assoc]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    change r⁻¹ * (w 2 * b j + w 1 * a j) = -(r⁻¹) * w 0 * t j
    linear_combination r⁻¹ * hw j

theorem exists_row_phases_rank_one_im (U : unitary (Matrix (Fin 3) (Fin 3) ℂ)) :
    ∃ (t : Fin 3 → ℝ) (p : Fin 3 → ℂ) (s : Fin 3 → ℝ),
      t ⬝ᵥ t = 1 ∧ (∀ i, Complex.normSq (p i) = 1) ∧
        ∀ i j, (p i * U.val i j).im = s i * t j := by
  classical
  have hsum : ∑ i, rowNormal U.val i = 0 := RealReduction.sum_unitary_row_normals U
  obtain ⟨t, ht, hperp⟩ := exists_unit_perpendicular (rowNormal U.val) hsum
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have hu (i : Fin 3) : ∃ p : ℂ, Complex.normSq p = 1 ∧
      ∃ s : ℝ, ∀ j, (p * U.val i j).im = s * t j := by
    have h : t ⬝ᵥ (realRow U.val i ⨯₃ imagRow U.val i) = 0 := hperp i
    obtain ⟨p, hp, s, hs⟩ := exists_row_phase ht0 h
    refine ⟨p, hp, s, fun j => ?_⟩
    have he : (⟨realRow U.val i j, imagRow U.val i j⟩ : ℂ) = U.val i j := by
      apply Complex.ext <;> rfl
    simpa only [he] using hs j
  choose p hp s hs using hu
  exact ⟨t, p, s, ht, hp, hs⟩

end OMA.MDO4.ThreePhase

namespace OMA.MDO4.RealEndpoints

open scoped BigOperators Matrix ComplexConjugate

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem orthogonal_of_complex_gram (A : Matrix n n ℝ) (V : Matrix n n ℂ)
    (hA : ∀ i j, (A i j : ℂ) = V i j) (hV : V * star V = 1) :
    A ∈ Matrix.orthogonalGroup n ℝ := by
  apply (Matrix.mem_orthogonalGroup_iff (A := A)).mpr
  let F : Matrix n n ℝ →+* Matrix n n ℂ := Complex.ofRealHom.mapMatrix
  have h : F A = V := Matrix.ext hA
  have ht : F A.transpose = star V := by
    ext i j
    change (A j i : ℂ) = star V i j
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, ← hA j i]
    simp
  apply Matrix.map_injective Complex.ofReal_injective
  change F (A * A.transpose) = F 1
  rw [map_mul, h, ht, hV, map_one]

theorem real_endpoints_of_rank_one_im (U : unitary (Matrix n n ℂ)) (s t : n → ℝ)
    (ht : t ⬝ᵥ t = 1) (hi : ∀ i j, (U.val i j).im = s i * t j) :
    ∃ (A : Matrix n n ℝ) (u : n → ℝ) (z : ℂ), Complex.normSq z = 1 ∧
      U.val = A.map Complex.ofReal + z • Matrix.vecMulVec (fun i => (u i : ℂ)) (fun j => (t j : ℂ)) ∧
      A + Matrix.vecMulVec u t ∈ Matrix.orthogonalGroup n ℝ ∧
      A - Matrix.vecMulVec u t ∈ Matrix.orthogonalGroup n ℝ := by
  classical
  let tc (j : n) := (t j : ℂ)
  have htc : tc ⬝ᵥ tc = 1 := by
    simpa only [tc, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_one] using
      congrArg Complex.ofReal ht
  have htc_star : star tc = tc := by funext j; simp [tc]
  let w := U.val *ᵥ tc
  let V := U.val - Matrix.vecMulVec w tc
  have hVadd : V + Matrix.vecMulVec w tc = U.val := sub_add_cancel _ _
  have hVt : V *ᵥ tc = 0 := by
    change (U.val - Matrix.vecMulVec w tc) *ᵥ tc = 0
    rw [Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, htc]
    simp [w]
  have hwim (i : n) : (w i).im = s i := by
    change (∑ j, U.val i j * tc j).im = s i
    simp only [Complex.im_sum, Complex.mul_im, tc, Complex.ofReal_im, Complex.ofReal_re,
      mul_zero, zero_add, hi, mul_assoc, ← Finset.mul_sum]
    change s i * (t ⬝ᵥ t) = s i
    rw [ht, mul_one]
  have hVim (i j : n) : (V i j).im = 0 := by
    change (U.val i j - w i * tc j).im = 0
    simp [Complex.mul_im, tc, hwim, hi]
  have expand (x : n → ℂ) :
      (V + Matrix.vecMulVec x tc) * star (V + Matrix.vecMulVec x tc) =
        V * star V + Matrix.vecMulVec x (star x) := by
    let B := Matrix.vecMulVec x tc
    have hs : star B = Matrix.vecMulVec tc (star x) := by
      rw [Matrix.star_eq_conjTranspose, show B = Matrix.vecMulVec x tc from rfl,
        Matrix.conjTranspose_vecMulVec, htc_star]
    have hVB : V * star B = 0 := by rw [hs, Matrix.mul_vecMulVec, hVt, Matrix.zero_vecMulVec]
    have hBV : B * star V = 0 := by
      simpa only [star_mul, star_star, star_zero] using congrArg star hVB
    have hBB : B * star B = Matrix.vecMulVec x (star x) := by
      rw [hs, show B = Matrix.vecMulVec x tc from rfl, Matrix.vecMulVec_mul_vecMulVec,
        htc, one_smul]
    change (V + B) * star (V + B) = _
    simp only [star_add, add_mul, mul_add, hVB, hBV, hBB, add_zero, zero_add]
  have hGram : V * star V + Matrix.vecMulVec w (star w) = 1 := by
    rw [← expand, hVadd]
    exact Unitary.coe_mul_star_self U
  have hww (i j : n) : (w i * star (w j)).im = 0 := by
    have hVGram : ((V * star V) i j).im = 0 := by
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Complex.star_def, Complex.im_sum, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        hVim, neg_zero, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
    have he := congrArg (fun M : Matrix n n ℂ => (M i j).im) hGram
    simpa only [Matrix.add_apply, Complex.add_im, hVGram, zero_add, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.one_apply, apply_ite Complex.im, Complex.one_im, Complex.zero_im,
      ite_self] using he
  have hw0 : w ≠ 0 := by
    have hU : IsUnit U.val := (Unitary.toUnits U).isUnit
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hU
    intro h
    have hzero : U.val *ᵥ tc = U.val *ᵥ (0 : n → ℂ) := by simpa [w] using h
    have htzero := hinj hzero
    simp [htzero] at htc
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra! h
    exact hw0 (funext h)
  let r := Real.sqrt (Complex.normSq (w k))
  have hpos : 0 < Complex.normSq (w k) := Complex.normSq_pos.mpr hk
  have hr : r ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : r ^ 2 = Complex.normSq (w k) := Real.sq_sqrt hpos.le
  let z := ((r⁻¹ : ℝ) : ℂ) * w k
  have hzn : Complex.normSq z = 1 := by
    rw [show z = ((r⁻¹ : ℝ) : ℂ) * w k from rfl, Complex.normSq_mul, Complex.normSq_ofReal, ← hsq]
    field_simp [hr]
  have hz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hzn, Complex.ofReal_one]
  let uc := star z • w
  have hw : w = z • uc := by change _ = z • (star z • w); rw [smul_smul, hz, one_smul]
  have huim (i : n) : (uc i).im = 0 := by
    have h : star z * w i = ((r⁻¹ : ℝ) : ℂ) * (w i * star (w k)) := by
      simp only [z, star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    change (star z * w i).im = 0
    rw [h, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, hww, mul_zero, zero_mul, add_zero]
  have hucGram : Matrix.vecMulVec uc (star uc) = Matrix.vecMulVec w (star w) := by
    simp only [uc, star_smul, star_star, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
      smul_smul, hz, one_smul]
  let A : Matrix n n ℝ := Matrix.of fun i j => (V i j).re
  let u (i : n) := (uc i).re
  have hA (i j : n) : (A i j : ℂ) = V i j := by apply Complex.ext <;> simp [A, hVim]
  have hu (i : n) : (u i : ℂ) = uc i := by apply Complex.ext <;> simp [u, huim]
  have hdecomp : U.val = A.map Complex.ofReal + z • Matrix.vecMulVec (fun i => (u i : ℂ)) tc := by
    have hAmap : A.map Complex.ofReal = V := Matrix.ext hA
    have hu' : (fun i => (u i : ℂ)) = uc := funext hu
    rw [hAmap, hu', ← Matrix.smul_vecMulVec, ← hw, hVadd]
  refine ⟨A, u, z, hzn, hdecomp, ?_, ?_⟩
  · apply orthogonal_of_complex_gram _ (V + Matrix.vecMulVec uc tc)
    · intro i j
      simp [Complex.ofReal_add, Matrix.vecMulVec_apply, hA, hu, tc]
    · rw [expand, hucGram, hGram]
  · apply orthogonal_of_complex_gram _ (V - Matrix.vecMulVec uc tc)
    · intro i j
      simp [Complex.ofReal_sub, Matrix.vecMulVec_apply, hA, hu, tc]
    · have h : Matrix.vecMulVec (-uc) (star (-uc)) = Matrix.vecMulVec w (star w) := by
        simpa only [star_neg, Matrix.neg_vecMulVec, Matrix.vecMulVec_neg, neg_neg] using hucGram
      rw [sub_eq_add_neg, ← Matrix.neg_vecMulVec, expand, h, hGram]

end OMA.MDO4.RealEndpoints

namespace OMA.MDO4.FourPhase

open scoped BigOperators ComplexConjugate Matrix

private noncomputable def colPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else conj z / (Real.sqrt (Complex.normSq z) : ℂ)

private theorem colPhase_normSq (z : ℂ) : Complex.normSq (colPhase z) = 1 := by
  by_cases hz : z = 0
  · simp [colPhase, hz]
  · have hpos := Complex.normSq_pos.mpr hz
    have hsq := Real.mul_self_sqrt hpos.le
    simp [colPhase, hz, Complex.normSq_conj, Complex.normSq_ofReal,
      hsq, hpos.ne']

private theorem mul_colPhase (z : ℂ) :
    z * colPhase z = (Real.sqrt (Complex.normSq z) : ℂ) := by
  by_cases hz : z = 0
  · simp [colPhase, hz]
  · have hpos := Complex.normSq_pos.mpr hz
    have hden : (Real.sqrt (Complex.normSq z) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hpos).ne'
    rw [colPhase, if_neg hz, ← mul_div_assoc, Complex.mul_conj]
    apply (div_eq_iff hden).2
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]

noncomputable def phaseDiagonal {n : Type*} [Fintype n] [DecidableEq n]
    (p : n → ℂ) (hp : ∀ i, Complex.normSq (p i) = 1) : unitary (Matrix n n ℂ) := by
  refine ⟨Matrix.diagonal p, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [mul_comm (conj (p i)), Complex.mul_conj, hp]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private theorem star_eq_of_im_zero {z : ℂ} (h : z.im = 0) : star z = z := by
  apply Complex.ext <;> simp [h]

private theorem im_zero_of_star_eq {z : ℂ} (h : star z = z) : z.im = 0 := by
  have he := congrArg Complex.im h
  simp at he
  linarith

private theorem row_dot_self (W : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (k : Fin 4)
    (hre : ∀ j, (W.val k j).im = 0) : W.val k ⬝ᵥ W.val k = 1 := by
  have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A k k) (Unitary.coe_mul_star_self W)
  simpa only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, dotProduct,
    fun j => star_eq_of_im_zero (hre j)] using h

private theorem real_reflection (x : Fin 4 → ℂ) (k : Fin 4)
    (hx : x ⬝ᵥ x = 1) (hre : ∀ j, (x j).im = 0) (hk : 0 ≤ (x k).re) :
    ∃ H : unitary (Matrix (Fin 4) (Fin 4) ℂ),
      H.val * H.val = 1 ∧ (∀ i j, (H.val i j).im = 0) ∧ x ᵥ* H.val = Pi.single k 1 := by
  let e : Fin 4 → ℂ := Pi.single k 1
  let v := x + e
  let c := (1 + x k)⁻¹
  let F := c • Matrix.vecMulVec v v
  let H := F - 1
  have hd : 1 + x k ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp at he
    linarith
  have hxe : x ⬝ᵥ e = x k := dotProduct_single_one x k
  have hee : e ⬝ᵥ e = 1 := by simp [e]
  have hex : e ⬝ᵥ x = x k := (dotProduct_comm _ _).trans hxe
  have hxv : x ⬝ᵥ v = 1 + x k := by simp only [v, dotProduct_add, hx, hxe]
  have hvv : v ⬝ᵥ v = 2 * (1 + x k) := by
    simp only [v, dotProduct_add, add_dotProduct, hx, hxe, hex, hee]
    ring
  have hcoef : c * c * 2 * (1 + x k) = 2 * c := by
    dsimp [c]
    field_simp [hd]
  have hF2 : F * F = (2 : ℂ) • F := by
    simp only [F, smul_mul_assoc, mul_smul_comm, Matrix.vecMulVec_mul_vecMulVec,
      Matrix.vecMulVec_smul, hvv, smul_smul, ← mul_assoc, hcoef]
  have hH2 : H * H = 1 := by
    change (F - 1) * (F - 1) = 1
    rw [sub_mul, mul_sub, one_mul, mul_one, hF2, two_smul]
    abel
  have hstarx (i : Fin 4) : star (x i) = x i := star_eq_of_im_zero (hre i)
  have hstarv (i : Fin 4) : star (v i) = v i := by
    by_cases hi : i = k <;> simp [v, e, hi, hstarx]
  have hstarc : star c = c := by simp [c, hstarx]
  have hHreal (i j : Fin 4) : star (H i j) = H i j := by
    have hone : star ((1 : Matrix (Fin 4) (Fin 4) ℂ) i j) = (1 : Matrix (Fin 4) (Fin 4) ℂ) i j := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    simp only [H, F, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      star_sub, star_mul, hstarc, hstarv, hone]
    ring
  have hHstar : star H = H := by
    ext i j
    rw [Matrix.star_apply, hHreal]
    simp only [H, F, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    rw [mul_comm (v j) (v i)]
    simp [Matrix.one_apply, eq_comm]
  have hxeH : x ᵥ* H = e := by
    simp only [H, F, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one,
      Matrix.vecMul_vecMulVec, hxv, smul_smul, c, inv_mul_cancel₀ hd, one_smul, v, add_sub_cancel_left]
  refine ⟨⟨H, Matrix.mem_unitaryGroup_iff'.mpr (by rw [hHstar, hH2])⟩,
    hH2, fun i j => im_zero_of_star_eq (hHreal i j), hxeH⟩

private theorem orthogonal_re (H : unitary (Matrix (Fin 4) (Fin 4) ℂ))
    (him : ∀ i j, (H.val i j).im = 0) :
    let J := H.val.map Complex.re
    J * J.transpose = 1 := by
  dsimp only
  ext i j
  have he := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => (A i j).re)
    (Unitary.coe_mul_star_self H)
  simpa [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, Matrix.transpose_apply,
    Complex.re_sum, Complex.mul_re, him, Matrix.one_apply, apply_ite Complex.re] using he

theorem exists_phases_rank_one_im_of_three
    (hthree : ∀ V : unitary (Matrix (Fin 3) (Fin 3) ℂ),
      ∃ (t : Fin 3 → ℝ) (p : Fin 3 → ℂ) (s : Fin 3 → ℝ),
        t ⬝ᵥ t = 1 ∧ (∀ i, Complex.normSq (p i) = 1) ∧
          ∀ i j, (p i * V.val i j).im = s i * t j)
    (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) :
    ∃ (p q : Fin 4 → ℂ) (s t : Fin 4 → ℝ),
      (∀ i, Complex.normSq (p i) = 1) ∧ (∀ j, Complex.normSq (q j) = 1) ∧
      t ⬝ᵥ t = 1 ∧ p (Fin.last 3) = 1 ∧ (∀ j, (U.val (Fin.last 3) j * q j).im = 0) ∧
      ∀ i j, (p i * U.val i j * q j).im = s i * t j := by
  let q (j : Fin 4) := colPhase (U.val (Fin.last 3) j)
  have hq (j : Fin 4) : Complex.normSq (q j) = 1 := colPhase_normSq _
  let W₀ := U * phaseDiagonal q hq
  have hW₀ (i j : Fin 4) : W₀.val i j = U.val i j * q j := Matrix.mul_diagonal _ _ _ _
  have hreal (j : Fin 4) : W₀.val (Fin.last 3) j =
      (Real.sqrt (Complex.normSq (U.val (Fin.last 3) j)) : ℂ) := by
    rw [hW₀]
    exact mul_colPhase _
  have hreal₀ (j : Fin 4) : (W₀.val (Fin.last 3) j).im = 0 := by
    rw [hreal, Complex.ofReal_im]
  obtain ⟨H, hH, hHi, hrowH⟩ := real_reflection (W₀.val (Fin.last 3)) (Fin.last 3)
    (row_dot_self W₀ _ hreal₀) hreal₀ (by rw [hreal, Complex.ofReal_re]; positivity)
  let W := W₀ * H
  have hrow (j : Fin 4) : W.val (Fin.last 3) j = (Pi.single (Fin.last 3) 1 : Fin 4 → ℂ) j := by
    change (W₀.val (Fin.last 3) ᵥ* H.val) j = _
    exact congrFun hrowH j
  have hrow_last : W.val (Fin.last 3) (Fin.last 3) = 1 := by
    simp only [hrow, Pi.single_eq_same]
  have hrow_cast (j : Fin 3) : W.val (Fin.last 3) j.castSucc = 0 := by
    rw [hrow]
    simp [Pi.single_apply]
    exact (Fin.castSucc_lt_last j).ne
  have hcol_cast (i : Fin 3) : W.val i.castSucc (Fin.last 3) = 0 := by
    have he := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A i.castSucc (Fin.last 3))
      (Unitary.coe_mul_star_self W)
    simp only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply] at he
    rw [Fin.sum_univ_castSucc] at he
    simpa only [hrow_cast, hrow_last, star_zero, star_one, mul_zero, mul_one, Finset.sum_const_zero,
      zero_add, Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne] using he
  let V₀ := W.val.submatrix Fin.castSucc Fin.castSucc
  let V : unitary (Matrix (Fin 3) (Fin 3) ℂ) :=
    ⟨V₀, Matrix.mem_unitaryGroup_iff'.mpr (by
      ext i j
      have he := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A i.castSucc j.castSucc)
        (Unitary.coe_star_mul_self W)
      simp only [Matrix.mul_apply, Matrix.star_apply] at he
      rw [Fin.sum_univ_castSucc] at he
      simpa only [V₀, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply,
        Fin.castSucc_inj, hrow_cast, star_zero, zero_mul, add_zero] using he)⟩
  obtain ⟨t₀, p₀, s₀, ht₀, hp₀, him₀⟩ := hthree V
  let p : Fin 4 → ℂ := Fin.lastCases 1 p₀
  let s : Fin 4 → ℝ := Fin.lastCases 0 s₀
  let t : Fin 4 → ℝ := Fin.lastCases 0 t₀
  have hp (i : Fin 4) : Complex.normSq (p i) = 1 := by
    refine Fin.lastCases ?_ (fun a => ?_) i
    · simp only [p, Fin.lastCases_last, Complex.normSq_one]
    · simpa [p] using hp₀ a
  have him (i j : Fin 4) : (p i * W.val i j).im = s i * t j := by
    refine Fin.lastCases ?_ (fun a => ?_) i
    · refine Fin.lastCases ?_ (fun b => ?_) j
      · simp only [p, s, t, Fin.lastCases_last, hrow_last, one_mul, Complex.one_im, zero_mul]
      · simp only [p, s, Fin.lastCases_last, hrow_cast, mul_zero, Complex.zero_im, zero_mul]
    · refine Fin.lastCases ?_ (fun b => ?_) j
      · simp only [t, Fin.lastCases_last, hcol_cast, mul_zero, Complex.zero_im]
      · simpa [p, s, t, V, V₀] using him₀ a b
  have hback : W₀.val = W.val * H.val := by
    change W₀.val = (W₀.val * H.val) * H.val
    rw [mul_assoc, hH, mul_one]
  let t' (j : Fin 4) := ∑ k, t k * (H.val k j).re
  have ht : t ⬝ᵥ t = 1 := by
    change (∑ i, t i * t i) = 1
    rw [Fin.sum_univ_castSucc]
    simp only [t, Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, add_zero]
    exact ht₀
  have ht' : t' ⬝ᵥ t' = 1 := by
    let J := H.val.map Complex.re
    change (t ᵥ* J) ⬝ᵥ (t ᵥ* J) = 1
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_vecMul, orthogonal_re H hHi, Matrix.one_mulVec, ht]
  refine ⟨p, q, s, t', hp, hq, ht', by simp only [p, Fin.lastCases_last], fun j => ?_, fun i j => ?_⟩
  · rw [← hW₀]
    exact hreal₀ j
  · have he : p i * W₀.val i j = ∑ k, (p i * W.val i k) * H.val k j := by
      rw [hback, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => (mul_assoc _ _ _).symm)
    rw [mul_assoc, ← hW₀, he, Complex.im_sum, show s i * t' j = ∑ k, s i * (t k * (H.val k j).re)
      by exact Finset.mul_sum _ _ _]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.mul_im, hHi, mul_zero, zero_add, him, mul_assoc]

end OMA.MDO4.FourPhase

namespace OMA.MDO4

open scoped BigOperators Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def complexOrthogonal (O : Matrix.orthogonalGroup n ℝ) :
    unitary (Matrix n n ℂ) := by
  refine ⟨O.val.map Complex.ofReal, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  let F : Matrix n n ℝ →+* Matrix n n ℂ := Complex.ofRealHom.mapMatrix
  have ht : star (F O.val) = F O.val.transpose := by
    ext i j
    change star ((O.val j i : ℝ) : ℂ) = (O.val j i : ℂ)
    simp
  change F O.val * star (F O.val) = 1
  rw [ht, ← map_mul, (Matrix.mem_orthogonalGroup_iff n ℝ).mp O.property, map_one]

private def restrictUnitary {m : Type*} [Fintype m] [DecidableEq m] (e : m ≃ n)
    (U : unitary (Matrix n n ℂ)) : unitary (Matrix m m ℂ) := by
  refine ⟨U.val.submatrix e e, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  change U.val.submatrix e e * (star U.val).submatrix e e = 1
  have h : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
  rw [Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]

private theorem phaseData (hn : Fintype.card n = 4) (U : unitary (Matrix n n ℂ)) :
    ∃ (p q : n → ℂ) (s t : n → ℝ), (∀ i, Complex.normSq (p i) = 1) ∧
      (∀ j, Complex.normSq (q j) = 1) ∧ t ⬝ᵥ t = 1 ∧
      ∀ i j, (p i * U.val i j * q j).im = s i * t j := by
  let e := Fintype.equivFinOfCardEq hn
  obtain ⟨p, q, s, t, hp, hq, ht, _, _, h⟩ := FourPhase.exists_phases_rank_one_im_of_three
    ThreePhase.exists_row_phases_rank_one_im (restrictUnitary e.symm U)
  refine ⟨p ∘ e, q ∘ e, s ∘ e, t ∘ e, fun i => hp _, fun j => hq _, ?_, ?_⟩
  · exact (Equiv.sum_comp e (fun j => t j * t j)).trans ht
  · intro i j
    simpa [restrictUnitary, Function.comp_def] using h (e i) (e j)

theorem exists_two_real_block_laws (hn : Fintype.card n = 4) (U : unitary (Matrix n n ℂ)) :
    ∃ (P Q : Matrix.orthogonalGroup n ℝ) (a : ℝ), a ∈ Set.Icc 0 1 ∧
      ∀ I J : Finset n, blockMass (weight U) I J =
        a * blockMass (weight (complexOrthogonal P)) I J +
        (1 - a) * blockMass (weight (complexOrthogonal Q)) I J := by
  obtain ⟨p, q, s, t, hp, hq, ht, hi⟩ := phaseData hn U
  let V := FourPhase.phaseDiagonal p hp * U * FourPhase.phaseDiagonal q hq
  have hV (i j : n) : V.val i j = p i * U.val i j * q j := by
    change (Matrix.diagonal p * U.val * Matrix.diagonal q) i j = _
    simp
  have hweight : weight V = weight U := funext (weight_eq_of_phase_gauge U V p q hp hq hV)
  obtain ⟨A, u, z, hz, hA, hP, hQ⟩ := RealEndpoints.real_endpoints_of_rank_one_im V s t ht
    (fun i j => (congrArg Complex.im (hV i j)).trans (hi i j))
  let P : Matrix.orthogonalGroup n ℝ := ⟨_, hP⟩
  let Q : Matrix.orthogonalGroup n ℝ := ⟨_, hQ⟩
  have hz2 : z.re * z.re + z.im * z.im = 1 := hz
  have hzle : z.re ≤ 1 := by nlinarith [sq_nonneg z.im, sq_nonneg (z.re - 1)]
  have hzge : -1 ≤ z.re := by nlinarith [sq_nonneg z.im, sq_nonneg (z.re + 1)]
  refine ⟨P, Q, (1 + z.re) / 2, ⟨by linarith, by linarith⟩, fun I J => ?_⟩
  rw [← hweight, show 1 - (1 + z.re) / 2 = (1 - z.re) / 2 by ring]
  exact blockMass_of_phase_pencil V (complexOrthogonal P) (complexOrthogonal Q) A u t z hz
    (fun i j => congrArg (fun M : Matrix n n ℂ => M i j) hA)
    (fun _ _ => rfl) (fun _ _ => rfl) I J

end OMA.MDO4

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

namespace OMA.MDO4.SpectralOrbit

open scoped BigOperators Matrix Quaternion

open QuaternionCover (Quat Vec Mat coords spin)

abbrev Perm := Equiv.Perm (Fin 4)

abbrev Unitary4 := unitary (Matrix (Fin 4) (Fin 4) ℂ)

abbrev Orthogonal4 := Matrix.orthogonalGroup (Fin 4) ℝ

noncomputable def principal (w : Perm → ℝ) (i : Fin 4) : ℝ := blockMass w {0,i} {0,i}

private noncomputable def diagMass (w : Perm → ℝ) : ℝ := ∑ i, blockMass w {i} {i}

private noncomputable def crossMass (w : Perm → ℝ) : ℝ :=
  blockMass w {0,1} {0,2} + blockMass w {0,1} {1,3} -
    blockMass w {0,2} {0,1} - blockMass w {0,2} {2,3}

noncomputable def obstruction (w : Perm → ℝ) : ℝ := (crossMass w - diagMass w) / 4

def exceptional (σ : Perm) : ℤ :=
  match _root_.MDO4.Certificate.code σ with
  | 1234 => 2
  | 1243 | 1324 | 1423 | 1432 | 2134 | 2314 | 3214 | 3241 | 4132 | 4231 => 1
  | _ => 0

private def indicator (I J : Finset (Fin 4)) (σ : Perm) : ℤ := if I.image σ = J then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem exceptional_pointwise : ∀ σ : Perm, 2 * exceptional σ =
    (∑ i : Fin 4, indicator {i} {i} σ) - (indicator {0,1} {0,2} σ + indicator {0,1} {1,3} σ -
      indicator {0,2} {0,1} σ - indicator {0,2} {2,3} σ) := by decide

private theorem cast_indicator_sum (w : Perm → ℝ) (I J : Finset (Fin 4)) :
    (∑ σ : Perm, (indicator I J σ : ℝ) * w σ) = blockMass w I J := by
  simp [indicator, blockMass, apply_ite, ite_mul]

theorem obstruction_eq_exceptional (w : Perm → ℝ) :
    obstruction w = -(∑ σ : Perm, (exceptional σ : ℝ) * w σ)/2 := by
  have h (σ : Perm) : 2 * (exceptional σ : ℝ) =
      (∑ i : Fin 4, (indicator {i} {i} σ : ℝ)) -
      ((indicator {0,1} {0,2} σ : ℝ) + (indicator {0,1} {1,3} σ : ℝ) -
        (indicator {0,2} {0,1} σ : ℝ) - (indicator {0,2} {2,3} σ : ℝ)) := by
    exact_mod_cast exceptional_pointwise σ
  have hs := congrArg (fun f : Perm → ℝ => ∑ σ, f σ * w σ) (funext h)
  simp only [mul_assoc, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_mul] at hs
  rw [Finset.sum_comm] at hs
  simp only [cast_indicator_sum] at hs
  unfold obstruction crossMass diagMass
  linarith only [hs]

private def minor (A : Mat) (i j a b : Fin 4) : ℝ := A i a * A j b - A i b * A j a

private def diagSquare (A : Mat) : ℝ := ∑ i, (A i i)^2

private def crossSquare (A : Mat) : ℝ :=
  (minor A 0 1 0 2)^2 + (minor A 0 1 1 3)^2 - (minor A 0 2 0 1)^2 - (minor A 0 2 2 3)^2

private def coordProduct (q : Quat) : ℝ := q.re * q.imI * q.imJ * q.imK

private theorem principal_real (O : Orthogonal4) (i : Fin 4) (hi : i ≠ 0) :
    principal (weight (complexOrthogonal O)) i = (minor O.val 0 i 0 i)^2 := by
  have h := pairMarginal_eq_normSq (complexOrthogonal O) 0 i 0 i hi.symm hi.symm
  change _ = Complex.normSq ((O.val 0 0 : ℂ) * (O.val i i : ℂ) -
    (O.val 0 i : ℂ) * (O.val i 0 : ℂ)) at h
  simpa [principal, blockMass, Finset.image_insert, Finset.image_singleton, minor,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.normSq_apply, pow_two] using h

private theorem block_pair_real (O : Orthogonal4) (i j a b : Fin 4) (hij : i ≠ j) (hab : a ≠ b) :
    blockMass (weight (complexOrthogonal O)) {i,j} {a,b} = (minor O.val i j a b)^2 := by
  have h := pairMarginal_eq_normSq (complexOrthogonal O) i j a b hij hab
  change _ = Complex.normSq ((O.val i a : ℂ) * (O.val j b : ℂ) -
    (O.val i b : ℂ) * (O.val j a : ℂ)) at h
  simpa [blockMass, Finset.image_insert, Finset.image_singleton, minor,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.normSq_apply, pow_two] using h

private theorem diag_real (O : Orthogonal4) :
    diagMass (weight (complexOrthogonal O)) = diagSquare O.val := by
  unfold diagMass diagSquare
  apply Finset.sum_congr rfl
  intro i _
  simp only [blockMass, Finset.image_singleton, Finset.singleton_inj]
  change rowMarginal (complexOrthogonal O) i i = _
  rw [rowMarginal_eq_normSq]
  change Complex.normSq (O.val i i : ℂ) = _
  simp [Complex.normSq_apply, pow_two]

private theorem cross_real (O : Orthogonal4) :
    crossMass (weight (complexOrthogonal O)) = crossSquare O.val := by
  simp (disch := decide) only [crossMass, crossSquare, block_pair_real]

private def spinMatrix (q r : Quat) : Mat :=
  let a := q.re
  let b := q.imI
  let c := q.imJ
  let d := q.imK
  let t := r.re
  let u := r.imI
  let v := r.imJ
  let w := r.imK
  ![![a*t+b*u+c*v+d*w, a*u-b*t-c*w+d*v, a*v+b*w-c*t-d*u, a*w-b*v+c*u-d*t],
    ![-a*u+b*t-c*w+d*v, a*t+b*u-c*v-d*w, -a*w+b*v+c*u-d*t, a*v+b*w+c*t+d*u],
    ![-a*v+b*w+c*t-d*u, a*w+b*v+c*u+d*t, a*t-b*u+c*v-d*w, -a*u-b*t+c*w+d*v],
    ![-a*w-b*v+c*u+d*t, -a*v+b*w-c*t+d*u, a*u+b*t+c*w+d*v, a*t-b*u-c*v+d*w]]

private def columnSign (b : Bool) : Fin 4 → ℝ := if b then ![1,-1,-1,-1] else ![1,1,1,1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
private theorem spin_entry (q r : Quat) (b : Bool) (i j : Fin 4) :
    spin q r b i j = columnSign b j * spinMatrix q r i j := by
  have h₀ (v : Quat) : QuaternionCover.twist false v = v := by simp [QuaternionCover.twist]
  have h₁ (v : Quat) : QuaternionCover.twist true v = star v := by simp [QuaternionCover.twist]
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp only [spin, h₀, h₁, coords, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;>
    simp (disch := decide) [QuaternionCover.basisVec, QuaternionCover.ofCoords, spinMatrix,
      columnSign, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> ring

set_option maxRecDepth 16384 in
private theorem spin_diag (q r : Quat) (b : Bool) :
    diagSquare (spin q r b) = 4 * ∑ i, (coords q i)^2*(coords r i)^2 := by
  cases b <;>
    norm_num [diagSquare, spin_entry, coords, spinMatrix, columnSign, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
private theorem spin_cross (q r : Quat) (b : Bool) :
    crossSquare (spin q r b) = -8 *
      ((Quaternion.normSq q)^2 * coordProduct r + (Quaternion.normSq r)^2 * coordProduct q) := by
  cases b <;>
    norm_num [crossSquare, minor, spin_entry, spinMatrix, columnSign, coordProduct, Quaternion.normSq_def',
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> ring

private def pairCoord (q r : Quat) (i : Fin 4) : ℝ :=
  (coords q 0)^2 + (coords q i)^2 + (coords r 0)^2 + (coords r i)^2-1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
private theorem spin_principal (q r : Quat) (b : Bool) (i : Fin 4) (hi : i ≠ 0)
    (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1) :
    (minor (spin q r b) 0 i 0 i)^2 = (pairCoord q r i)^2 := by
  have h (k : Fin 4) (hk : k ≠ 0) : minor (spin q r b) 0 k 0 k = (if b then -1 else 1) *
      (((coords q 0)^2 + (coords q k)^2) * Quaternion.normSq r +
       ((coords r 0)^2 + (coords r k)^2) * Quaternion.normSq q -
       Quaternion.normSq q * Quaternion.normSq r) := by
    cases b <;> fin_cases k <;> first
    | exact False.elim (hk rfl)
    | (norm_num [minor, spin_entry, spinMatrix, columnSign, coords, Quaternion.normSq_def',
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring)
  rw [h i hi, hq, hr]
  cases b <;> simp [pairCoord] <;> ring

private theorem coord_sum_sq (q : Quat) : ∑ i, (coords q i)^2 = Quaternion.normSq q := by
  rw [Quaternion.normSq_def', Fin.sum_univ_four]
  simp [coords, pow_two]

private theorem scalar_pairCoord (q r : Quat) (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1) :
    -(2*(coordProduct q + coordProduct r)) - (∑ i, (coords q i)^2*(coords r i)^2) ≤
      |pairCoord q r 2 * pairCoord q r 3| := by
  let x (i : Fin 4) := |coords q i|
  let y (i : Fin 4) := |coords r i|
  have h := quaternion_scalar_bound x y (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) (by
    simp only [x, y, sq_abs, coord_sum_sq, hq, hr])
  have hn := (coord_sum_sq r).trans hr
  rw [Fin.sum_univ_four] at hn
  have h2 : (coords q 0)^2 - (coords r 1)^2 + ((coords q 2)^2 - (coords r 3)^2) =
      pairCoord q r 2 := by unfold pairCoord; linarith only [hn]
  have h3 : (coords q 0)^2 - (coords r 1)^2 + ((coords q 3)^2 - (coords r 2)^2) =
      pairCoord q r 3 := by unfold pairCoord; linarith only [hn]
  simp only [x, y, sq_abs, ← abs_mul, h2, h3] at h
  have hqabs := (le_abs_self (-(coordProduct q))).trans_eq (abs_neg _)
  have hrabs := (le_abs_self (-(coordProduct r))).trans_eq (abs_neg _)
  change 2 * (|coordProduct q| + |coordProduct r|) - _ ≤ _ at h
  linarith only [h, hqabs, hrabs]

private theorem coordProduct_eq_prod (q : Quat) : coordProduct q = ∏ i, coords q i := by
  simp [coordProduct, Fin.prod_univ_four, coords, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]

set_option maxRecDepth 8192 in
private theorem exists_index_permutation : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
    ∃ π : Perm, π 0 = 0 ∧ π 2 = i ∧ π 3 = j := by decide

private theorem scalar_pairCoord_at (q r : Quat) (hq : Quaternion.normSq q = 1)
    (hr : Quaternion.normSq r = 1) (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    -(2*(coordProduct q + coordProduct r)) - (∑ k, (coords q k)^2*(coords r k)^2) ≤
      |pairCoord q r i * pairCoord q r j| := by
  obtain ⟨π,h₀,h₂,h₃⟩ := exists_index_permutation i j hi hj hij
  let reindex (v : Quat) : Quat := QuaternionCover.ofCoords (coords v ∘ π)
  have he (v : Quat) (k : Fin 4) : coords (reindex v) k = coords v (π k) := by
    simp [reindex, QuaternionCover.coords_ofCoords]
  have hn (v : Quat) : Quaternion.normSq (reindex v) = Quaternion.normSq v := by
    rw [← coord_sum_sq (reindex v), ← coord_sum_sq v]
    simp only [he]
    exact Equiv.sum_comp π (fun k => (coords v k)^2)
  have hp (v : Quat) : coordProduct (reindex v) = coordProduct v := by
    simp only [coordProduct_eq_prod, he]
    exact Equiv.prod_comp π (coords v)
  have hs : (∑ k, (coords (reindex q) k)^2 * (coords (reindex r) k)^2) =
      ∑ k, (coords q k)^2 * (coords r k)^2 := by
    simp only [he]
    exact Equiv.sum_comp π (fun k => (coords q k)^2 * (coords r k)^2)
  have hpair (k : Fin 4) : pairCoord (reindex q) (reindex r) k = pairCoord q r (π k) := by
    simp only [pairCoord, he, h₀]
  have h := scalar_pairCoord (reindex q) (reindex r) ((hn q).trans hq) ((hn r).trans hr)
  simpa only [hp, hs, hpair, h₂, h₃] using h

theorem obstruction_le_principal_real_of_indices (O : Orthogonal4) (i j : Fin 4)
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    obstruction (weight (complexOrthogonal O)) ≤ Real.sqrt
      (principal (weight (complexOrthogonal O)) i * principal (weight (complexOrthogonal O)) j) := by
  obtain ⟨q,r,b,hq,hr,hO⟩ := QuaternionCover.exists_spin_of_orthogonal O
  rw [obstruction, cross_real, diag_real, principal_real O i hi, principal_real O j hj,
    hO, spin_cross, spin_diag, spin_principal q r b i hi hq hr, spin_principal q r b j hj hq hr,
    ← mul_pow, Real.sqrt_sq_eq_abs, hq, hr]
  norm_num
  have h := scalar_pairCoord_at q r hq hr i j hi hj hij
  rw [abs_mul] at h
  linarith only [h]

private theorem obstruction_mix {w v₁ v₂ : Perm → ℝ} {a : ℝ}
    (h : ∀ I J, blockMass w I J = a * blockMass v₁ I J + (1-a)*blockMass v₂ I J) :
    obstruction w = a * obstruction v₁ + (1-a) * obstruction v₂ := by
  simp only [obstruction, crossMass, diagMass, h, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem principal_nonnegative (U : Unitary4) (i : Fin 4) (hi : i ≠ 0) :
    0 ≤ principal (weight U) i := by
  simpa only [principal, blockMass, Finset.image_insert, Finset.image_singleton,
    pairMarginal_eq_normSq U 0 i 0 i hi.symm hi.symm] using
    Complex.normSq_nonneg (U.val 0 0 * U.val i i - U.val 0 i * U.val i 0)

private theorem sqrt_mul_mixture (a b x y u v : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    a * Real.sqrt (x*y) + b * Real.sqrt (u*v) ≤ Real.sqrt ((a*x+b*u)*(a*y+b*v)) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  rw [Real.sq_sqrt (by positivity : 0 ≤ (a*x+b*u)*(a*y+b*v)), Real.sqrt_mul hx, Real.sqrt_mul hu]
  let X := Real.sqrt x
  let Y := Real.sqrt y
  let U := Real.sqrt u
  let V := Real.sqrt v
  have hx' : X^2=x := Real.sq_sqrt hx
  have hy' : Y^2=y := Real.sq_sqrt hy
  have hu' : U^2=u := Real.sq_sqrt hu
  have hv' : V^2=v := Real.sq_sqrt hv
  change (a*(X*Y)+b*(U*V))^2 ≤ (a*x+b*u)*(a*y+b*v)
  rw [← hx', ← hy', ← hu', ← hv']
  nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (X*V-U*Y))]

theorem obstruction_le_principal_of_indices (U : Unitary4) (i j : Fin 4)
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    obstruction (weight U) ≤ Real.sqrt (principal (weight U) i * principal (weight U) j) := by
  obtain ⟨O₁,O₂,a,ha,hmix⟩ := exists_two_real_block_laws (n := Fin 4) (by decide) U
  let V₁ := complexOrthogonal O₁
  let V₂ := complexOrthogonal O₂
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ha.2
  have hP (i : Fin 4) : principal (weight U) i =
      a * principal (weight V₁) i + (1-a) * principal (weight V₂) i := hmix _ _
  rw [obstruction_mix hmix, hP i, hP j]
  exact (add_le_add (mul_le_mul_of_nonneg_left
    (obstruction_le_principal_real_of_indices O₁ i j hi hj hij) ha.1)
    (mul_le_mul_of_nonneg_left (obstruction_le_principal_real_of_indices O₂ i j hi hj hij) hb)).trans
    (sqrt_mul_mixture a (1-a) _ _ _ _ ha.1 hb
      (principal_nonnegative V₁ i hi) (principal_nonnegative V₁ j hj)
      (principal_nonnegative V₂ i hi) (principal_nonnegative V₂ j hj))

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
  ![2, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0]

set_option maxRecDepth 8192 in
def ordinaryInt : Fin 13 → Fin 24 → ℤ :=
  ![
    ![1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
    ![1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0],
    ![1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
    ![1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0]]

set_option maxRecDepth 8192 in
def exceptional (p : Fin 24) : ℝ := exceptionalInt p

set_option maxRecDepth 8192 in
def ordinary (i : Fin 13) (p : Fin 24) : ℝ := ordinaryInt i p

set_option maxRecDepth 8192 in
def blockIndicator (I J : Finset (Fin 4)) (p : Fin 24) : ℝ := blockIndicatorInt I J p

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
theorem exceptionalInt_eq_conjugate (p : Fin 24) :
    exceptionalInt p = SpectralOrbit.exceptional
      (Equiv.swap (1 : Fin 4) 2 * permutation p * Equiv.swap (1 : Fin 4) 2) := by
  revert p
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem permutation_bijective : Function.Bijective permutation := by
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

set_option maxRecDepth 8192 in
theorem expectation_blockIndicator (w : SpectralOrbit.Perm → ℝ) (I J : Finset (Fin 4)) :
    expectation w (blockIndicator I J) = blockMass w I J := by
  let e := Equiv.ofBijective permutation permutation_bijective
  simpa [e, expectation, blockIndicator, blockIndicatorInt, blockMass, apply_ite, ite_mul] using
    (Equiv.sum_comp e (fun σ => if I.image σ = J then w σ else 0))

set_option maxRecDepth 8192 in
theorem expectation_ordinary (w : SpectralOrbit.Perm → ℝ) (i : Fin 13) :
    expectation w (ordinary i) = ordinaryCost w i := by
  have h : ordinary i = blockIndicator (blockSets i).1 (blockSets i).2 := by
    funext p
    simp [ordinary, blockIndicator, ordinaryInt_eq_blockIndicator]
  rw [h, expectation_blockIndicator]
  rfl

set_option maxRecDepth 8192 in
theorem ordinaryCost_nonneg (U : SpectralOrbit.Unitary4) (i : Fin 13) :
    0 ≤ ordinaryCost (weight U) i := by
  classical
  let I := (blockSets i).1
  let J := (blockSets i).2
  change 0 ≤ blockMass (weight U) I J
  by_cases he : I.card = J.card
  · let e : I ≃ J := Fintype.equivOfCardEq (by simpa using he)
    rw [show blockMass (weight U) I J = _ from
      blockMarginal_eq_normSq_det U I J (Equiv.refl I) e]
    exact Complex.normSq_nonneg _
  · rw [blockMass_zero_of_card_ne _ _ _ he]

end OMA.MDO4.BlockGapCoordinates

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

section FourCycleExample

open scoped Matrix

open Matrix SpectralCubic SpectralMatching

end FourCycleExample

end OMA.MDO4.KroneckerCertificate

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

def checkNonnegativeAt (d : Fin s → ℕ) (w : ℕ) (e : Expr s) : Bool :=
  decide (e.bound < 2^w) && (decide (∀ i, e.deg i ≤ d i) && PackedSignCertificate.checkBox d w e.value)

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

def relabelUnitary (row col : Perm) (U : Unitary4) : Unitary4 := by
  refine ⟨U.val.submatrix row col, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  change U.val.submatrix row col * (star U.val).submatrix col row = 1
  have h : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
  rw [Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]

theorem prod_submatrix (A : Mat) (row col σ : Perm) :
    (∏ i, (A.submatrix row col) i (σ i)) = ∏ i, A i (relabelPerm row col σ i) := by
  simpa [relabelPerm, Equiv.Perm.mul_apply] using
    Equiv.prod_comp row (fun i => A i ((col * σ * row⁻¹) i))

theorem weight_relabel (U : Unitary4) (row col σ : Perm) :
    weight (relabelUnitary row col U) σ = weight U (relabelPerm row col σ) := by
  have hdet : ((star U.val).submatrix col row).det =
      ((Equiv.Perm.sign col : ℤ) : ℂ) * ((Equiv.Perm.sign row : ℤ) : ℂ) * (star U.val).det := by
    have hsub : (star U.val).submatrix col row =
        ((star U.val).submatrix col id).submatrix id row := rfl
    rw [hsub, Matrix.det_permute', Matrix.det_permute]
    ring
  change (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, (U.val.submatrix row col) i (σ i)) *
    ((star U.val).submatrix col row).det).re = _
  rw [hdet, prod_submatrix]
  unfold weight
  simp only [relabelPerm, Equiv.coe_fn_mk, map_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]
  congr 1
  ring

set_option maxHeartbeats 12000000 in
private theorem permutation_bijective : Function.Bijective permutation := by decide +kernel

noncomputable def permutationEquiv : Fin 24 ≃ Perm := Equiv.ofBijective permutation permutation_bijective

noncomputable def relabelIndex (row col : Perm) : Fin 24 ≃ Fin 24 :=
  permutationEquiv.trans ((relabelPerm row col).trans permutationEquiv.symm)

@[simp] theorem permutation_relabelIndex (row col : Perm) (p : Fin 24) :
    permutation (relabelIndex row col p) = relabelPerm row col (permutation p) := by
  exact permutationEquiv.apply_symm_apply _

theorem expectation_relabel (U : Unitary4) (row col : Perm) (g : Fin 24 → ℝ) :
    expectation (weight (relabelUnitary row col U)) (g ∘ relabelIndex row col) =
      expectation (weight U) g := by
  change (∑ p, g (relabelIndex row col p) * weight (relabelUnitary row col U) (permutation p)) =
    ∑ p, g p * weight U (permutation p)
  simp only [weight_relabel, ← permutation_relabelIndex]
  exact Equiv.sum_comp (relabelIndex row col) (fun p => g p * weight U (permutation p))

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

open BlockGapCoordinates (expectation exceptional ordinary ordinaryCost expectation_ordinary)

open BlockGapRelabel (Mat rankTwoGap permutationEquiv relabelUnitary)

open MvPolynomial (aeval)

open SpectralOrbit (Perm Unitary4)

noncomputable def positiveSupport (x : Fin 13 → ℝ) : Finset (Fin 13) := by
  classical
  exact Finset.univ.filter fun i => 0 < x i

end OMA.MDO4.SevenContactTarget

namespace OMA.MDO4.ContactOrbitData

open RelaxedOrders (permutation)

open BlockGapCoordinates

abbrev row (r : Fin 24) := permutation r

def flip : Fin 24 → Bool :=
  ![false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false]

private def inverseIndex : Fin 24 → Fin 24 :=
  ![0, 1, 2, 4, 3, 5, 6, 7, 12, 18, 13, 19, 8, 10, 14, 20, 16, 22, 9, 11, 15, 21, 17, 23]

def vertexTable : Fin 24 → Fin 24 → Fin 24 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
    ![0, 1, 5, 3, 4, 2, 6, 7, 19, 13, 18, 12, 11, 9, 21, 15, 23, 17, 10, 8, 20, 14, 22, 16],
    ![0, 5, 2, 3, 4, 1, 14, 16, 8, 22, 10, 20, 12, 13, 6, 19, 7, 18, 17, 15, 11, 21, 9, 23],
    ![0, 5, 1, 3, 4, 2, 14, 16, 15, 13, 17, 12, 20, 22, 21, 19, 23, 18, 10, 8, 11, 6, 9, 7],
    ![0, 2, 5, 3, 4, 1, 21, 23, 19, 22, 18, 20, 11, 9, 6, 8, 7, 10, 17, 15, 12, 14, 13, 16],
    ![0, 2, 1, 3, 4, 5, 21, 23, 15, 9, 17, 11, 20, 22, 14, 8, 16, 10, 18, 19, 12, 6, 13, 7],
    ![0, 1, 14, 20, 15, 21, 6, 7, 8, 10, 9, 11, 12, 18, 2, 4, 23, 17, 13, 19, 3, 5, 22, 16],
    ![0, 1, 21, 20, 15, 14, 6, 7, 19, 18, 13, 12, 11, 10, 5, 4, 16, 17, 9, 8, 3, 2, 22, 23],
    ![0, 21, 14, 20, 15, 1, 2, 23, 8, 22, 9, 3, 12, 18, 6, 19, 7, 13, 17, 4, 11, 5, 10, 16],
    ![0, 21, 1, 20, 15, 14, 2, 23, 4, 18, 17, 12, 3, 22, 5, 19, 16, 13, 9, 8, 11, 6, 10, 7],
    ![0, 14, 21, 20, 15, 1, 5, 16, 19, 22, 13, 3, 11, 10, 6, 8, 7, 9, 17, 4, 12, 2, 18, 23],
    ![0, 14, 1, 20, 15, 21, 5, 16, 4, 10, 17, 11, 3, 22, 2, 8, 23, 9, 13, 19, 12, 6, 18, 7],
    ![0, 5, 6, 11, 19, 21, 14, 16, 8, 10, 22, 20, 12, 17, 2, 4, 23, 18, 13, 15, 3, 1, 9, 7],
    ![0, 5, 21, 11, 19, 6, 14, 16, 15, 17, 13, 12, 20, 10, 1, 4, 7, 18, 22, 8, 3, 2, 9, 23],
    ![0, 21, 6, 11, 19, 5, 2, 23, 8, 9, 22, 3, 12, 17, 14, 15, 16, 13, 18, 4, 20, 1, 10, 7],
    ![0, 21, 5, 11, 19, 6, 2, 23, 4, 17, 18, 12, 3, 9, 1, 15, 7, 13, 22, 8, 20, 14, 10, 16],
    ![0, 6, 21, 11, 19, 5, 1, 7, 15, 9, 13, 3, 20, 10, 14, 8, 16, 22, 18, 4, 12, 2, 17, 23],
    ![0, 6, 5, 11, 19, 21, 1, 7, 4, 10, 18, 20, 3, 9, 2, 8, 23, 22, 13, 15, 12, 14, 17, 16],
    ![0, 2, 6, 12, 8, 14, 21, 23, 19, 18, 22, 20, 11, 17, 5, 4, 16, 10, 9, 15, 3, 1, 13, 7],
    ![0, 2, 14, 12, 8, 6, 21, 23, 15, 17, 9, 11, 20, 18, 1, 4, 7, 10, 22, 19, 3, 5, 13, 16],
    ![0, 14, 6, 12, 8, 2, 5, 16, 19, 13, 22, 3, 11, 17, 21, 15, 23, 9, 10, 4, 20, 1, 18, 7],
    ![0, 14, 2, 12, 8, 6, 5, 16, 4, 17, 10, 11, 3, 13, 1, 15, 7, 9, 22, 19, 20, 21, 18, 23],
    ![0, 6, 14, 12, 8, 2, 1, 7, 15, 13, 9, 3, 20, 18, 21, 19, 23, 22, 10, 4, 11, 5, 17, 16],
    ![0, 6, 2, 12, 8, 14, 1, 7, 4, 18, 10, 20, 3, 13, 5, 19, 16, 22, 9, 15, 11, 21, 17, 23]]

def axisTable : Fin 24 → Fin 13 → Fin 13 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
    ![0, 2, 1, 3, 4, 6, 5, 11, 12, 9, 10, 7, 8],
    ![1, 0, 2, 3, 5, 4, 6, 7, 8, 11, 12, 9, 10],
    ![1, 2, 0, 3, 5, 6, 4, 9, 10, 11, 12, 7, 8],
    ![2, 0, 1, 3, 6, 4, 5, 11, 12, 7, 8, 9, 10],
    ![2, 1, 0, 3, 6, 5, 4, 9, 10, 7, 8, 11, 12],
    ![0, 2, 1, 4, 3, 5, 6, 12, 11, 9, 10, 8, 7],
    ![0, 1, 2, 4, 3, 6, 5, 8, 7, 9, 10, 12, 11],
    ![2, 0, 1, 4, 5, 3, 6, 12, 11, 8, 7, 9, 10],
    ![2, 1, 0, 4, 5, 6, 3, 9, 10, 8, 7, 12, 11],
    ![1, 0, 2, 4, 6, 3, 5, 8, 7, 12, 11, 9, 10],
    ![1, 2, 0, 4, 6, 5, 3, 9, 10, 12, 11, 8, 7],
    ![1, 2, 0, 5, 3, 4, 6, 10, 9, 11, 12, 8, 7],
    ![1, 0, 2, 5, 3, 6, 4, 8, 7, 11, 12, 10, 9],
    ![2, 1, 0, 5, 4, 3, 6, 10, 9, 8, 7, 11, 12],
    ![2, 0, 1, 5, 4, 6, 3, 11, 12, 8, 7, 10, 9],
    ![0, 1, 2, 5, 6, 3, 4, 8, 7, 10, 9, 11, 12],
    ![0, 2, 1, 5, 6, 4, 3, 11, 12, 10, 9, 8, 7],
    ![2, 1, 0, 6, 3, 4, 5, 10, 9, 7, 8, 12, 11],
    ![2, 0, 1, 6, 3, 5, 4, 12, 11, 7, 8, 10, 9],
    ![1, 2, 0, 6, 4, 3, 5, 10, 9, 12, 11, 7, 8],
    ![1, 0, 2, 6, 4, 5, 3, 7, 8, 12, 11, 10, 9],
    ![0, 2, 1, 6, 5, 3, 4, 12, 11, 10, 9, 7, 8],
    ![0, 1, 2, 6, 5, 4, 3, 7, 8, 10, 9, 12, 11]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem vertex_left : ∀ r p, vertexTable (inverseIndex r) (vertexTable r p) = p := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem vertex_right : ∀ r p, vertexTable r (vertexTable (inverseIndex r) p) = p := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem axis_left : ∀ r i, axisTable (inverseIndex r) (axisTable r i) = i := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem axis_right : ∀ r i, axisTable r (axisTable (inverseIndex r) i) = i := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
def vertex (r : Fin 24) : Fin 24 ≃ Fin 24 :=
  ⟨vertexTable r,vertexTable (inverseIndex r),vertex_left r,vertex_right r⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
def axis (r : Fin 24) : Fin 13 ≃ Fin 13 :=
  ⟨axisTable r,axisTable (inverseIndex r),axis_left r,axis_right r⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem permutation_vertex : ∀ (r p : Fin 24), permutation (vertex r p) =
    row r * (if flip r then (permutation p)⁻¹ else permutation p) * (row r)⁻¹ := by
  intro r
  fin_cases r <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem exceptional_table : ∀ r p, exceptionalInt (vertexTable r p) = exceptionalInt p := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem exceptional_vertex (r p : Fin 24) : exceptional (vertex r p) = exceptional p := by
  exact congrArg (fun n : ℤ => (n : ℝ)) (exceptional_table r p)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem ordinary_table : ∀ r i p, ordinaryInt (axisTable r i) (vertexTable r p) =
    ordinaryInt i p := by
  intro r
  fin_cases r <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem ordinary_vertex (r : Fin 24) (i : Fin 13) (p : Fin 24) :
    ordinary (axis r i) (vertex r p) = ordinary i p := by
  exact congrArg (fun n : ℤ => (n : ℝ)) (ordinary_table r i p)

end OMA.MDO4.ContactOrbitData

namespace OMA.MDO4.BudgetSymmetry

open scoped Matrix BigOperators

open SpectralOrbit (Perm Unitary4)

open BlockGapRelabel (Mat rankTwoGap relabelPerm relabelUnitary)

open BlockGapCoordinates (expectation exceptional ordinary ordinaryCost expectation_ordinary)

open SevenContactTarget (positiveSupport)

open RelaxedOrders (permutation)

theorem prod_transpose (A : Mat) (s : Perm) : (∏ i, Aᵀ i (s i)) = ∏ i, A i (s⁻¹ i) := by
  simpa using Equiv.prod_comp s (fun i => A i (s⁻¹ i))

theorem weight_transpose (U : Unitary4) (s : Perm) :
    weight (Matrix.UnitaryGroup.transpose U) s = weight U s⁻¹ := by
  unfold weight
  change (((Equiv.Perm.sign s : ℤ) : ℂ) * (∏ i, U.valᵀ i (s i)) * (star (U.valᵀ)).det).re = _
  rw [prod_transpose, show star (U.valᵀ) = (star U.val)ᵀ from rfl, Matrix.det_transpose, Equiv.Perm.sign_inv]

def moveUnitary (q : Perm) (flip : Bool) (U : Unitary4) : Unitary4 :=
  if flip then Matrix.UnitaryGroup.transpose (relabelUnitary q q U) else relabelUnitary q q U

theorem weight_moveUnitary (q : Perm) (flip : Bool) (U : Unitary4) (s : Perm) :
    weight (moveUnitary q flip U) s = weight U (q * (if flip then s⁻¹ else s) * q⁻¹) := by
  cases flip <;> simp only [moveUnitary, Bool.false_eq_true, if_false, if_true, weight_transpose] <;>
    exact BlockGapRelabel.weight_relabel U q q _

section Transport

variable {q : Perm} {flip : Bool} {v : Fin 24 ≃ Fin 24} {a : Fin 13 ≃ Fin 13}

private theorem expectation_transport (U : Unitary4) (g : Fin 24 → ℝ)
    (hv : ∀ p, permutation (v p) = q * (if flip then (permutation p)⁻¹ else permutation p) * q⁻¹) :
    expectation (weight (moveUnitary q flip U)) (g ∘ v) = expectation (weight U) g := by
  change (∑ p, g (v p)*weight (moveUnitary q flip U) (permutation p)) = ∑ p, g p*weight U (permutation p)
  simp only [weight_moveUnitary, ← hv]
  exact Equiv.sum_comp v (fun p => g p * weight U (permutation p))

private theorem exceptional_transport (U : Unitary4)
    (hv : ∀ p, permutation (v p) = q * (if flip then (permutation p)⁻¹ else permutation p) * q⁻¹)
    (he : ∀ p, exceptional (v p) = exceptional p) :
    expectation (weight (moveUnitary q flip U)) exceptional = expectation (weight U) exceptional := by
  have h := expectation_transport U exceptional hv
  rwa [show exceptional ∘ v = exceptional from funext he] at h

private theorem ordinaryCost_transport (U : Unitary4)
    (hv : ∀ p, permutation (v p) = q * (if flip then (permutation p)⁻¹ else permutation p) * q⁻¹)
    (ho : ∀ i p, ordinary (a i) (v p) = ordinary i p) (i : Fin 13) :
    ordinaryCost (weight (moveUnitary q flip U)) i = ordinaryCost (weight U) (a i) := by
  have he := expectation_transport U (ordinary (a i)) hv
  rwa [show ordinary (a i) ∘ v = ordinary i from funext (ho i), expectation_ordinary, expectation_ordinary] at he

end Transport

def BudgetOn (S : Finset (Fin 13)) : Prop :=
  ∀ (U : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 → 0 < μ → (∀ i, 0 ≤ x i) →
    (∀ p, rankTwoGap A M p = μ * (exceptional p + ∑ i, x i * ordinary i p)) →
    positiveSupport x = S → expectation (weight U) exceptional < 0 →
      -expectation (weight U) exceptional ≤ ∑ i, x i * ordinaryCost (weight U) i

open ContactOrbitData (row flip vertex axis permutation_vertex exceptional_vertex ordinary_vertex)

def stabilizerUnitary (r : Fin 24) (U : Unitary4) : Unitary4 := moveUnitary (row r) (flip r) U

theorem exceptional_stabilizer (r : Fin 24) (U : Unitary4) :
    expectation (weight (stabilizerUnitary r U)) exceptional = expectation (weight U) exceptional :=
  exceptional_transport U (permutation_vertex r) (exceptional_vertex r)

theorem ordinaryCost_stabilizer (r : Fin 24) (U : Unitary4) (i : Fin 13) :
    ordinaryCost (weight (stabilizerUnitary r U)) i = ordinaryCost (weight U) (axis r i) :=
  ordinaryCost_transport U (permutation_vertex r) (ordinary_vertex r) i

end OMA.MDO4.BudgetSymmetry

namespace OMA.MDO4.SpectralOrbit

theorem principal_star_budget {τ A B C x y z : ℝ} (hτ : 0 < τ) (hA : 0 ≤ A)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hAB : τ^2 ≤ A*B) (hAC : τ^2 ≤ A*C)
    (hcost : x*A + y*B + z*C < 2*τ) : x*(y+z) < 1 := by
  have hA' : 0 < A := by
    rcases hA.eq_or_lt with h | h
    · rw [← h, zero_mul] at hAB
      nlinarith only [hAB, sq_pos_of_pos hτ]
    · exact h
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  · have hsum : x*A^2+(y+z)*τ^2 < 2*τ*A := by
      nlinarith only [mul_lt_mul_of_pos_right hcost hA',
        mul_le_mul_of_nonneg_left hAB hy, mul_le_mul_of_nonneg_left hAC hz]
    by_contra! hbig
    nlinarith only [mul_lt_mul_of_pos_left hsum h, sq_nonneg (x*A-τ),
      mul_le_mul_of_nonneg_right hbig (sq_nonneg τ)]

theorem compress_by_mass_bound {τ P a h R S : ℝ} (hP : 0 < P)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hS : 0 ≤ S)
    (hR : h*τ^2 ≤ P*R) (hcost : a*P+R+S < 2*τ) :
    0 < 1-a*h ∧ a*P+S/(1-a*h) < 2*τ := by
  have hsum : a*P^2+h*τ^2 < 2*τ*P := by
    nlinarith only [hR, mul_lt_mul_of_pos_right hcost hP, mul_nonneg hS hP.le]
  have hu : 0 < 1-a*h := by
    rcases ha.eq_or_lt with h0 | h0
    · simp [← h0]
    · by_contra! hbad
      have hbig : 1 ≤ a*h := by linarith
      nlinarith only [mul_lt_mul_of_pos_left hsum h0, sq_nonneg (a*P-τ),
        mul_le_mul_of_nonneg_right hbig (sq_nonneg τ)]
  have reserve : 2*τ*a*h ≤ a^2*h*P+R := by
    apply (mul_le_mul_iff_of_pos_right hP).1
    nlinarith only [hR, mul_nonneg hh (sq_nonneg (a*P-τ))]
  have bound : S < (2*τ-a*P)*(1-a*h) := by nlinarith only [hcost,reserve]
  exact ⟨hu, by linarith only [(div_lt_iff₀ hu).2 bound]⟩

theorem harmonic_root_budget {τ A B F s t : ℝ} (hτ : 0 ≤ τ) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hF : 0 ≤ F) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s+t)
    (h : τ ≤ A*(B+F)) : (s*t/(s+t))*τ^2 ≤ A^2*(s*B^2+t*F^2) := by
  have root := (sq_le_sq₀ hτ (mul_nonneg hA (add_nonneg hB hF))).2 h
  have hcs : s*t*(B+F)^2 ≤ (s+t)*(s*B^2+t*F^2) := by
    nlinarith only [sq_nonneg (s*B-t*F)]
  rw [div_mul_eq_mul_div, div_le_iff₀ hst]
  nlinarith only [mul_le_mul_of_nonneg_left root (mul_nonneg hs ht),
    mul_le_mul_of_nonneg_left hcs (sq_nonneg A)]

theorem crossed_pair_cost_pos {τ A F G a d e : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hmatrix : 2*τ ≤ A^2+2*A*(F+G)+2*F*G)
    (hcost : a*A^2+d*F^2+e*G^2 < 2*τ) :
    0 < (1+d)*(1+e)+a*(1-d*e) := by
  by_contra! h
  have hde : 1 < d*e := by
    by_contra! small
    have hprod := mul_nonneg ha (sub_nonneg.mpr small)
    have positive : 0 < (1+d)*(1+e) := by positivity
    linarith
  have hd' : 0 < d := by
    rcases hd.eq_or_lt with h | h
    · norm_num [← h] at hde
    · exact h
  let diff := a*A^2+d*F^2+e*G^2-(A^2+2*A*(F+G)+2*F*G)
  have negative : diff < 0 := by dsimp [diff]; linarith
  have identity : d*(d*e-1)*diff =
      (d*e-1)*(d*F-G-A)^2+((d*e-1)*G-(d+1)*A)^2+
      d*A^2*(-((1+d)*(1+e)+a*(1-d*e))) := by
    dsimp [diff]
    ring
  have nonnegative : 0 ≤ d*(d*e-1)*diff := by
    rw [identity]
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hde.le) (sq_nonneg _))
      (sq_nonneg _)) (mul_nonneg (mul_nonneg hd (sq_nonneg A)) (neg_nonneg.mpr h))
  exact (not_lt_of_ge nonnegative) (mul_neg_of_pos_of_neg (mul_pos hd' (sub_pos.mpr hde)) negative)

theorem shifted_singleton_cost_pos {τ A X Y F a x y f : ℝ}
    (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hF : 0 ≤ F)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : 0 ≤ f)
    (hpair : 2*τ ≤ F^2+2*F*(X+Y)+2*X*Y) (hroot : τ ≤ A*(X+F))
    (hcost : a*A^2+x*X^2+y*Y^2+f*F^2 < 2*τ) :
    0 < (1+x)*(1+(y+a))+f*(1-x*(y+a)) := by
  rcases le_total Y A with h | h
  · apply crossed_pair_cost_pos hf hx (add_nonneg hy ha) hpair
    nlinarith only [hcost,mul_le_mul_of_nonneg_left ((sq_le_sq₀ hY hA).2 h) ha]
  · have bound : 2*τ ≤ F^2+2*F*(X+A)+2*X*A := by
      nlinarith only [hroot,sq_nonneg F,mul_nonneg hF hX]
    apply crossed_pair_cost_pos hf hx (add_nonneg hy ha) bound
    nlinarith only [hcost,mul_le_mul_of_nonneg_left ((sq_le_sq₀ hA hY).2 h) hy]

theorem reciprocal_mixed_budget {τ A X F a x f : ℝ}
    (hτ : 0 < τ) (hA : 0 < A) (hX : 0 ≤ X) (hF : 0 ≤ F)
    (ha : 0 ≤ a) (hx : 0 < x) (hf : 0 < f) (hroot : τ ≤ A*(X+F))
    (hcost : a*A^2+x*X^2+f*F^2 < 2*τ) : a < 1/x+1/f := by
  have hsum : 0 < x+f := add_pos hx hf
  have bound := harmonic_root_budget hτ.le hA.le hX hF hx.le hf.le hsum hroot
  have h := compress_by_mass_bound (τ := τ) (S := 0) (sq_pos_of_pos hA) ha
    (show 0 ≤ x*f/(x+f) by positivity) (le_refl 0) bound (by linarith only [hcost])
  have hratio : a*(x*f/(x+f)) < 1 := sub_pos.mp h.1
  rw [← mul_div_assoc,div_lt_iff₀ hsum] at hratio
  rw [div_add_div _ _ hx.ne' hf.ne',lt_div_iff₀ (mul_pos hx hf)]
  linarith only [hratio]

end OMA.MDO4.SpectralOrbit

namespace OMA.MDO4.CanonicalMatrixBudget

open scoped BigOperators Matrix Quaternion

open QuaternionCover (Vec Quat Mat coords spin orthogonalSpin)

open SpectralOrbit (Perm Unitary4 Orthogonal4)

open BlockGapCoordinates (expectation exceptional ordinaryCost)

noncomputable section

private def squaredNorm (q : Vec) : ℝ := q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2

private def coordinateProduct (q : Vec) : ℝ := q 0 * q 1 * q 2 * q 3

private def spinObstruction (q r : Vec) : ℝ :=
  2 * (coordinateProduct q + coordinateProduct r) - ∑ i, (q i)^2 * (r i)^2

private def spinPrincipal (q r : Vec) : ℝ :=
  (q 0^2 + q 1^2 + r 0^2 + r 1^2 - q 2^2 - q 3^2 - r 2^2 - r 3^2) / 2

private def spinSingleton (q r : Vec) : ℝ := q 0*r 0 + q 1*r 1 + q 2*r 2 + q 3*r 3

private def spinCrossed (q r : Vec) : ℝ := q 0*q 1 + r 0*r 1 - q 2*q 3 - r 2*r 3

private def spinAuxiliary (q r : Vec) : ℝ := -(q 0*r 1 + q 1*r 0 + q 2*r 3 + q 3*r 2)

private theorem spinObstruction_nonpos_of_principal_zero (q r : Vec)
    (hn : squaredNorm q = squaredNorm r) (ha : spinPrincipal q r = 0) : spinObstruction q r ≤ 0 := by
  let x : Vec := ![|q 0|, |q 2|, |q 1|, |q 3|]
  let y : Vec := ![|r 0|, |r 2|, |r 1|, |r 3|]
  have hxy : (∑ i, (x i)^2) = ∑ i, (y i)^2 := by
    simp [x, y, Fin.sum_univ_four]
    unfold squaredNorm at hn
    linarith only [hn]
  have h := SpectralOrbit.quaternion_scalar_bound x y (fun i => by fin_cases i <;> simp [x])
    (fun i => by fin_cases i <;> simp [y]) hxy
  have hzero : x 0 ^ 2 - y 1 ^ 2 + (x 2 ^ 2 - y 3 ^ 2) = 0 := by
    simp [x, y]
    unfold squaredNorm at hn
    unfold spinPrincipal at ha
    linarith only [hn, ha]
  have hq : coordinateProduct q ≤ coordinateProduct x := by
    have hb := le_abs_self (coordinateProduct q)
    simp only [coordinateProduct, abs_mul] at hb
    simp [coordinateProduct, x]
    linarith only [hb]
  have hr : coordinateProduct r ≤ coordinateProduct y := by
    have hb := le_abs_self (coordinateProduct r)
    simp only [coordinateProduct, abs_mul] at hb
    simp [coordinateProduct, y]
    linarith only [hb]
  have hpair : (∑ i, (x i)^2 * (y i)^2) = ∑ i, (q i)^2 * (r i)^2 := by
    simp [x, y, Fin.sum_univ_four]
    ring
  change spinObstruction x y ≤ _ at h
  rw [hzero, zero_mul, abs_zero] at h
  unfold spinObstruction at h ⊢
  rw [hpair] at h
  linarith only [h, hq, hr]

private abbrev Triple := Fin 3 → ℝ

private def lorentz (x y : Triple) : ℝ := x 0*y 0 - x 1*y 1 - x 2*y 2

private def nullTriple (x y : ℝ) : Triple := ![x^2+y^2, 2*x*y, x^2-y^2]

private theorem nullTriple_time_nonneg (x y : ℝ) : 0 ≤ nullTriple x y 0 := by
  change 0 ≤ x^2 + y^2
  positivity

private theorem nullTriple_null (x y : ℝ) : lorentz (nullTriple x y) (nullTriple x y) = 0 := by
  simp [lorentz, nullTriple]
  ring

private theorem lorentz_nonneg {x y : Triple} (hx : 0 ≤ x 0) (hy : 0 ≤ y 0)
    (hx' : 0 ≤ lorentz x x) (hy' : 0 ≤ lorentz y y) : 0 ≤ lorentz x y := by
  have hxs : x 1^2 + x 2^2 ≤ x 0^2 := by
    unfold lorentz at hx'
    nlinarith only [hx']
  have hys : y 1^2 + y 2^2 ≤ y 0^2 := by
    unfold lorentz at hy'
    nlinarith only [hy']
  have hbound : (x 1*y 1 + x 2*y 2)^2 ≤ (x 0*y 0)^2 := by
    have h := mul_le_mul hxs hys (by positivity : 0 ≤ y 1^2+y 2^2) (sq_nonneg (x 0))
    nlinarith only [h, sq_nonneg (x 1*y 2-x 2*y 1)]
  have hle := le_of_sq_le_sq hbound (mul_nonneg hx hy)
  unfold lorentz
  linarith only [hle]

private def bell (q r : Vec) : Fin 4 → Triple :=
  ![nullTriple (-q 0+q 1) (r 1-r 0), nullTriple (-q 0-q 1) (r 1+r 0),
    nullTriple (r 3+r 2) (q 2+q 3), nullTriple (r 3-r 2) (q 2-q 3)]

private def walsh (a b c d : ℝ) (v : Fin 4 → Triple) : Triple :=
  (1/4 : ℝ) • (a • v 0 + b • v 1 + c • v 2 + d • v 3)

private abbrev walshZero := walsh 1 1 1 1

private abbrev walshFirst := walsh 1 (-1) 1 (-1)

private abbrev walshSecond := walsh 1 1 (-1) (-1)

private abbrev walshBoth := walsh 1 (-1) (-1) 1

private theorem walsh_bounds (v : Fin 4 → Triple) (hf : ∀ i, 0 ≤ v i 0)
    (hn : ∀ i, lorentz (v i) (v i) = 0) (hpos : 0 < lorentz (walshBoth v) (walshBoth v)) :
    let D := lorentz (walshBoth v) (walshBoth v)
    D ≤ |lorentz (walshZero v) (walshBoth v)| ∧
      lorentz (walshSecond v) (walshSecond v) + D ≤ 0 ∧
      lorentz (walshZero v) (walshBoth v) = -lorentz (walshSecond v) (walshFirst v) := by
  dsimp only
  let M := walshBoth v
  let D := lorentz M M
  have hpos' : 0 < D := hpos
  have hflip : lorentz (-M) (-M) = D := by simp [lorentz, D]
  refine ⟨?_, ?_, ?_⟩
  · change D ≤ |lorentz (walshZero v) M|
    by_cases hM : 0 ≤ M 0
    · have hdiff : lorentz (walshZero v) M - D = (lorentz (v 1) M + lorentz (v 2) M)/2 := by
        simp only [lorentz, M, D, walsh, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      have hpair (i : Fin 4) := lorentz_nonneg (hf i) hM (hn i).ge hpos'.le
      exact (show D ≤ lorentz (walshZero v) M by linarith only [hdiff, hpair 1, hpair 2]).trans
        (le_abs_self _)
    · have hM' : 0 ≤ (-M) 0 := neg_nonneg.mpr (le_of_not_ge hM)
      have hdiff : -lorentz (walshZero v) M - D = (lorentz (v 0) (-M) + lorentz (v 3) (-M))/2 := by
        simp only [lorentz, M, D, walsh, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
        ring
      have hpair (i : Fin 4) := lorentz_nonneg (hf i) hM' (hn i).ge (hflip.ge.trans' hpos'.le)
      exact (show D ≤ -lorentz (walshZero v) M by linarith only [hdiff, hpair 0, hpair 3]).trans
        (neg_le_abs _)
  · have hid : lorentz (walshSecond v) (walshSecond v) + D =
        (lorentz (v 0) (v 0) + lorentz (v 1) (v 1) + lorentz (v 2) (v 2) + lorentz (v 3) (v 3) -
          2*lorentz (v 0) (v 2) - 2*lorentz (v 1) (v 3))/8 := by
      simp only [lorentz, M, D, walsh, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    have h₁ := lorentz_nonneg (hf 0) (hf 2) (hn 0).ge (hn 2).ge
    have h₂ := lorentz_nonneg (hf 1) (hf 3) (hn 1).ge (hn 3).ge
    change lorentz (walshSecond v) (walshSecond v) + D ≤ 0
    rw [hid, hn 0, hn 1, hn 2, hn 3]
    linarith only [h₁, h₂]
  · have hid : lorentz (walshZero v) M + lorentz (walshSecond v) (walshFirst v) =
        (lorentz (v 0) (v 0) - lorentz (v 1) (v 1) - lorentz (v 2) (v 2) + lorentz (v 3) (v 3))/8 := by
      simp only [lorentz, M, walsh, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hn 0, hn 1, hn 2, hn 3] at hid
    exact eq_neg_of_add_eq_zero_left (by simpa using hid)

private theorem bell_second (q r : Vec) : walshSecond (bell q r) =
    ![spinPrincipal q r, spinAuxiliary q r, (squaredNorm q - squaredNorm r)/2] := by
  funext i
  fin_cases i <;>
    simp [walsh, bell, nullTriple, spinPrincipal, spinAuxiliary, squaredNorm, smul_eq_mul] <;> ring

private theorem bell_first_time (q r : Vec) : walshFirst (bell q r) 0 = -spinCrossed q r := by
  simp [walsh, bell, nullTriple, spinCrossed, smul_eq_mul]
  ring

private theorem bell_first_space (q r : Vec) : walshFirst (bell q r) 1 = spinSingleton q r := by
  simp [walsh, bell, nullTriple, spinSingleton, smul_eq_mul]
  ring

private def discriminant (q r : Vec) : ℝ := 2*spinObstruction q r + (spinSingleton q r)^2

private theorem bell_both_square (q r : Vec) :
    lorentz (walshBoth (bell q r)) (walshBoth (bell q r)) = discriminant q r := by
  simp [lorentz, walsh, bell, nullTriple, discriminant, spinObstruction, spinSingleton,
    coordinateProduct, Fin.sum_univ_four, smul_eq_mul]
  ring

private def boost (k l : ℝ) (q r : Vec) : Vec :=
  ![k*q 0-l*r 1, k*q 1-l*r 0, k*q 2+l*r 3, k*q 3+l*r 2]

private theorem boost_norm (k l : ℝ) (q r : Vec) :
    squaredNorm (boost k l q r) - squaredNorm (boost k l r q) = (k^2-l^2)*(squaredNorm q-squaredNorm r) := by
  simp [boost, squaredNorm]
  ring

private theorem boost_principal (k l : ℝ) (q r : Vec) :
    spinPrincipal (boost k l q r) (boost k l r q) =
      (k^2+l^2)*spinPrincipal q r + 2*k*l*spinAuxiliary q r := by
  simp [boost, spinPrincipal, spinAuxiliary]
  ring

private theorem boost_singleton (k l : ℝ) (q r : Vec) :
    spinSingleton (boost k l q r) (boost k l r q) =
      (k^2+l^2)*spinSingleton q r - 2*k*l*spinCrossed q r := by
  simp [boost, spinSingleton, spinCrossed]
  ring

private theorem boost_discriminant (k l : ℝ) (q r : Vec) :
    discriminant (boost k l q r) (boost k l r q) = (k^2-l^2)^2*discriminant q r := by
  simp [discriminant, spinObstruction, spinSingleton, coordinateProduct, Fin.sum_univ_four, boost]
  ring

private theorem discriminant_estimate {h A B X D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hX : 0 ≤ X)
    (hh : A < h) (h₁ : D ≤ h*B + X) (h₂ : D*(h^2-A^2) ≤ (h*B + X)^2) :
    D ≤ B^2+2*A*B+2*X := by
  by_cases hJ : h*B+X ≤ B^2+2*A*B+2*X
  · exact h₁.trans hJ
  · have hJ' : X < B*(h-B-2*A) := by linarith only [lt_of_not_ge hJ]
    have hH : 0 < h-B-2*A := pos_of_mul_pos_right (hX.trans_lt hJ') hB
    have hab : 0 ≤ 2*h^2-A*B-2*A^2 := by
      have hBh : B ≤ h := by linarith only [hH, hA]
      have hAh : 2*A ≤ h := by linarith only [hH, hB]
      nlinarith only [mul_le_mul_of_nonneg_left hBh hA, mul_le_mul_of_nonneg_left hAh hA,
        mul_nonneg (hA.trans hh.le) (sub_nonneg.mpr hh.le)]
    have hx : 0 ≤ 2*h^2-2*A^2-2*B*h-X := by
      have hhB : 2*A ≤ h-B := by linarith only [hH]
      have h2h : A ≤ 2*h-B := by linarith only [hh, hH, hA]
      have hp := mul_le_mul h2h hhB (by positivity : 0 ≤ 2*A) (by linarith only [h2h, hA])
      nlinarith only [hp, hJ', mul_nonneg hA hB]
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr ((sq_lt_sq₀ hA (hA.trans hh.le)).2 hh))).mp
    have hprod : (h*B+X)^2 ≤ (B^2+2*A*B+2*X)*(h^2-A^2) := by
      nlinarith only [mul_nonneg (mul_nonneg hA hB) hab, mul_nonneg hX hx]
    exact h₂.trans hprod

private theorem spin_dcf (q r : Vec) (hn : squaredNorm q = squaredNorm r) :
    spinObstruction q r ≤ |spinPrincipal q r| * (|spinSingleton q r| + |spinCrossed q r|) := by
  let A := spinPrincipal q r
  let B := spinSingleton q r
  let F := spinCrossed q r
  let U := spinAuxiliary q r
  let D := discriminant q r
  have hd : D = 2*spinObstruction q r+B^2 := rfl
  change spinObstruction q r ≤ |A| * (|B| + |F|)
  by_cases hτ : spinObstruction q r ≤ 0
  · exact hτ.trans (by positivity)
  have hD : 0 < D := by linarith only [hd, sq_nonneg B, lt_of_not_ge hτ]
  have hb := bell_both_square q r
  have hnn (i : Fin 4) : 0 ≤ bell q r i 0 := by fin_cases i <;> exact nullTriple_time_nonneg _ _
  have hnz (i : Fin 4) : lorentz (bell q r i) (bell q r i) = 0 := by
    fin_cases i <;> exact nullTriple_null _ _
  obtain ⟨hmain, heta, hpair⟩ := walsh_bounds (bell q r) hnn hnz (hb ▸ hD)
  have h2 : walshSecond (bell q r) = ![A, U, 0] := by rw [bell_second, hn, sub_self, zero_div]
  rw [hb, h2] at heta
  have hD' : A^2-U^2+D ≤ 0 := by simpa [lorentz, pow_two] using heta
  have hsp : 0 < U^2-A^2 := by linarith only [hD', hD]
  have hAU : |A| < |U| := by
    apply (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    simpa only [sq_abs] using (sub_pos.mp hsp)
  rw [h2] at hpair
  have he : lorentz (walshZero (bell q r)) (walshBoth (bell q r)) = A*F + U*B := by
    rw [hpair]
    simp [lorentz, bell_first_time, bell_first_space, A, B, F, U]
    ring
  have hfirst : D ≤ |U| * |B| + |A| * |F| := by
    rw [hb, he] at hmain
    exact hmain.trans (by simpa [abs_mul, add_comm] using abs_add_le (A*F) (U*B))
  let s := if 0 ≤ U then Real.sqrt (U^2-A^2) else -(Real.sqrt (U^2-A^2))
  let k := U+s
  let l := -A
  have hs : s^2 = U^2-A^2 := by
    dsimp only [s]
    split <;> simp [Real.sq_sqrt hsp.le]
  have hk : k ≠ 0 := by
    have ht := Real.sqrt_pos.2 hsp
    dsimp only [k, s]
    split <;> rename_i hu <;> linarith only [ht, hu]
  have hsumSq : k^2+l^2 = 2*U*k := by
    dsimp only [k, l]
    linear_combination hs
  have hdiffSq : k^2-l^2 = 2*s*k := by
    dsimp only [k, l]
    linear_combination -hs
  let q' := boost k l q r
  let r' := boost k l r q
  have hn' : squaredNorm q' = squaredNorm r' := by
    apply sub_eq_zero.mp
    rw [boost_norm, hn, sub_self, mul_zero]
  have ha' : spinPrincipal q' r' = 0 := by
    rw [boost_principal, hsumSq]
    change (2*U*k)*A+2*k*(-A)*U = 0
    ring
  have hb' : spinSingleton q' r' = 2*k*(U*B+A*F) := by
    rw [boost_singleton, hsumSq]
    change (2*U*k)*B-2*k*(-A)*F = _
    ring
  have ht' := spinObstruction_nonpos_of_principal_zero q' r' hn' ha'
  have hsecond : D*(U^2-A^2) ≤ (U*B+A*F)^2 := by
    have htop : discriminant q' r' ≤ (spinSingleton q' r')^2 := by
      unfold discriminant
      linarith only [ht']
    rw [boost_discriminant, hdiffSq, hb'] at htop
    change (2*s*k)^2*D ≤ (2*k*(U*B+A*F))^2 at htop
    rw [show (2*s*k)^2 = (2*k)^2*s^2 by ring, hs] at htop
    apply (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hk))).mp
    nlinarith only [htop]
  have htri : |U*B+A*F| ≤ |U| * |B| + |A| * |F| := by
    simpa only [abs_mul] using abs_add_le (U*B) (A*F)
  have htriSq : (U*B+A*F)^2 ≤ (|U| * |B| + |A| * |F|)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 htri
  have hbounded := discriminant_estimate (abs_nonneg A) (abs_nonneg B)
    (mul_nonneg (abs_nonneg A) (abs_nonneg F)) hAU hfirst
    (by simpa only [sq_abs] using hsecond.trans htriSq)
  rw [sq_abs] at hbounded
  linarith only [hd, hbounded]

def canonicalObstruction (w : Perm → ℝ) : ℝ := -expectation w exceptional / 2

theorem canonicalObstruction_eq_blocks (w : Perm → ℝ) :
    canonicalObstruction w =
      -((∑ i : Fin 4, blockMass w {i} {i}) + blockMass w {0,1} {0,2} +
        blockMass w {0,1} {1,3} - blockMass w {0,2} {0,1} - blockMass w {0,2} {2,3}) / 4 := by
  let b := BlockGapCoordinates.blockIndicator
  have h : (2 : ℝ) • exceptional =
      (∑ i : Fin 4, b {i} {i}) + b {0,1} {0,2} + b {0,1} {1,3} - b {0,2} {0,1} - b {0,2} {2,3} := by
    funext p
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_apply,
      exceptional, b, BlockGapCoordinates.blockIndicator]
    exact_mod_cast BlockGapCoordinates.exceptionalInt_eq_blocks p
  have he := congrArg (expectation w) h
  simp only [b, map_smul, map_sum, map_add, map_sub, smul_eq_mul,
    BlockGapCoordinates.expectation_blockIndicator] at he
  unfold canonicalObstruction
  linarith only [he]

private def minor (O : Mat) (i j a b : Fin 4) : ℝ := O i a * O j b - O i b * O j a

private theorem realPairMass (O : Orthogonal4) (i j a b : Fin 4) (hij : i ≠ j) (hab : a ≠ b) :
    blockMass (weight (complexOrthogonal O)) {i,j} {a,b} = (minor O.val i j a b)^2 := by
  have h := pairMarginal_eq_normSq (complexOrthogonal O) i j a b hij hab
  change _ = Complex.normSq ((O.val i a : ℂ) * (O.val j b : ℂ) - (O.val i b : ℂ) * (O.val j a : ℂ)) at h
  simpa only [blockMass, Finset.image_insert, Finset.image_singleton, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.normSq_ofReal, minor, pow_two] using h

private theorem realSingletonMass (O : Orthogonal4) (i a : Fin 4) :
    blockMass (weight (complexOrthogonal O)) {i} {a} = (O.val i a)^2 := by
  simp only [blockMass, Finset.image_singleton, Finset.singleton_inj]
  change rowMarginal (complexOrthogonal O) i a = _
  rw [rowMarginal_eq_normSq]
  change Complex.normSq (O.val i a : ℂ) = _
  simp only [Complex.normSq_ofReal, pow_two]

private def spinEntries (q r : Quat) : Mat :=
  let a := q.re
  let b := q.imI
  let c := q.imJ
  let d := q.imK
  let t := r.re
  let u := r.imI
  let v := r.imJ
  let w := r.imK
  ![![a*t+b*u+c*v+d*w, a*u-b*t-c*w+d*v, a*v+b*w-c*t-d*u, a*w-b*v+c*u-d*t],
    ![-a*u+b*t-c*w+d*v, a*t+b*u-c*v-d*w, -a*w+b*v+c*u-d*t, a*v+b*w+c*t+d*u],
    ![-a*v+b*w+c*t-d*u, a*w+b*v+c*u+d*t, a*t-b*u+c*v-d*w, -a*u-b*t+c*w+d*v],
    ![-a*w-b*v+c*u+d*t, -a*v+b*w-c*t+d*u, a*u+b*t+c*w+d*v, a*t-b*u-c*v+d*w]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 24000000 in
private theorem spin_eq_entries (q r : Quat) : spin q r false = spinEntries q r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [spin, QuaternionCover.twist, Bool.false_eq_true, if_false, coords, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;>
    simp (disch := decide) [QuaternionCover.basisVec, QuaternionCover.ofCoords, spinEntries,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> ring

private theorem squaredNorm_coords (q : Quat) : squaredNorm (coords q) = Quaternion.normSq q := by
  simp [squaredNorm, coords, Quaternion.normSq_def', pow_two]

private def crossSquares (O : Mat) : ℝ :=
  (minor O 0 1 0 2)^2 + (minor O 0 1 1 3)^2 -
    (minor O 0 2 0 1)^2 - (minor O 0 2 2 3)^2

private theorem spin_diag_sq (q r : Quat) : (∑ i, (spin q r false i i)^2) =
    4 * ∑ i, (coords q i)^2 * (coords r i)^2 := by
  simp [spin_eq_entries, spinEntries, coords, Fin.sum_univ_four]
  ring

set_option maxHeartbeats 22000000 in
private theorem spin_cross_sq (q r : Quat) : crossSquares (spin q r false) =
    -8 * ((Quaternion.normSq q)^2 * coordinateProduct (coords r) +
      (Quaternion.normSq r)^2 * coordinateProduct (coords q)) := by
  simp [spin_eq_entries, crossSquares, minor, spinEntries, coords, coordinateProduct, Quaternion.normSq_def']
  ring

private theorem spin_principal_eq (q r : Quat) (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1) :
    minor (spin q r false) 0 1 0 1 = spinPrincipal (coords q) (coords r) := by
  have h : minor (spin q r false) 0 1 0 1 =
      (q.re^2+q.imI^2)*Quaternion.normSq r+(r.re^2+r.imI^2)*Quaternion.normSq q-
        Quaternion.normSq q*Quaternion.normSq r := by
    simp [spin_eq_entries, spinEntries, minor, Quaternion.normSq_def']
    ring
  rw [h, hq, hr]
  rw [← squaredNorm_coords] at hq hr
  simp [spinPrincipal, coords]
  change q.re^2+q.imI^2+q.imJ^2+q.imK^2 = 1 at hq
  change r.re^2+r.imI^2+r.imJ^2+r.imK^2 = 1 at hr
  linarith only [hq, hr]

private theorem spin_crossed_eq (q r : Quat) (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1) :
    minor (spin q r false) 0 2 0 3 = -spinCrossed (coords q) (coords r) := by
  have h : minor (spin q r false) 0 2 0 3 =
      (-q.re*q.imI+q.imJ*q.imK)*Quaternion.normSq r +
      (-r.re*r.imI+r.imJ*r.imK)*Quaternion.normSq q := by
    simp [spin_eq_entries, spinEntries, minor, Quaternion.normSq_def']
    ring
  rw [h, hq, hr]
  simp [spinCrossed, coords]
  ring

private theorem spin_singleton_eq (q r : Quat) : spin q r false 0 0 = spinSingleton (coords q) (coords r) := by
  simp [spin_eq_entries, spinEntries, spinSingleton, coords]

private theorem exists_proper_spin_law (O : Orthogonal4) :
    ∃ (q r : Quat) (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1),
      weight (complexOrthogonal O) = weight (complexOrthogonal (orthogonalSpin q r false hq hr)) := by
  obtain ⟨q, r, b, hq, hr, hO⟩ := QuaternionCover.exists_spin_of_orthogonal O
  let V := complexOrthogonal (orthogonalSpin q r false hq hr)
  let d : Fin 4 → ℝ := if b then ![1,-1,-1,-1] else 1
  have hd (j : Fin 4) : Complex.normSq (d j : ℂ) = 1 := by
    cases b <;> fin_cases j <;> norm_num [d, Complex.normSq_ofReal]
  have hx : O.val = spin q r false * Matrix.diagonal d := by
    rw [hO]
    cases b
    · simp [d]
    · simpa [d] using QuaternionCover.spin_conj_eq_mul_diagonal q r
  have he (i j : Fin 4) : (complexOrthogonal O).val i j = 1 * V.val i j * (d j : ℂ) := by
    change (O.val i j : ℂ) = 1 * ((spin q r false i j : ℝ) : ℂ) * (d j : ℂ)
    rw [hx, Matrix.mul_diagonal]
    simp
  refine ⟨q, r, hq, hr, funext fun σ => ?_⟩
  exact weight_eq_of_phase_gauge V (complexOrthogonal O) (fun _ => 1) (fun j => (d j : ℂ))
    (fun _ => Complex.normSq_one) hd he σ

private theorem canonicalObstruction_spin (q r : Quat) (hq : Quaternion.normSq q = 1)
    (hr : Quaternion.normSq r = 1) :
    canonicalObstruction (weight (complexOrthogonal (orthogonalSpin q r false hq hr))) =
      spinObstruction (coords q) (coords r) := by
  let P := orthogonalSpin q r false hq hr
  change canonicalObstruction (weight (complexOrthogonal P)) = _
  rw [canonicalObstruction_eq_blocks]
  simp (disch := decide) only [realPairMass, realSingletonMass]
  change -((∑ i, (spin q r false i i)^2) + (minor (spin q r false) 0 1 0 2)^2 +
    (minor (spin q r false) 0 1 1 3)^2 - (minor (spin q r false) 0 2 0 1)^2 -
    (minor (spin q r false) 0 2 2 3)^2)/4 = _
  rw [show (∑ i, (spin q r false i i)^2) + (minor (spin q r false) 0 1 0 2)^2 +
      (minor (spin q r false) 0 1 1 3)^2 - (minor (spin q r false) 0 2 0 1)^2 -
      (minor (spin q r false) 0 2 2 3)^2 =
      (∑ i, (spin q r false i i)^2) + crossSquares (spin q r false) by unfold crossSquares; ring,
    spin_diag_sq, spin_cross_sq, hq, hr]
  unfold spinObstruction
  ring

theorem orthogonal_dcf (O : Orthogonal4) :
    let w := weight (complexOrthogonal O)
    canonicalObstruction w ≤ Real.sqrt (ordinaryCost w 0) *
      (Real.sqrt (ordinaryCost w 3) + Real.sqrt (ordinaryCost w 9)) := by
  dsimp only
  obtain ⟨q, r, hq, hr, hweight⟩ := exists_proper_spin_law O
  rw [hweight, canonicalObstruction_spin]
  let P := orthogonalSpin q r false hq hr
  change spinObstruction (coords q) (coords r) ≤
    Real.sqrt (blockMass (weight (complexOrthogonal P)) {0,1} {0,1}) *
      (Real.sqrt (blockMass (weight (complexOrthogonal P)) {0} {0}) +
        Real.sqrt (blockMass (weight (complexOrthogonal P)) {0,2} {0,3}))
  rw [realPairMass P 0 1 0 1 (by decide) (by decide), realSingletonMass,
    realPairMass P 0 2 0 3 (by decide) (by decide)]
  change _ ≤ Real.sqrt ((minor (spin q r false) 0 1 0 1)^2) *
    (Real.sqrt ((spin q r false 0 0)^2) + Real.sqrt ((minor (spin q r false) 0 2 0 3)^2))
  rw [spin_principal_eq q r hq hr, spin_singleton_eq, spin_crossed_eq q r hq hr]
  simp only [Real.sqrt_sq_eq_abs, abs_neg]
  exact spin_dcf (coords q) (coords r) (by rw [squaredNorm_coords, squaredNorm_coords, hq, hr])

theorem canonicalObstruction_mix (w v z : Perm → ℝ) (a : ℝ)
    (hm : ∀ I J, blockMass w I J = a * blockMass v I J + (1-a) * blockMass z I J) :
    canonicalObstruction w = a * canonicalObstruction v + (1-a) * canonicalObstruction z := by
  simp only [canonicalObstruction_eq_blocks, hm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem sqrt_mul_mix (a b x y u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    a * (Real.sqrt x * Real.sqrt y) + b * (Real.sqrt u * Real.sqrt v) ≤
      Real.sqrt (a*x+b*u) * Real.sqrt (a*y+b*v) := by
  have hp : 0 ≤ a*x+b*u := by positivity
  have hq : 0 ≤ a*y+b*v := by positivity
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hq]
  let X := Real.sqrt x
  let Y := Real.sqrt y
  let U := Real.sqrt u
  let V := Real.sqrt v
  change (a*(X*Y)+b*(U*V))^2 ≤ (a*x+b*u)*(a*y+b*v)
  rw [← Real.sq_sqrt hx, ← Real.sq_sqrt hy, ← Real.sq_sqrt hu, ← Real.sq_sqrt hv]
  exact (by nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (X*V-U*Y))])

theorem unitary_dcf (U : Unitary4) :
    let w := weight U
    canonicalObstruction w ≤ Real.sqrt (ordinaryCost w 0) *
      (Real.sqrt (ordinaryCost w 3) + Real.sqrt (ordinaryCost w 9)) := by
  dsimp only
  obtain ⟨P, Q, a, ha, hm⟩ := exists_two_real_block_laws (n := Fin 4) (by decide) U
  let v := weight (complexOrthogonal P)
  let z := weight (complexOrthogonal Q)
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ha.2
  have hroot (i : Fin 13) :
      a * (Real.sqrt (ordinaryCost v 0) * Real.sqrt (ordinaryCost v i)) +
      (1-a) * (Real.sqrt (ordinaryCost z 0) * Real.sqrt (ordinaryCost z i)) ≤
      Real.sqrt (ordinaryCost (weight U) 0) * Real.sqrt (ordinaryCost (weight U) i) := by
    have hm' (j : Fin 13) : ordinaryCost (weight U) j = a * ordinaryCost v j + (1-a) * ordinaryCost z j :=
      hm _ _
    rw [hm' 0, hm' i]
    exact sqrt_mul_mix a (1-a) _ _ _ _ ha.1 hb
      (BlockGapCoordinates.ordinaryCost_nonneg (complexOrthogonal P) 0)
      (BlockGapCoordinates.ordinaryCost_nonneg (complexOrthogonal P) i)
      (BlockGapCoordinates.ordinaryCost_nonneg (complexOrthogonal Q) 0)
      (BlockGapCoordinates.ordinaryCost_nonneg (complexOrthogonal Q) i)
  have hv := mul_le_mul_of_nonneg_left (orthogonal_dcf P) ha.1
  have hz := mul_le_mul_of_nonneg_left (orthogonal_dcf Q) hb
  rw [canonicalObstruction_mix (weight U) v z a hm]
  change a*canonicalObstruction v+(1-a)*canonicalObstruction z ≤ _
  nlinarith only [hv, hz, hroot 3, hroot 9]

theorem unitary_dcf_reciprocal (U : Unitary4) (a y f : ℝ) (ha : 0 ≤ a) (hy : 0 < y) (hf : 0 < f)
    (hcost : a*ordinaryCost (weight U) 0 + y*ordinaryCost (weight U) 3 + f*ordinaryCost (weight U) 9 <
      2*canonicalObstruction (weight U)) : a < 1/y+1/f := by
  have h0 := BlockGapCoordinates.ordinaryCost_nonneg U 0
  have h3 := BlockGapCoordinates.ordinaryCost_nonneg U 3
  have h9 := BlockGapCoordinates.ordinaryCost_nonneg U 9
  have hτ : 0 < canonicalObstruction (weight U) := by
    linarith only [hcost, mul_nonneg ha h0, mul_nonneg hy.le h3, mul_nonneg hf.le h9]
  have hroot := unitary_dcf U
  dsimp only at hroot
  have hA : 0 < Real.sqrt (ordinaryCost (weight U) 0) := by
    by_contra! hA
    have hz := le_antisymm hA (Real.sqrt_nonneg _)
    rw [hz, zero_mul] at hroot
    exact (not_lt_of_ge hroot) hτ
  exact SpectralOrbit.reciprocal_mixed_budget hτ hA (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    ha hy hf hroot (by simpa only [Real.sq_sqrt h0, Real.sq_sqrt h3, Real.sq_sqrt h9] using hcost)

private theorem blockMass_relabel (U : Unitary4) (row col : Perm) (I J : Finset (Fin 4)) :
    blockMass (weight (BlockGapRelabel.relabelUnitary row col U)) I J =
      blockMass (weight U) (I.image row) (J.image col) := by
  let e := BlockGapRelabel.relabelPerm row col
  have himage (σ : Perm) : (I.image row).image (e σ) = (I.image σ).image col := by
    rw [Finset.image_image, Finset.image_image]
    congr 1
    funext i
    simp [e, BlockGapRelabel.relabelPerm]
  have htest (σ : Perm) : (I.image row).image (e σ) = J.image col ↔ I.image σ = J := by
    rw [himage]
    exact (Finset.image_injective col.injective).eq_iff
  unfold blockMass
  rw [← Equiv.sum_comp e (fun σ => if (I.image row).image σ = J.image col then weight U σ else 0)]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [htest, BlockGapRelabel.weight_relabel]
  rfl

private def exchange : Perm := Equiv.swap (1 : Fin 4) 2

private theorem canonicalObstruction_eq_swapped (U : Unitary4) : canonicalObstruction (weight U) =
    SpectralOrbit.obstruction (weight (BlockGapRelabel.relabelUnitary exchange exchange U)) := by
  let V := BlockGapRelabel.relabelUnitary exchange exchange U
  let f : Fin 24 → ℝ := fun p => (SpectralOrbit.exceptional (RelaxedOrders.permutation p) : ℝ)
  let e := BlockGapRelabel.relabelIndex exchange exchange
  have he (p : Fin 24) : RelaxedOrders.permutation (e p) =
      exchange * RelaxedOrders.permutation p * exchange := by
    rw [show e = BlockGapRelabel.relabelIndex exchange exchange from rfl, BlockGapRelabel.permutation_relabelIndex]
    change exchange * RelaxedOrders.permutation p * exchange⁻¹ = _
    simp only [exchange, Equiv.swap_inv]
  have hf : f = exceptional ∘ e := by
    funext p
    have h := BlockGapCoordinates.exceptionalInt_eq_conjugate (e p)
    rw [he] at h
    have hswap : Equiv.swap (1 : Fin 4) 2 *
        (exchange * RelaxedOrders.permutation p * exchange) * Equiv.swap (1 : Fin 4) 2 =
      RelaxedOrders.permutation p := by
      ext j
      simp [exchange, Equiv.Perm.mul_apply]
    rw [hswap] at h
    change (SpectralOrbit.exceptional (RelaxedOrders.permutation p) : ℝ) =
      (BlockGapCoordinates.exceptionalInt (e p) : ℝ)
    exact_mod_cast h.symm
  have hs : expectation (weight V) f =
      ∑ σ : Perm, (SpectralOrbit.exceptional σ : ℝ) * weight V σ :=
    Equiv.sum_comp BlockGapRelabel.permutationEquiv
      (fun σ => (SpectralOrbit.exceptional σ : ℝ) * weight V σ)
  change canonicalObstruction (weight U) = SpectralOrbit.obstruction (weight V)
  rw [canonicalObstruction, SpectralOrbit.obstruction_eq_exceptional, ← hs, hf]
  rw [show V = BlockGapRelabel.relabelUnitary exchange exchange U from rfl,
    show e = BlockGapRelabel.relabelIndex exchange exchange from rfl, BlockGapRelabel.expectation_relabel]

theorem unitary_principal_product (U : Unitary4) (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hτ : 0 ≤ canonicalObstruction (weight U)) :
    canonicalObstruction (weight U)^2 ≤ SpectralOrbit.principal (weight U) i *
      SpectralOrbit.principal (weight U) j := by
  let V := BlockGapRelabel.relabelUnitary exchange exchange U
  have hzero : exchange 0 = 0 := by decide
  have hne (k : Fin 4) (hk : k ≠ 0) : exchange k ≠ 0 :=
    fun h => hk (exchange.injective (h.trans hzero.symm))
  have hdist : exchange i ≠ exchange j := fun h => hij (exchange.injective h)
  have hinv (k : Fin 4) : exchange (exchange k) = k := by simp [exchange]
  have hprincipal (k : Fin 4) : SpectralOrbit.principal (weight V) (exchange k) =
      SpectralOrbit.principal (weight U) k := by
    change blockMass (weight V) {0, exchange k} {0, exchange k} = _
    rw [show V = BlockGapRelabel.relabelUnitary exchange exchange U from rfl, blockMass_relabel]
    simp only [SpectralOrbit.principal, Finset.image_insert, Finset.image_singleton, hzero, hinv]
  have h := SpectralOrbit.obstruction_le_principal_of_indices V (exchange i) (exchange j)
    (hne i hi) (hne j hj) hdist
  rw [hprincipal i, hprincipal j, ← canonicalObstruction_eq_swapped U] at h
  have hp := mul_nonneg (SpectralOrbit.principal_nonnegative U i hi) (SpectralOrbit.principal_nonnegative U j hj)
  exact ((sq_le_sq₀ hτ (Real.sqrt_nonneg _)).mpr h).trans_eq (Real.sq_sqrt hp)

private theorem spin_other_singleton_eq (q r : Quat) : spin q r false 1 1 =
    (coords q 0)*(coords r 0)+(coords q 1)*(coords r 1)-
      (coords q 2)*(coords r 2)-(coords q 3)*(coords r 3) := by
  simp [spin_eq_entries, spinEntries, coords]

private theorem spin_other_crossed_eq (q r : Quat) (hq : Quaternion.normSq q = 1)
    (hr : Quaternion.normSq r = 1) : minor (spin q r false) 0 2 1 2 =
    -((coords q 0)*(coords q 1)-(coords q 2)*(coords q 3)-
      ((coords r 0)*(coords r 1)-(coords r 2)*(coords r 3))) := by
  have h : minor (spin q r false) 0 2 1 2 =
      (-q.re*q.imI+q.imJ*q.imK)*Quaternion.normSq r +
      (r.re*r.imI-r.imJ*r.imK)*Quaternion.normSq q := by
    simp [spin_eq_entries, spinEntries, minor, Quaternion.normSq_def']
    ring
  rw [h, hq, hr]
  simp [coords]
  ring

theorem exists_orthogonal_spin_costs (O : Orthogonal4) :
    let w := weight (complexOrthogonal O)
    ∃ q r : Vec, (∑ i, (q i)^2) = 1 ∧ (∑ i, (r i)^2) = 1 ∧
      canonicalObstruction w = 2*(q 0*q 1*q 2*q 3+r 0*r 1*r 2*r 3) - ∑ i, (q i)^2*(r i)^2 ∧
      ordinaryCost w 0 = ((q 0)^2+(q 1)^2+(r 0)^2+(r 1)^2-1)^2 ∧
      ordinaryCost w 3 = (q 0*r 0+q 1*r 1+q 2*r 2+q 3*r 3)^2 ∧
      ordinaryCost w 4 = (q 0*r 0+q 1*r 1-q 2*r 2-q 3*r 3)^2 ∧
      ordinaryCost w 9 = (q 0*q 1+r 0*r 1-q 2*q 3-r 2*r 3)^2 ∧
      ordinaryCost w 10 = (q 0*q 1-q 2*q 3-(r 0*r 1-r 2*r 3))^2 := by
  dsimp only
  obtain ⟨q, r, hq, hr, hweight⟩ := exists_proper_spin_law O
  let P := orthogonalSpin q r false hq hr
  rw [show weight (complexOrthogonal O) = weight (complexOrthogonal P) from hweight]
  have hq' : (∑ i, (coords q i)^2) = 1 := by
    simpa [Fin.sum_univ_four, squaredNorm] using (squaredNorm_coords q).trans hq
  have hr' : (∑ i, (coords r i)^2) = 1 := by
    simpa [Fin.sum_univ_four, squaredNorm] using (squaredNorm_coords r).trans hr
  refine ⟨coords q, coords r, hq', hr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact canonicalObstruction_spin q r hq hr
  · change blockMass (weight (complexOrthogonal P)) {0,1} {0,1} = _
    rw [realPairMass P 0 1 0 1 (by decide) (by decide)]
    change (minor (spin q r false) 0 1 0 1)^2 = _
    rw [spin_principal_eq q r hq hr]
    congr 1
    rw [Fin.sum_univ_four] at hq' hr'
    unfold spinPrincipal
    linarith only [hq', hr']
  · change blockMass (weight (complexOrthogonal P)) {0} {0} = _
    rw [realSingletonMass]
    change (spin q r false 0 0)^2 = _
    simp only [spin_singleton_eq, spinSingleton]
  · change blockMass (weight (complexOrthogonal P)) {1} {1} = _
    rw [realSingletonMass]
    change (spin q r false 1 1)^2 = _
    rw [spin_other_singleton_eq]
  · change blockMass (weight (complexOrthogonal P)) {0,2} {0,3} = _
    rw [realPairMass P 0 2 0 3 (by decide) (by decide)]
    change (minor (spin q r false) 0 2 0 3)^2 = _
    simp only [spin_crossed_eq q r hq hr, neg_sq, spinCrossed]
  · change blockMass (weight (complexOrthogonal P)) {0,2} {1,2} = _
    rw [realPairMass P 0 2 1 2 (by decide) (by decide)]
    change (minor (spin q r false) 0 2 1 2)^2 = _
    rw [spin_other_crossed_eq q r hq hr, neg_sq]

end

end OMA.MDO4.CanonicalMatrixBudget

namespace OMA.MDO4.SectionBudget

open scoped BigOperators Matrix

open BlockGapCoordinates (exceptional ordinary ordinaryCost expectation)

open BlockGapRelabel (Mat rankTwoGap)

open BudgetSymmetry (BudgetOn)

open SevenContactTarget (positiveSupport)

open SpectralCubic (coordinates products ones)

open SpectralMatching (basisIndex)

open SpectralOrbit (Unitary4)

noncomputable section

def evaluate {s : ℕ} (x : Fin s → ℝ) : MvPolynomial (Fin s) ℤ →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x

end

end OMA.MDO4.SectionBudget

namespace OMA.MDO4.SectionSupportTable

open scoped BigOperators

open BudgetSymmetry (BudgetOn)

open ContactOrbitData (axis)

open SectionPolynomial (Term)

def positiveCoefficients {s : ℕ} : List (Term s) → Bool
  | [] => false
  | t :: l => decide (0 < t.coefficient) &&
      (decide (∀ i : Fin s, t.powers i = 0) && l.all (fun u => decide (0 ≤ u.coefficient)))

theorem positive_of_coefficients {s : ℕ} (l : List (Term s)) (h : positiveCoefficients l = true)
    (u : Fin s → ℝ) (hu : ∀ i, 0 ≤ u i) : 0 < SectionBudget.evaluate u (SectionPolynomial.polynomial l) := by
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  cases l with
  | nil => simp [positiveCoefficients] at h
  | cons t l =>
    have hh : 0 < t.coefficient ∧ (∀ i, t.powers i = 0) ∧ ∀ w ∈ l, 0 ≤ w.coefficient := by
      simpa [positiveCoefficients, List.all_eq_true] using h
    exact SectionPolynomial.value_pos_of_constant u hu t l hh.1 hh.2.1 hh.2.2

def activeSet {s : ℕ} (axes : Fin s ↪ Fin 13) : Finset (Fin 13) := Finset.univ.map axes

end OMA.MDO4.SectionSupportTable

namespace OMA.MDO4.FiveChamberCertificate

open scoped BigOperators

open SectionExpression (Expr)

open SectionPolynomial (Term value value_nonneg)

open SectionSupportTable (positiveCoefficients positive_of_coefficients)

variable {s n : ℕ}

def constant (c : ℤ) : Expr s := .table [⟨c, fun _ => 0⟩]

def coordinate (i : Fin s) : Expr s := .table [⟨1, fun j => if j = i then 1 else 0⟩]

def sub (a b : Expr s) : Expr s := .add a (.neg b)

def scale (a : ℤ) (p : Expr s) : Expr s := .mul (constant a) p

@[simp] theorem constant_value {R : Type*} [CommRing R] (x : Fin s → R) (c : ℤ) :
    (constant c : Expr s).value x = (c : R) := by simp [constant, Expr.value, value]

@[simp] theorem coordinate_value {R : Type*} [CommRing R] (x : Fin s → R) (i : Fin s) :
    (coordinate i).value x = x i := by
  simp [coordinate, Expr.value, value]

@[simp] theorem sub_value {R : Type*} [CommRing R] (a b : Expr s) (x : Fin s → R) :
    (sub a b).value x = a.value x-b.value x := by simp [sub, Expr.value, sub_eq_add_neg]

@[simp] theorem scale_value {R : Type*} [CommRing R] (a : ℤ) (p : Expr s) (x : Fin s → R) :
    (scale a p).value x = (a : R)*p.value x := by simp [scale, Expr.value]

end OMA.MDO4.FiveChamberCertificate

namespace OMA.MDO4.CompactChamberCertificate

open scoped BigOperators

open SectionExpression (Expr)

open FiveChamberCertificate (constant constant_value sub sub_value)

variable {s n : ℕ}

private def sumExpr (l : List (Expr s)) : Expr s := l.foldr Expr.add (constant 0)

private theorem sumExpr_value {R : Type*} [CommRing R] (l : List (Expr s)) (x : Fin s → R) :
    (sumExpr l).value x = (l.map (fun f => f.value x)).sum := by
  induction l with
  | nil => simp [sumExpr]
  | cons f l ih =>
    change f.value x + (sumExpr l).value x = _
    simp only [ih, List.map_cons, List.sum_cons]

def weightedSum (coeff generator : Fin n → Expr s) : Expr s :=
  sumExpr (List.ofFn (fun i => Expr.mul (coeff i) (generator i)))

theorem weightedSum_value {R : Type*} [CommRing R] (coeff generator : Fin n → Expr s) (x : Fin s → R) :
    (weightedSum coeff generator).value x = ∑ i, (coeff i).value x * (generator i).value x := by
  simp only [weightedSum, sumExpr_value, List.map_ofFn, Function.comp_def, Expr.value, List.sum_ofFn]

def remainder (factor multiplier : Expr s) (coeff generator : Fin n → Expr s) (anchor : ℤ) : Expr s :=
  sub (.mul multiplier factor) (.add (constant anchor) (weightedSum coeff generator))

theorem remainder_value {R : Type*} [CommRing R] (factor multiplier : Expr s)
    (coeff generator : Fin n → Expr s) (anchor : ℤ) (x : Fin s → R) :
    (remainder factor multiplier coeff generator anchor).value x =
      multiplier.value x * factor.value x -
        ((anchor : R) + ∑ i, (coeff i).value x * (generator i).value x) := by
  simp only [remainder, sub_value, Expr.value, constant_value, weightedSum_value]

theorem factor_pos_of_remainder (factor multiplier : Expr s) (coeff generator : Fin n → Expr s)
    (anchor : ℤ) (x : Fin s → ℝ) (hm : 0 < multiplier.value x)
    (hc : ∀ i, 0 ≤ (coeff i).value x) (hg : ∀ i, 0 ≤ (generator i).value x)
    (ha : 0 ≤ anchor) (hs : 0 < anchor ∨ ∃ i, 0 < (coeff i).value x ∧ 0 < (generator i).value x)
    (hr : 0 ≤ (remainder factor multiplier coeff generator anchor).value x) :
    0 < factor.value x := by
  have hnonneg (i : Fin n) : 0 ≤ (coeff i).value x * (generator i).value x :=
    mul_nonneg (hc i) (hg i)
  have ha' : 0 ≤ (anchor : ℝ) := by exact_mod_cast ha
  have hp : 0 < (anchor : ℝ) + ∑ i, (coeff i).value x * (generator i).value x := by
    rcases hs with hs | ⟨i,hi,hsi⟩
    · exact add_pos_of_pos_of_nonneg (by exact_mod_cast hs) (Finset.sum_nonneg (fun i _ => hnonneg i))
    · exact add_pos_of_nonneg_of_pos ha' (Finset.sum_pos' (fun i _ => hnonneg i)
        ⟨i, Finset.mem_univ i, mul_pos hi hsi⟩)
  rw [remainder_value] at hr
  exact (mul_pos_iff_of_pos_left hm).mp (hp.trans_le (sub_nonneg.mp hr))

theorem factor_pos (degree : Fin s → ℕ) (bits : ℕ) (factor multiplier : Expr s)
    (coeff generator : Fin n → Expr s) (anchor : ℤ)
    (hcheck : SectionExpression.checkNonnegativeAt degree bits
      (remainder factor multiplier coeff generator anchor) = true)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) (hm : 0 < multiplier.value x)
    (hc : ∀ i, 0 ≤ (coeff i).value x) (hg : ∀ i, 0 ≤ (generator i).value x)
    (ha : 0 ≤ anchor) (hs : 0 < anchor ∨ ∃ i, 0 < (coeff i).value x ∧ 0 < (generator i).value x) :
    0 < factor.value x :=
  factor_pos_of_remainder factor multiplier coeff generator anchor x hm hc hg ha hs
    (SectionExpression.nonneg_of_checkNonnegativeAt degree bits _ hcheck x hx)

end OMA.MDO4.CompactChamberCertificate

namespace OMA.MDO4.CompactChamberTable

open SectionExpression (Expr)

open SectionPolynomial (Term value value_nonneg)

open SectionSupportTable (positiveCoefficients positive_of_coefficients)

variable {s n : ℕ}

def constTable (a : ℤ) : List (Term s) := [⟨a, fun _ => 0⟩]

structure Certificate (s n : ℕ) where
  sectionTable : List (Term s)
  multiplier : List (Term s)
  weights : Fin n → List (Term s)
  commonFactors : List (List (Term s))
  anchor : ℤ
  degrees : Fin s → ℕ
  bits : ℕ

private def weightedFactors (weight : List (Term s)) (factors : List (List (Term s))) : Expr s :=
  factors.foldr (fun f rest => .mul (.table f) rest) (.table weight)

private theorem weightedFactors_value (weight : List (Term s)) (factors : List (List (Term s)))
    (x : Fin s → ℝ) : (weightedFactors weight factors).value x =
      (factors.map (value x)).prod * value x weight := by
  induction factors with
  | nil => simp [weightedFactors, Expr.value]
  | cons f factors ih =>
    change value x f * (weightedFactors weight factors).value x = _
    rw [ih, List.map_cons, List.prod_cons, mul_assoc]

private def checkedRemainder (p : Expr s) (g : Fin n → Expr s) (c : Certificate s n) : Bool :=
  SectionExpression.checkNonnegativeAt c.degrees c.bits
    (CompactChamberCertificate.remainder p (.table c.multiplier)
      (fun i => weightedFactors (c.weights i) c.commonFactors) g c.anchor)

def checkExpression (p : Expr s) (g : Fin n → Expr s) (strict : Fin n → Bool) (c : Certificate s n) : Bool :=
  positiveCoefficients c.multiplier &&
    (c.commonFactors.all positiveCoefficients &&
      (decide (∀ i, (c.weights i).all (fun t => decide (0 ≤ t.coefficient)) = true) &&
        (decide (0 ≤ c.anchor) &&
          ((decide (0 < c.anchor) || decide (∃ i, strict i = true ∧ positiveCoefficients (c.weights i) = true)) &&
            checkedRemainder p g c))))

def check (g : Fin n → Expr s) (strict : Fin n → Bool) (c : Certificate s n) : Bool :=
  checkExpression (.table c.sectionTable) g strict c

private theorem value_pos (l : List (Term s)) (h : positiveCoefficients l = true)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 < value x l := by
  simpa only [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] using
    positive_of_coefficients l h x hx

theorem expression_pos (p : Expr s) (g : Fin n → Expr s) (strict : Fin n → Bool) (c : Certificate s n)
    (h : checkExpression p g strict c = true) (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ i, 0 ≤ (g i).value x) (hs : ∀ i, strict i = true → 0 < (g i).value x) :
    0 < p.value x := by
  simp only [checkExpression, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hm, hf, hw, ha, hstrict, hr⟩ := h
  have hp : 0 < (c.commonFactors.map (value x)).prod := by
    apply List.prod_pos
    intro v hv
    obtain ⟨f, hmem, rfl⟩ := List.mem_map.mp hv
    exact value_pos f (List.all_eq_true.mp hf f hmem) x hx
  refine CompactChamberCertificate.factor_pos c.degrees c.bits p
    (.table c.multiplier) (fun i => weightedFactors (c.weights i) c.commonFactors) g c.anchor
    hr x hx (value_pos _ hm x hx) ?_ hg ha ?_
  · intro i
    rw [weightedFactors_value]
    exact mul_nonneg hp.le (value_nonneg x hx _ (by
      simpa only [List.all_eq_true, decide_eq_true_eq] using hw i))
  · rcases hstrict with h | ⟨i, hstrict, hweight⟩
    · exact Or.inl h
    · refine Or.inr ⟨i, ?_, hs i hstrict⟩
      rw [weightedFactors_value]
      exact mul_pos hp (value_pos _ hweight x hx)

theorem section_pos (g : Fin n → Expr s) (strict : Fin n → Bool) (c : Certificate s n)
    (h : check g strict c = true) (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ i, 0 ≤ (g i).value x) (hs : ∀ i, strict i = true → 0 < (g i).value x) :
    0 < value x c.sectionTable :=
  expression_pos (.table c.sectionTable) g strict c h x hx hg hs

end OMA.MDO4.CompactChamberTable

namespace OMA.MDO4.CanonicalCrossedBudget

open scoped BigOperators

open SpectralOrbit (Unitary4 Orthogonal4)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg)

open CanonicalMatrixBudget (canonicalObstruction exists_orthogonal_spin_costs)

private theorem ordered_root_product {m n p x y : ℝ} (hp : 0 ≤ p) (hpn : p ≤ n) (hnm : n ≤ m)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxm : m^2-p^2 ≤ x^2) (hyn : n^2-p^2 ≤ y^2) :
    (m+p)*(n-p) ≤ x*y := by
  apply le_of_sq_le_sq _ (mul_nonneg hx hy)
  have hprod : ((m+p)*(n-p))^2 ≤ (m^2-p^2)*(n^2-p^2) := by
    have h₁ : 0 ≤ (m+p)*(n-p) := mul_nonneg (add_nonneg ((hp.trans hpn).trans hnm) hp) (sub_nonneg.mpr hpn)
    have h₂ := mul_nonneg h₁ (mul_nonneg hp (sub_nonneg.mpr hnm))
    nlinarith only [h₂]
  have hxy : (m^2-p^2)*(n^2-p^2) ≤ (x*y)^2 := by
    simpa only [mul_pow] using mul_le_mul hxm hyn
      (sub_nonneg.mpr ((sq_le_sq₀ hp (hp.trans hpn)).mpr hpn)) (sq_nonneg x)
  exact hprod.trans hxy

private theorem root_product {m n p x y : ℝ} (hp : 0 ≤ p) (hpm : p ≤ m) (hpn : p ≤ n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxm : m^2-p^2 ≤ x^2) (hyn : n^2-p^2 ≤ y^2) :
    (max m n+p)*(min m n-p) ≤ x*y := by
  rcases le_total n m with h | h
  · simpa only [max_eq_left h, min_eq_right h] using ordered_root_product hp hpn h hx hy hxm hyn
  · simpa only [max_eq_right h, min_eq_left h, mul_comm y x] using
      ordered_root_product hp hpm h hy hx hyn hxm

private theorem abs_sq_sum (x y : ℝ) : x^2+y^2+|x^2-y^2| = 2*(max |x| |y|)^2 := by
  rcases le_total |x| |y| with h | h
  · have hs := (sq_le_sq₀ (abs_nonneg x) (abs_nonneg y)).mpr h
    rw [sq_abs, sq_abs] at hs
    rw [max_eq_right h, sq_abs, abs_of_nonpos (sub_nonpos.mpr hs)]
    ring
  · have hs := (sq_le_sq₀ (abs_nonneg y) (abs_nonneg x)).mpr h
    rw [sq_abs, sq_abs] at hs
    rw [max_eq_left h, sq_abs, abs_of_nonneg (sub_nonneg.mpr hs)]
    ring

private theorem abs_sum_times_abs_diff (x y : ℝ) : |x+y| * |x-y| = |x^2-y^2| := by
  rw [← abs_mul]
  congr 1
  ring

private theorem abs_sum_add_abs_diff (x y : ℝ) : |x+y| + |x-y| = 2*max |x| |y| := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  nlinarith only [sq_abs (x+y), sq_abs (x-y), abs_sum_times_abs_diff x y, abs_sq_sum x y]

private theorem pair_product_sign {a b t u : ℝ} (h₁ : t^2 ≤ a^2) (h₂ : u^2 ≤ b^2) :
    0 ≤ (a*b+t*u)*(a*b-t*u) := by
  nlinarith only [mul_le_mul h₁ h₂ (sq_nonneg u) (sq_nonneg a)]

private theorem spin_ccf (a b c d t u v w : ℝ)
    (hn : a^2+b^2+c^2+d^2 = t^2+u^2+v^2+w^2) :
    let Y := |a*t+b*u+(c*v+d*w)|
    let Z := |a*t+b*u-(c*v+d*w)|
    let F := |a*b+t*u-(c*d+v*w)|
    2*(2*(a*b*c*d+t*u*v*w)-(a^2*t^2+b^2*u^2+c^2*v^2+d^2*w^2)) ≤
      F^2+2*Y*Z+2*F*(Y+Z) := by
  let P := a*b+t*u
  let Q := c*d+v*w
  let D := a*b-t*u
  let E := c*d-v*w
  let S := a*t+b*u
  let T := c*v+d*w
  let p := max |S| |T|
  let F := |P-Q|
  let m := max |P| |Q|
  let n := min |P| |Q|
  have hp : 0 ≤ p := (abs_nonneg S).trans (le_max_left _ _)
  have hm : 0 ≤ m := (abs_nonneg P).trans (le_max_left _ _)
  have hn' : 0 ≤ n := le_min (abs_nonneg P) (abs_nonneg Q)
  have hnm : n ≤ m := (min_le_left _ _).trans (le_max_left _ _)
  have hdif : m-n ≤ F := by
    change max |P| |Q| - min |P| |Q| ≤ |P-Q|
    rw [max_sub_min_eq_abs']
    exact abs_abs_sub_abs_le_abs_sub _ _
  have hmain : P*Q-(D-E)^2/4 ≤ p*(p+F) := by
    by_cases hpq : 0 < P*Q
    · have hmn : m*n = P*Q := by
        have hm' : m*n = |P| * |Q| := by
          rcases le_total |P| |Q| with h | h
          · simp only [m, n, max_eq_right h, min_eq_left h, mul_comm |Q| |P|]
          · simp only [m, n, max_eq_left h, min_eq_right h]
        rw [hm', ← abs_mul, abs_of_pos hpq]
      by_cases hnp : n ≤ p
      · have hmul := mul_le_mul hnp (show n+(m-n) ≤ p+F by linarith only [hnp, hdif])
          (by linarith only [hm]) hp
        nlinarith only [hmul, hmn, sq_nonneg (D-E)]
      · have hpn : p < n := lt_of_not_ge hnp
        have hSP : |S| < |P| := ((le_max_left _ _).trans_lt hpn).trans_le (min_le_left _ _)
        have hTQ : |T| < |Q| := ((le_max_right _ _).trans_lt hpn).trans_le (min_le_right _ _)
        have hSPsq := (sq_lt_sq₀ (abs_nonneg S) (abs_nonneg P)).mpr hSP
        have hTQsq := (sq_lt_sq₀ (abs_nonneg T) (abs_nonneg Q)).mpr hTQ
        rw [sq_abs, sq_abs] at hSPsq hTQsq
        have h₁ : 0 < (a^2-u^2)*(b^2-t^2) := by
          dsimp only [S, P] at hSPsq
          nlinarith only [hSPsq]
        have h₂ : 0 < (c^2-w^2)*(d^2-v^2) := by
          dsimp only [T, Q] at hTQsq
          nlinarith only [hTQsq]
        have hsign : (P*D)*(Q*E) ≤ 0 := by
          rcases mul_pos_iff.mp h₁ with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
            rcases mul_pos_iff.mp h₂ with ⟨hc,hd⟩ | ⟨hc,hd⟩
          · exfalso
            linarith only [hn, ha, hb, hc, hd]
          · have hp' := pair_product_sign (sub_nonneg.mp ha.le) (sub_nonneg.mp hb.le)
            have hq' := pair_product_sign (sub_nonpos.mp hc.le) (sub_nonpos.mp hd.le)
            have hPD : 0 ≤ P*D := by dsimp only [P,D]; nlinarith only [hp']
            have hQE : Q*E ≤ 0 := by dsimp only [Q,E]; nlinarith only [hq']
            exact mul_nonpos_of_nonneg_of_nonpos hPD hQE
          · have hp' := pair_product_sign (sub_nonpos.mp ha.le) (sub_nonpos.mp hb.le)
            have hq' := pair_product_sign (sub_nonneg.mp hc.le) (sub_nonneg.mp hd.le)
            have hPD : P*D ≤ 0 := by dsimp only [P,D]; nlinarith only [hp']
            have hQE : 0 ≤ Q*E := by dsimp only [Q,E]; nlinarith only [hq']
            exact mul_nonpos_of_nonpos_of_nonneg hPD hQE
          · exfalso
            linarith only [hn, ha, hb, hc, hd]
        have hDE : D*E ≤ 0 := by
          by_contra! hh
          nlinarith only [hsign, mul_pos hpq hh]
        have hde : |D| * |E| ≤ (D-E)^2/4 := by
          rw [← abs_mul, abs_of_nonpos hDE]
          nlinarith only [sq_nonneg (D+E)]
        have hDs : |P|^2-p^2 ≤ |D|^2 := by
          rw [sq_abs, sq_abs]
          have hs := (sq_le_sq₀ (abs_nonneg S) hp).mpr (le_max_left |S| |T|)
          rw [sq_abs] at hs
          dsimp only [P,D,S] at hs ⊢
          nlinarith only [hs, sq_nonneg (a*t-b*u)]
        have hEs : |Q|^2-p^2 ≤ |E|^2 := by
          rw [sq_abs, sq_abs]
          have hs := (sq_le_sq₀ (abs_nonneg T) hp).mpr (le_max_right |S| |T|)
          rw [sq_abs] at hs
          dsimp only [Q,E,T] at hs ⊢
          nlinarith only [hs, sq_nonneg (c*v-d*w)]
        have hprod := (root_product hp (hpn.le.trans (min_le_left _ _)) (hpn.le.trans (min_le_right _ _))
          (abs_nonneg D) (abs_nonneg E) hDs hEs).trans hde
        change (m+p)*(n-p) ≤ _ at hprod
        nlinarith only [hprod, hmn, mul_le_mul_of_nonneg_left hdif hp]
    · have h := mul_nonneg hp (add_nonneg hp (abs_nonneg (P-Q)))
      nlinarith only [le_of_not_gt hpq, h, sq_nonneg (D-E)]
  change 2*(2*(a*b*c*d+t*u*v*w)-(a^2*t^2+b^2*u^2+c^2*v^2+d^2*w^2)) ≤
    F^2+2 * |S+T| * |S-T| + 2*F*(|S+T| + |S-T|)
  have hτ : 2*(2*(a*b*c*d+t*u*v*w)-(a^2*t^2+b^2*u^2+c^2*v^2+d^2*w^2)) =
      (P+Q)^2-(D-E)^2-2*(S^2+T^2) := by
    dsimp only [P,Q,D,E,S,T]
    ring
  have hF : F^2 = (P-Q)^2 := sq_abs (P-Q)
  rw [hτ, hF, abs_sum_add_abs_diff]
  have hprod := abs_sum_times_abs_diff S T
  have hadd := abs_sq_sum S T
  change S^2+T^2+|S^2-T^2| = 2*p^2 at hadd
  change _ ≤ (P-Q)^2 + 2 * |S+T| * |S-T| + 2*F*(2*p)
  nlinarith only [hmain, hprod, hadd]

theorem orthogonal_ccf (O : Orthogonal4) :
    let w := weight (complexOrthogonal O)
    let Y := Real.sqrt (ordinaryCost w 3)
    let Z := Real.sqrt (ordinaryCost w 4)
    let F := Real.sqrt (ordinaryCost w 9)
    2*canonicalObstruction w ≤ ordinaryCost w 9 + 2*Y*Z + 2*F*(Y+Z) := by
  dsimp only
  obtain ⟨q, r, hq, hr, hτ, _, hY, hZ, hF, _⟩ := exists_orthogonal_spin_costs O
  rw [hτ, hY, hZ, hF]
  simp only [Real.sqrt_sq_eq_abs, Fin.sum_univ_four] at hq hr ⊢
  have h := spin_ccf (q 0) (q 1) (q 2) (q 3) (r 0) (r 1) (r 2) (r 3) (hq.trans hr.symm)
  dsimp only at h
  rw [sq_abs] at h
  rw [show q 0*r 0+q 1*r 1+q 2*r 2+q 3*r 3 = q 0*r 0+q 1*r 1+(q 2*r 2+q 3*r 3) by ring,
    show q 0*r 0+q 1*r 1-q 2*r 2-q 3*r 3 = q 0*r 0+q 1*r 1-(q 2*r 2+q 3*r 3) by ring,
    show q 0*q 1+r 0*r 1-q 2*q 3-r 2*r 3 = q 0*q 1+r 0*r 1-(q 2*q 3+r 2*r 3) by ring]
  exact h

theorem unitary_three_block_bound (U : Unitary4) (i j k : Fin 13)
    (h : ∀ O : Orthogonal4,
      let w := weight (complexOrthogonal O)
      2*canonicalObstruction w ≤ ordinaryCost w i +
        2*Real.sqrt (ordinaryCost w i)*(Real.sqrt (ordinaryCost w j)+Real.sqrt (ordinaryCost w k)) +
        2*Real.sqrt (ordinaryCost w j)*Real.sqrt (ordinaryCost w k)) :
    let w := weight U
    2*canonicalObstruction w ≤ ordinaryCost w i +
      2*Real.sqrt (ordinaryCost w i)*(Real.sqrt (ordinaryCost w j)+Real.sqrt (ordinaryCost w k)) +
      2*Real.sqrt (ordinaryCost w j)*Real.sqrt (ordinaryCost w k) := by
  dsimp only
  obtain ⟨P, Q, a, ha, hm⟩ := exists_two_real_block_laws (n := Fin 4) (by decide) U
  let v := weight (complexOrthogonal P)
  let z := weight (complexOrthogonal Q)
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ha.2
  have hm' (s : Fin 13) : ordinaryCost (weight U) s = a*ordinaryCost v s+(1-a)*ordinaryCost z s := hm _ _
  have hroot (s t : Fin 13) :
      a*(Real.sqrt (ordinaryCost v s)*Real.sqrt (ordinaryCost v t)) +
      (1-a)*(Real.sqrt (ordinaryCost z s)*Real.sqrt (ordinaryCost z t)) ≤
      Real.sqrt (ordinaryCost (weight U) s)*Real.sqrt (ordinaryCost (weight U) t) := by
    rw [hm' s, hm' t]
    exact CanonicalMatrixBudget.sqrt_mul_mix a (1-a) _ _ _ _ ha.1 hb
      (ordinaryCost_nonneg (complexOrthogonal P) s) (ordinaryCost_nonneg (complexOrthogonal P) t)
      (ordinaryCost_nonneg (complexOrthogonal Q) s) (ordinaryCost_nonneg (complexOrthogonal Q) t)
  have hv := mul_le_mul_of_nonneg_left (h P) ha.1
  have hz := mul_le_mul_of_nonneg_left (h Q) hb
  rw [CanonicalMatrixBudget.canonicalObstruction_mix (weight U) v z a hm]
  nlinarith only [hv, hz, hm' i, hroot i j, hroot i k, hroot j k]

theorem unitary_ccf (U : Unitary4) :
    let w := weight U
    let Y := Real.sqrt (ordinaryCost w 3)
    let Z := Real.sqrt (ordinaryCost w 4)
    let F := Real.sqrt (ordinaryCost w 9)
    2*canonicalObstruction w ≤ ordinaryCost w 9 + 2*Y*Z + 2*F*(Y+Z) := by
  have h := unitary_three_block_bound U 9 3 4 (fun O => by
    dsimp only
    simpa only [add_right_comm] using orthogonal_ccf O)
  dsimp only at h ⊢
  simpa only [add_right_comm] using h

private theorem group_difference_bound (a b c d P : ℝ) (hn : a^2+b^2+c^2+d^2 = 1)
    (hP : 0 ≤ P) (hf : 2 * |a*b-c*d| ≤ P) (hθ : P < 2*(a^2+b^2)-1) :
    let X := |a^2-b^2|
    let Z := |c^2-d^2|
    0 ≤ X-Z ∧ (2*(a^2+b^2)-1)^2-P^2 ≤ (X-Z)^2 := by
  let X := |a^2-b^2|
  let Z := |c^2-d^2|
  let u := 2*|a*b|
  let v := 2*|c*d|
  let L := a^2+b^2
  let θ := 2*L-1
  let k := u+v
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hL' : 1-L = c^2+d^2 := by dsimp only [L]; linarith only [hn]
  have hrest : 0 ≤ 1-L := by rw [hL']; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hfirst : X^2+u^2 = L^2 := by
    dsimp only [X, u, L]
    rw [sq_abs, mul_pow, sq_abs]
    ring
  have hlast : Z^2+v^2 = (1-L)^2 := by
    rw [hL']
    dsimp only [Z, v]
    rw [sq_abs, mul_pow, sq_abs]
    ring
  have huL := le_of_sq_le_sq (show u^2 ≤ L^2 by linarith only [hfirst, sq_nonneg X]) hL
  have hvL := le_of_sq_le_sq (show v^2 ≤ (1-L)^2 by linarith only [hlast, sq_nonneg Z]) hrest
  have hk : k ≤ 1 := by dsimp only [k]; linarith only [huL, hvL]
  have hk0 : 0 ≤ k := add_nonneg hu hv
  have hgap : u-v ≤ P := by
    dsimp only [u, v]
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub (a*b) (c*d)) (by norm_num)).trans hf
  have hlower : θ-k*P ≤ X^2-Z^2 := by
    have h := mul_le_mul_of_nonneg_left hgap hk0
    dsimp only [θ, k] at h ⊢
    nlinarith only [h, hfirst, hlast]
  have hθ' : P < θ := hθ
  have hpos : 0 < θ-k*P := by
    nlinarith only [hθ', mul_le_mul_of_nonneg_right hk hP]
  have hx : 0 ≤ X := abs_nonneg _
  have hz : 0 ≤ Z := abs_nonneg _
  have hXZ : Z < X := (sq_lt_sq₀ hz hx).mp (by linarith only [hlower, hpos])
  have hsum : 0 < X+Z := add_pos_of_pos_of_nonneg (hz.trans_lt hXZ) hz
  have hdot : X*Z+u*v ≤ L*(1-L) := by
    apply le_of_sq_le_sq _ (mul_nonneg hL hrest)
    have hprod : (X^2+u^2)*(Z^2+v^2) = L^2*(1-L)^2 := by rw [hfirst, hlast]
    nlinarith only [hprod, sq_nonneg (X*v-Z*u)]
  have hcircle : (X+Z)^2 ≤ 1-k^2 := by
    dsimp only [k]
    nlinarith only [hfirst, hlast, hdot]
  have hbase : 0 ≤ θ^2-P^2 := by
    have hs := (sq_lt_sq₀ hP (hP.trans hθ'.le)).mpr hθ'
    linarith only [hs]
  have hchain : (θ^2-P^2)*(X+Z)^2 ≤ (X-Z)^2*(X+Z)^2 := by
    calc
      _ ≤ (θ^2-P^2)*(1-k^2) := mul_le_mul_of_nonneg_left hcircle hbase
      _ ≤ (θ-k*P)^2 := by nlinarith only [sq_nonneg (θ*k-P)]
      _ ≤ (X^2-Z^2)^2 := (sq_le_sq₀ hpos.le (hpos.le.trans hlower)).mpr hlower
      _ = _ := by ring
  exact ⟨sub_nonneg.mpr hXZ.le, (mul_le_mul_iff_left₀ (sq_pos_of_pos hsum)).mp hchain⟩

private theorem spin_dff_ordered (a b c d t u v w : ℝ)
    (hq : a^2+b^2+c^2+d^2 = 1) (hr : t^2+u^2+v^2+w^2 = 1) (hLR : t^2+u^2 ≤ a^2+b^2) :
    let A := |(a^2+b^2)+(t^2+u^2)-1|
    let F := |(a*b-c*d)+(t*u-v*w)|
    let G := |(a*b-c*d)-(t*u-v*w)|
    2*(2*(a*b*c*d+t*u*v*w)-(a^2*t^2+b^2*u^2+c^2*v^2+d^2*w^2)) ≤ A^2+2*A*(F+G)+2*F*G := by
  let L := a^2+b^2
  let R := t^2+u^2
  let f := a*b-c*d
  let g := t*u-v*w
  let A := |L+R-1|
  let F := |f+g|
  let G := |f-g|
  let P := F+G
  let X := |a^2-b^2|
  let Y := |t^2-u^2|
  let Z := |c^2-d^2|
  let W := |v^2-w^2|
  let H := a^2*t^2+b^2*u^2+c^2*v^2+d^2*w^2
  let K := a^2*b^2+c^2*d^2+t^2*u^2+v^2*w^2
  let τ := 2*(a*b*c*d+t*u*v*w)-H
  have hLrest : 1-L = c^2+d^2 := by dsimp only [L]; linarith only [hq]
  have hRrest : 1-R = v^2+w^2 := by dsimp only [R]; linarith only [hr]
  have hxy : -(X*Y) ≤ (a^2-b^2)*(t^2-u^2) := by
    dsimp only [X,Y]
    rw [← abs_mul]
    exact neg_abs_le _
  have hzw : -(Z*W) ≤ (c^2-d^2)*(v^2-w^2) := by
    dsimp only [Z,W]
    rw [← abs_mul]
    exact neg_abs_le _
  have hwithin : L*R+(1-L)*(1-R)-X*Y-Z*W ≤ 2*H := by
    rw [hLrest, hRrest]
    dsimp only [L,R,H]
    nlinarith only [hxy, hzw]
  have hK : 4*K = L^2-X^2+(1-L)^2-Z^2+R^2-Y^2+(1-R)^2-W^2 := by
    rw [hLrest, hRrest]
    dsimp only [K,L,R,X,Y,Z,W]
    simp only [sq_abs]
    ring
  have hτ : τ+f^2+g^2 = K-H := by dsimp only [τ,f,g,K]; ring
  have hcoarse : 2*(τ+f^2+g^2) ≤ (L-R)^2 := by
    nlinarith only [hτ, hK, hwithin, sq_nonneg (X-Y), sq_nonneg (Z-W)]
  have hP : 0 ≤ P := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hA : 0 ≤ A := abs_nonneg _
  have hfinal : 2*(τ+f^2+g^2) ≤ (A+P)^2 := by
    by_cases hgap : L-R ≤ A+P
    · exact hcoarse.trans ((sq_le_sq₀ (sub_nonneg.mpr hLR) (add_nonneg hA hP)).mpr hgap)
    · let θ := 2*L-1
      let φ := 1-2*R
      have hgap' := lt_of_not_ge hgap
      have hθ : P < θ := by
        have h := neg_le_abs (L+R-1)
        change -(L+R-1) ≤ A at h
        dsimp only [θ]
        linarith only [hgap', h]
      have hφ : P < φ := by
        have h := le_abs_self (L+R-1)
        change L+R-1 ≤ A at h
        dsimp only [φ]
        linarith only [hgap', h]
      have hPform : P = 2*max |f| |g| := abs_sum_add_abs_diff f g
      have hf : 2*|f| ≤ P := by rw [hPform]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
      have hg : 2*|g| ≤ P := by rw [hPform]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
      have hXZ : 0 ≤ X-Z ∧ θ^2-P^2 ≤ (X-Z)^2 := group_difference_bound a b c d P hq hP hf hθ
      have hWY : 0 ≤ W-Y ∧ φ^2-P^2 ≤ (W-Y)^2 := by
        have hg' : 2 * |v*w-t*u| ≤ P := by rw [abs_sub_comm]; exact hg
        have hr' : v^2+w^2+t^2+u^2 = 1 := by linarith only [hr]
        have hφ' : 2*(v^2+w^2)-1 = φ := by dsimp only [φ,R]; linarith only [hr]
        have hh := group_difference_bound v w t u P hr' hP hg' (hφ' ▸ hφ)
        dsimp only at hh
        rwa [hφ'] at hh
      have hprod := root_product hP hθ.le hφ.le hXZ.1 hWY.1 hXZ.2 hWY.2
      have hminmax : max θ φ*min θ φ = θ*φ := by
        rcases le_total θ φ with h | h
        · simp only [max_eq_right h, min_eq_left h, mul_comm]
        · simp only [max_eq_left h, min_eq_right h]
      have habs : |θ-φ| = 2*A := by
        have hh : θ-φ=2*(L+R-1) := by dsimp [θ,φ]; ring
        rw [hh, abs_mul, show |(2:ℝ)| = 2 by norm_num]
      have hcross : θ*φ-(X-Z)*(W-Y) ≤ P*(P+2*A) := by
        rw [← habs, ← max_sub_min_eq_abs']
        nlinarith only [hprod, hminmax]
      have hsharp : 2*(τ+f^2+g^2) ≤ A^2+θ*φ-(X-Z)*(W-Y) := by
        change 2*(τ+f^2+g^2) ≤ |L+R-1|^2+θ*φ-(X-Z)*(W-Y)
        rw [sq_abs]
        dsimp only [θ, φ]
        nlinarith only [hτ, hK, hwithin, sq_nonneg (X-W), sq_nonneg (Z-Y)]
      nlinarith only [hsharp, hcross]
  have hFG : F^2+G^2 = 2*(f^2+g^2) := by
    dsimp only [F,G]
    rw [sq_abs, sq_abs]
    ring
  change 2*τ ≤ A^2+2*A*(F+G)+2*F*G
  dsimp only [P] at hfinal
  nlinarith only [hFG, hfinal]

private theorem spin_dff (a b c d t u v w : ℝ)
    (hq : a^2+b^2+c^2+d^2 = 1) (hr : t^2+u^2+v^2+w^2 = 1) :
    let A := |(a^2+b^2)+(t^2+u^2)-1|
    let F := |(a*b-c*d)+(t*u-v*w)|
    let G := |(a*b-c*d)-(t*u-v*w)|
    2*(2*(a*b*c*d+t*u*v*w)-(a^2*t^2+b^2*u^2+c^2*v^2+d^2*w^2)) ≤ A^2+2*A*(F+G)+2*F*G := by
  rcases le_total (t^2+u^2) (a^2+b^2) with h | h
  · exact spin_dff_ordered a b c d t u v w hq hr h
  · have hh := spin_dff_ordered t u v w a b c d hr hq h
    dsimp only at hh ⊢
    rw [add_comm (t^2+u^2) (a^2+b^2), add_comm (t*u-v*w) (a*b-c*d), abs_sub_comm (t*u-v*w) (a*b-c*d)] at hh
    nlinarith only [hh]

theorem orthogonal_dff (O : Orthogonal4) :
    let w := weight (complexOrthogonal O)
    let A := Real.sqrt (ordinaryCost w 0)
    let F := Real.sqrt (ordinaryCost w 9)
    let G := Real.sqrt (ordinaryCost w 10)
    2*canonicalObstruction w ≤ ordinaryCost w 0 + 2*A*(F+G) + 2*F*G := by
  dsimp only
  obtain ⟨q, r, hq, hr, hτ, hA, _, _, hF, hG⟩ := exists_orthogonal_spin_costs O
  rw [hτ, hA, hF, hG]
  simp only [Real.sqrt_sq_eq_abs, Fin.sum_univ_four] at hq hr ⊢
  have h := spin_dff (q 0) (q 1) (q 2) (q 3) (r 0) (r 1) (r 2) (r 3) hq hr
  dsimp only at h
  rw [sq_abs] at h
  rw [show (q 0)^2+(q 1)^2+(r 0)^2+(r 1)^2-1 = ((q 0)^2+(q 1)^2)+((r 0)^2+(r 1)^2)-1 by ring,
    show q 0*q 1+r 0*r 1-q 2*q 3-r 2*r 3 = (q 0*q 1-q 2*q 3)+(r 0*r 1-r 2*r 3) by ring]
  exact h

theorem unitary_dff (U : Unitary4) :
    let w := weight U
    let A := Real.sqrt (ordinaryCost w 0)
    let F := Real.sqrt (ordinaryCost w 9)
    let G := Real.sqrt (ordinaryCost w 10)
    2*canonicalObstruction w ≤ ordinaryCost w 0 + 2*A*(F+G) + 2*F*G :=
  unitary_three_block_bound U 0 9 10 orthogonal_dff

section Mixed

open SpectralOrbit (Perm)

open BlockGapCoordinates (exceptional exceptionalInt ordinary ordinaryInt expectation expectation_ordinary)

open BlockGapRelabel (relabelUnitary relabelPerm relabelIndex permutationEquiv permutation_relabelIndex expectation_relabel)

open RelaxedOrders (permutation)

private theorem transported_dcf (U : Unitary4) (s : Perm) (table : Fin 24 → Fin 24) (i j k : Fin 13)
    (h : ∀ p, permutation (table p) = relabelPerm s s (permutation p) ∧
      exceptionalInt p = exceptionalInt (table p) ∧
      ordinaryInt 0 p = ordinaryInt i (table p) ∧ ordinaryInt 3 p = ordinaryInt j (table p) ∧
      ordinaryInt 9 p = ordinaryInt k (table p)) :
    let w := weight U
    canonicalObstruction w ≤ Real.sqrt (ordinaryCost w i) *
      (Real.sqrt (ordinaryCost w j) + Real.sqrt (ordinaryCost w k)) := by
  dsimp only
  let e := relabelIndex s s
  let V := relabelUnitary s s U
  have he (p : Fin 24) : e p = table p := by
    apply permutationEquiv.injective
    change permutation (relabelIndex s s p) = permutation (table p)
    rw [permutation_relabelIndex]
    exact (h p).1.symm
  have hex : exceptional = exceptional ∘ e := by
    funext p
    change (exceptionalInt p : ℝ) = (exceptionalInt (e p) : ℝ)
    rw [he]
    exact_mod_cast (h p).2.1
  have hτ : canonicalObstruction (weight V) = canonicalObstruction (weight U) := by
    unfold canonicalObstruction
    have he' : expectation (weight V) exceptional = expectation (weight U) exceptional :=
      (congrArg (expectation (weight V)) hex).trans (expectation_relabel U s s exceptional)
    rw [he']
  have hc (a b : Fin 13) (hb : ∀ p, ordinaryInt a p = ordinaryInt b (table p)) :
      ordinaryCost (weight V) a = ordinaryCost (weight U) b := by
    have hfun : ordinary a = ordinary b ∘ e := by
      funext p
      change (ordinaryInt a p : ℝ) = (ordinaryInt b (e p) : ℝ)
      rw [he]
      exact_mod_cast hb p
    rw [← expectation_ordinary (weight V) a, ← expectation_ordinary (weight U) b, hfun]
    exact expectation_relabel U s s (ordinary b)
  have hd := CanonicalMatrixBudget.unitary_dcf V
  dsimp only at hd
  rwa [hτ, hc 0 i (fun p => (h p).2.2.1), hc 3 j (fun p => (h p).2.2.2.1),
    hc 9 k (fun p => (h p).2.2.2.2)] at hd

private def singletonExchange : Perm := Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3

private def singletonExchangeTable : Fin 24 → Fin 24 :=
  ![0, 1, 21, 20, 15, 14, 6, 7, 19, 18, 13, 12, 11, 10, 5, 4, 16, 17, 9, 8, 3, 2, 22, 23]

set_option maxRecDepth 8192 in
private theorem singletonExchange_cert : ∀ p,
    permutation (singletonExchangeTable p) = relabelPerm singletonExchange singletonExchange (permutation p) ∧
      exceptionalInt p = exceptionalInt (singletonExchangeTable p) ∧
      ordinaryInt 0 p = ordinaryInt 0 (singletonExchangeTable p) ∧
      ordinaryInt 3 p = ordinaryInt 4 (singletonExchangeTable p) ∧
      ordinaryInt 9 p = ordinaryInt 9 (singletonExchangeTable p) := by
  decide +kernel

theorem unitary_dcf_other_singleton (U : Unitary4) :
    let w := weight U
    canonicalObstruction w ≤ Real.sqrt (ordinaryCost w 0)*
      (Real.sqrt (ordinaryCost w 4)+Real.sqrt (ordinaryCost w 9)) :=
  transported_dcf U singletonExchange singletonExchangeTable 0 4 9 singletonExchange_cert

theorem unitary_shifted_ccf (U : Unitary4) (a x y f : ℝ)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : 0 ≤ f)
    (hcost : let w := weight U
      a*ordinaryCost w 0+x*ordinaryCost w 3+y*ordinaryCost w 4+f*ordinaryCost w 9 < 2*canonicalObstruction w) :
    0 < (1+x)*(1+(y+a))+f*(1-x*(y+a)) ∧
      0 < (1+y)*(1+(x+a))+f*(1-y*(x+a)) := by
  let w := weight U
  let A := Real.sqrt (ordinaryCost w 0)
  let Y := Real.sqrt (ordinaryCost w 3)
  let Z := Real.sqrt (ordinaryCost w 4)
  let F := Real.sqrt (ordinaryCost w 9)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hZ : 0 ≤ Z := Real.sqrt_nonneg _
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hcost' : a*A^2+x*Y^2+y*Z^2+f*F^2 < 2*canonicalObstruction w := by
    dsimp only [A, Y, Z, F, w]
    simpa only [Real.sq_sqrt (ordinaryCost_nonneg U 0), Real.sq_sqrt (ordinaryCost_nonneg U 3),
      Real.sq_sqrt (ordinaryCost_nonneg U 4), Real.sq_sqrt (ordinaryCost_nonneg U 9)] using hcost
  have hccf : 2*canonicalObstruction w ≤ F^2+2*F*(Y+Z)+2*Y*Z := by
    have h : 2*canonicalObstruction w ≤ ordinaryCost w 9+2*Y*Z+2*F*(Y+Z) := unitary_ccf U
    have hs : F^2 = ordinaryCost w 9 := Real.sq_sqrt (ordinaryCost_nonneg U 9)
    linarith only [h, hs]
  refine ⟨SpectralOrbit.shifted_singleton_cost_pos hA hY hZ hF ha hx hy hf hccf
    (CanonicalMatrixBudget.unitary_dcf U) hcost', ?_⟩
  exact SpectralOrbit.shifted_singleton_cost_pos hA hZ hY hF ha hy hx hf
    (by linarith only [hccf]) (unitary_dcf_other_singleton U) (by linarith only [hcost'])

end Mixed

end OMA.MDO4.CanonicalCrossedBudget

namespace OMA.MDO4.ThreeAxisPositivity

open SpectralOrbit (Unitary4 principal_star_budget crossed_pair_cost_pos)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open CanonicalMatrixBudget (canonicalObstruction unitary_principal_product unitary_dcf_reciprocal)

noncomputable section

def mixedAxes : Fin 7 → Fin 3 → Fin 13 :=
  ![![0,1,2], ![0,1,3], ![0,1,7], ![0,1,9], ![3,4,9], ![0,3,9], ![0,9,10]]

def mixedFactor (t : Fin 7) (x y z : ℝ) : ℝ :=
  ![2*x*y*z-x*y-x*z-y*z+1,
    1+z-x*y,
    1-x*y,
    x*(x+1)*z-(x+z+1)*(x*y-1),
    x*y+x+y+z+1-x*y*z,
    x*x*z-x*y*z+x*y+x*z+x+y+z+1,
    (x*x+x+1)*(y+z)+x+1-(2*x*x-x-1)*y*z] t

private theorem three_principal_factor_pos {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hxstar : x*(y+z) < 1) (hystar : y*(x+z) < 1) (hzstar : z*(x+y) < 1) :
    0 < 2*x*y*z-x*y-x*z-y*z+1 := by
  by_cases hxx : 1/2 ≤ x
  · nlinarith only [hxstar, mul_nonneg (show 0 ≤ 2*x-1 by linarith only [hxx]) (mul_nonneg hy hz)]
  by_cases hyy : 1/2 ≤ y
  · nlinarith only [hystar, mul_nonneg (show 0 ≤ 2*y-1 by linarith only [hyy]) (mul_nonneg hx hz)]
  by_cases hzz : 1/2 ≤ z
  · nlinarith only [hzstar, mul_nonneg (show 0 ≤ 2*z-1 by linarith only [hzz]) (mul_nonneg hx hy)]
  have hsmall {a b : ℝ} (ha : a ≤ 1/2) (hb : b ≤ 1/2) (hb₀ : 0 ≤ b) : a*b ≤ 1/4 := calc
    a*b ≤ (1/2)*b := mul_le_mul_of_nonneg_right ha hb₀
    _ ≤ (1/2)*(1/2) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by norm_num
  nlinarith only [mul_nonneg (mul_nonneg hx hy) hz,
    hsmall (le_of_not_ge hxx) (le_of_not_ge hyy) hy,
    hsmall (le_of_not_ge hxx) (le_of_not_ge hzz) hz,
    hsmall (le_of_not_ge hyy) (le_of_not_ge hzz) hz]

private theorem principal_pair_budget {τ A B x y : ℝ} (hτ : 0 < τ) (hA : 0 ≤ A)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hAB : τ^2 ≤ A*B) (hcost : x*A+y*B < 2*τ) : x*y < 1 := by
  simpa using principal_star_budget (z := 0) hτ hA hx hy (le_refl 0) hAB hAB (by simpa using hcost)

private theorem crossed_pair_budget {τ A F G a d e : ℝ} (hA : 0 ≤ A) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hbound : 2*τ ≤ A+2*Real.sqrt A*(Real.sqrt F+Real.sqrt G)+2*Real.sqrt F*Real.sqrt G)
    (hcost : a*A+d*F+e*G < 2*τ) : 0 < (1+d)*(1+e)+a*(1-d*e) := by
  apply crossed_pair_cost_pos (A := Real.sqrt A) (F := Real.sqrt F) (G := Real.sqrt G) ha hd he
  · simpa only [Real.sq_sqrt hA] using hbound
  · simpa only [Real.sq_sqrt hA, Real.sq_sqrt hF, Real.sq_sqrt hG] using hcost

private theorem dcf_factor_pos {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hreciprocal : 0 < y → 0 < z → x < 1/y + 1/z) :
    0 < x*x*z-x*y*z+x*y+x*z+x+y+z+1 := by
  rcases hy.eq_or_lt with h | hy'
  · rw [← h]
    ring_nf
    positivity
  rcases hz.eq_or_lt with h | hz'
  · rw [← h]
    ring_nf
    positivity
  have hr := hreciprocal hy' hz'
  rw [div_add_div _ _ hy'.ne' hz'.ne', lt_div_iff₀ (mul_pos hy' hz')] at hr
  nlinarith only [hr, mul_nonneg hx hy, mul_nonneg hx hz, hx, mul_nonneg (mul_nonneg hx hx) hz]

theorem dff_factor_pos {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hbudget : 0 < (1+y)*(1+z)+x*(1-y*z)) :
    0 < (x*x+x+1)*(y+z)+x+1-(2*x*x-x-1)*y*z := by
  by_cases h₁ : x ≤ 1
  · have hd : 2*x*x-x-1 ≤ 0 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 2*x+1 by positivity)]
    have hp := mul_nonpos_of_nonpos_of_nonneg hd (mul_nonneg hy hz)
    have hbase : 0 < (x*x+x+1)*(y+z)+x+1 := by positivity
    linarith only [hp, hbase]
  let L := 2*(x+1)-(x-1)*(y+z)
  by_cases hL : 0 < L
  · have hd : 0 ≤ 2*x*x-x-1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h₁)))
        (show 0 ≤ 2*x+1 by positivity)]
    have hpos := mul_pos hL (show 0 < (2*x+1)*(y+z)+2 by positivity)
    dsimp only [L] at hpos
    nlinarith only [hpos, mul_nonneg hd (sq_nonneg (y-z))]
  · have hp := mul_pos (show 0 < 2*x+1 by positivity) hbudget
    have hn := mul_nonpos_of_nonneg_of_nonpos hx (le_of_not_gt hL)
    dsimp only [L] at hn
    nlinarith only [hp, hn]

theorem mixedFactor_pos (U : Unitary4) (t : Fin 7) (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hcost : x*ordinaryCost (weight U) (mixedAxes t 0) +
      y*ordinaryCost (weight U) (mixedAxes t 1) + z*ordinaryCost (weight U) (mixedAxes t 2) <
        -expectation (weight U) exceptional) : 0 < mixedFactor t x y z := by
  let m := ordinaryCost (weight U)
  let τ := canonicalObstruction (weight U)
  have hm (i : Fin 13) : 0 ≤ m i := ordinaryCost_nonneg U i
  have h : x*m (mixedAxes t 0)+y*m (mixedAxes t 1)+z*m (mixedAxes t 2) < 2*τ := by
    dsimp only [m, τ, canonicalObstruction]
    linarith only [hcost]
  have hτ : 0 < τ := by
    linarith only [h, mul_nonneg hx (hm (mixedAxes t 0)), mul_nonneg hy (hm (mixedAxes t 1)),
      mul_nonneg hz (hm (mixedAxes t 2))]
  have h₀₁ : τ^2 ≤ m 0*m 1 := unitary_principal_product U 1 2 (by decide) (by decide) (by decide) hτ.le
  have hpair (i : Fin 13) (hb : x*m 0+y*m 1+z*m i < 2*τ) : x*y < 1 :=
    principal_pair_budget hτ (hm 0) hx hy h₀₁ (by linarith only [hb, mul_nonneg hz (hm i)])
  fin_cases t
  · change x*m 0+y*m 1+z*m 2 < 2*τ at h
    have h₀₂ : τ^2 ≤ m 0*m 2 := unitary_principal_product U 1 3 (by decide) (by decide) (by decide) hτ.le
    have h₁₂ : τ^2 ≤ m 1*m 2 := unitary_principal_product U 2 3 (by decide) (by decide) (by decide) hτ.le
    exact three_principal_factor_pos hx hy hz
      (principal_star_budget hτ (hm 0) hx hy hz h₀₁ h₀₂ h)
      (principal_star_budget hτ (hm 1) hy hx hz (by simpa only [mul_comm] using h₀₁) h₁₂
        (by linarith only [h]))
      (principal_star_budget hτ (hm 2) hz hx hy (by simpa only [mul_comm] using h₀₂)
        (by simpa only [mul_comm] using h₁₂) (by linarith only [h]))
  · change 0 < 1+z-x*y
    linarith only [hpair 3 h, hz]
  · exact sub_pos.mpr (hpair 7 h)
  · change 0 < x*(x+1)*z-(x+z+1)*(x*y-1)
    have hneg : (x+z+1)*(x*y-1) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (hpair 9 h))
    exact sub_pos.mpr (hneg.trans_le (by positivity))
  · have hb : z*m 9+x*m 3+y*m 4 < 2*τ := by
      change x*m 3+y*m 4+z*m 9 < 2*τ at h
      linarith only [h]
    have hm' : 2*τ ≤ m 9+2*Real.sqrt (m 9)*(Real.sqrt (m 3)+Real.sqrt (m 4)) +
        2*Real.sqrt (m 3)*Real.sqrt (m 4) := by
      have hc := CanonicalCrossedBudget.unitary_ccf U
      change 2*τ ≤ m 9+2*Real.sqrt (m 3)*Real.sqrt (m 4)+
        2*Real.sqrt (m 9)*(Real.sqrt (m 3)+Real.sqrt (m 4)) at hc
      linarith only [hc]
    have hf := crossed_pair_budget (hm 9) (hm 3) (hm 4) hz hx hy hm' hb
    change 0 < x*y+x+y+z+1-x*y*z
    nlinarith only [hf]
  · exact dcf_factor_pos hx hy hz (fun hy' hz' => unitary_dcf_reciprocal U x y z hx hy' hz' h)
  · exact dff_factor_pos hx hy hz
      (crossed_pair_budget (hm 0) (hm 9) (hm 10) hx hy hz (CanonicalCrossedBudget.unitary_dff U) h)

end

end OMA.MDO4.ThreeAxisPositivity

namespace OMA.MDO4.FiveChamberCosts

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open CanonicalMatrixBudget (canonicalObstruction)

def crossed {R : Type*} [CommRing R] (a b c : R) : R := (1+b)*(1+c)+a*(1-b*c)

def joint {R : Type*} [CommRing R] (a b c : R) : R := b+c-a*b*c

theorem dcf_nonneg (U : Unitary4) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcost : a*ordinaryCost (weight U) 0+b*ordinaryCost (weight U) 3+c*ordinaryCost (weight U) 9 <
      -expectation (weight U) exceptional) : 0 ≤ joint a b c := by
  rcases hb.eq_or_lt with hz | hb'
  · simp [joint, ← hz, hc]
  rcases hc.eq_or_lt with hz | hc'
  · simp [joint, ← hz, hb]
  have h := CanonicalMatrixBudget.unitary_dcf_reciprocal U a b c ha hb' hc'
    (by unfold canonicalObstruction; linarith only [hcost])
  rw [div_add_div _ _ hb'.ne' hc'.ne', lt_div_iff₀ (mul_pos hb' hc')] at h
  unfold joint
  nlinarith only [h]

theorem dff_pos (U : Unitary4) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcost : a*ordinaryCost (weight U) 0+b*ordinaryCost (weight U) 9+c*ordinaryCost (weight U) 10 <
      -expectation (weight U) exceptional) : 0 < crossed a b c := by
  unfold crossed
  apply SpectralOrbit.crossed_pair_cost_pos (A := Real.sqrt (ordinaryCost (weight U) 0))
    (F := Real.sqrt (ordinaryCost (weight U) 9)) (G := Real.sqrt (ordinaryCost (weight U) 10)) ha hb hc
  · simpa only [Real.sq_sqrt (ordinaryCost_nonneg U 0)] using CanonicalCrossedBudget.unitary_dff U
  · simp only [Real.sq_sqrt (ordinaryCost_nonneg U 0), Real.sq_sqrt (ordinaryCost_nonneg U 9),
      Real.sq_sqrt (ordinaryCost_nonneg U 10)]
    unfold canonicalObstruction
    linarith only [hcost]

theorem ccf_pos (U : Unitary4) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcost : a*ordinaryCost (weight U) 9+b*ordinaryCost (weight U) 3+c*ordinaryCost (weight U) 4 <
      -expectation (weight U) exceptional) : 0 < crossed a b c := by
  have h : b*ordinaryCost (weight U) 3+c*ordinaryCost (weight U) 4+a*ordinaryCost (weight U) 9 <
      -expectation (weight U) exceptional := by linarith only [hcost]
  have hp := ThreeAxisPositivity.mixedFactor_pos U 4 b c a hb hc ha h
  change 0 < b*c+b+c+a+1-b*c*a at hp
  unfold crossed
  nlinarith only [hp]

end OMA.MDO4.FiveChamberCosts

namespace OMA.MDO4.FourSectionData

private def axisOrder (j : Fin 40) (i : Fin 4) : Fin 13 :=
  Fin.ofNat 13 ((0xb973a9439743854375436543c970b970a970b8709870a930c830a8309830c730b730a73097308730c530b53095307530a430943074305430b910a91097108710a3109310831073106310431072103210 >>> (4*(4*j.val+i.val))) % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem axisOrder_injective : ∀ j, Function.Injective (axisOrder j) := by
  decide +kernel

def axes (j : Fin 40) : Fin 4 ↪ Fin 13 := ⟨axisOrder j, axisOrder_injective j⟩

end OMA.MDO4.FourSectionData

namespace OMA.MDO4.PrincipalSectionPositivity

open scoped BigOperators

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open CanonicalMatrixBudget (canonicalObstruction unitary_principal_product)

open SectionPolynomial (Term value value_nonneg)

variable {s : ℕ}

private def principalIndex (i : Fin 13) (hi : i.val < 3) : Fin 4 :=
  ⟨i.val + 1, by omega⟩

private theorem principalIndex_ne_zero (i : Fin 13) (hi : i.val < 3) :
    principalIndex i hi ≠ 0 := by
  intro h
  have hval := congrArg Fin.val h
  change i.val + 1 = 0 at hval
  omega

private theorem cost_eq_principal (w : SpectralOrbit.Perm → ℝ) (i : Fin 13) (hi : i.val < 3) :
    ordinaryCost w i = SpectralOrbit.principal w (principalIndex i hi) := by
  fin_cases i <;> first | rfl | (norm_num at hi)

theorem unitary_slack_pos (U : Unitary4) (axes : Fin s ↪ Fin 13) (star : Fin s)
    (others : Finset (Fin s)) (hstar : (axes star).val < 3)
    (hothers : ∀ i ∈ others, (axes i).val < 3) (hnot : star ∉ others)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i * ordinaryCost (weight U) (axes i)) <
      -expectation (weight U) exceptional) :
    0 < 1 - x star * (∑ i ∈ others, x i) := by
  by_cases hempty : others = ∅
  · simp [hempty]
  let m := ordinaryCost (weight U)
  let τ := canonicalObstruction (weight U)
  let A := m (axes star)
  have hm (i : Fin s) : 0 ≤ m (axes i) := ordinaryCost_nonneg U _
  have hb_all : (∑ i, x i * m (axes i)) < 2 * τ := by
    dsimp only [m, τ, canonicalObstruction]
    linarith only [hcost]
  have hτ : 0 < τ := by
    linarith only [hb_all, Finset.sum_nonneg (s := Finset.univ) (f := fun i => x i * m (axes i))
      (fun i _ => mul_nonneg (hx i) (hm i))]
  have hpair (i : Fin s) (hi : i ∈ others) : τ^2 ≤ A * m (axes i) := by
    have hind : principalIndex (axes star) hstar ≠ principalIndex (axes i) (hothers i hi) := by
      intro he
      have hv := congrArg Fin.val he
      change (axes star).val + 1 = (axes i).val + 1 at hv
      have hsi : star = i := axes.injective (Fin.ext (by omega))
      exact hnot (hsi ▸ hi)
    have hp := unitary_principal_product U _ _ (principalIndex_ne_zero _ _) (principalIndex_ne_zero _ _)
      hind hτ.le
    rwa [← cost_eq_principal (weight U) (axes star) hstar,
      ← cost_eq_principal (weight U) (axes i) (hothers i hi)] at hp
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hA : 0 < A := by
    by_contra! hn
    have he : A = 0 := le_antisymm hn (hm star)
    nlinarith only [show τ^2 ≤ 0 by simpa [he] using hpair i hi, sq_pos_of_pos hτ]
  have hrestrict : (∑ i ∈ insert star others, x i * m (axes i)) ≤ ∑ i, x i * m (axes i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => mul_nonneg (hx i) (hm i))
  have hb : x star * A + (∑ i ∈ others, x i * m (axes i)) < 2*τ := by
    simpa only [Finset.sum_insert hnot, A] using hrestrict.trans_lt hb_all
  have hreserve : (∑ i ∈ others, x i) * τ^2 ≤ (∑ i ∈ others, x i * m (axes i)) * A := by
    simp only [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => by
      nlinarith only [mul_le_mul_of_nonneg_left (hpair i hi) (hx i)]
  have hbudget : x star * A^2 + (∑ i ∈ others, x i) * τ^2 < 2*τ*A := by
    nlinarith only [hreserve, mul_lt_mul_of_pos_right hb hA]
  apply sub_pos.mpr
  rcases (hx star).eq_or_lt with hz | hp
  · simp [← hz]
  · by_contra! hbig
    nlinarith only [mul_lt_mul_of_pos_left hbudget hp, sq_nonneg (x star*A-τ),
      mul_le_mul_of_nonneg_right hbig (sq_nonneg τ)]

end OMA.MDO4.PrincipalSectionPositivity

namespace OMA.MDO4.SectionFactorBudget

open scoped BigOperators

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open SectionPolynomial (Term polynomial value eval₂_polynomial)

open SpectralOrbit (Unitary4)

variable {s : ℕ}

def PositiveOnBudget (axes : Fin s ↪ Fin 13) (l : List (Term s)) : Prop :=
  ∀ (U : Unitary4) (x : Fin s → ℝ), (∀ i, 0 ≤ x i) →
    (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional →
    0 < SectionBudget.evaluate x (polynomial l)

end OMA.MDO4.SectionFactorBudget

namespace OMA.MDO4.SectionEmbedding

open scoped BigOperators

open SectionPolynomial (Term value polynomial eval₂_polynomial)

open SectionFactorBudget (PositiveOnBudget)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open BudgetSymmetry (stabilizerUnitary exceptional_stabilizer ordinaryCost_stabilizer)

variable {m n : ℕ}

private def extendPowers (f : Fin m → Fin n) (a : Fin m → ℕ) (j : Fin n) : ℕ :=
  ∑ i, if f i = j then a i else 0

private theorem extend_at (f : Fin m → Fin n) (hf : Function.Injective f) (a : Fin m → ℕ) (j : Fin m) :
    extendPowers f a (f j) = a j := by simp [extendPowers, hf.eq_iff]

private theorem extend_outside (f : Fin m ↪ Fin n) (a : Fin m → ℕ) (j : Fin n)
    (h : j ∉ Finset.univ.map f) : extendPowers f a j = 0 := by
  have hne (i : Fin m) : f i ≠ j := fun hi => h (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  simp [extendPowers, hne]

def liftTable (f : Fin m → Fin n) (l : List (Term m)) : List (Term n) :=
  l.map fun t => ⟨t.coefficient, extendPowers f t.powers⟩

private theorem prod_lift {R : Type*} [CommRing R] (e : Fin m ↪ Fin n) (x : Fin n → R) (a : Fin m → ℕ) :
    (∏ j, x j ^ extendPowers e a j) = ∏ i, x (e i) ^ a i := by
  let g := fun j => x j ^ extendPowers e a j
  calc
    (∏ j, g j) = ∏ j ∈ Finset.univ.map e, g j := by
      apply Eq.symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro j _ hj
      simp [g, extend_outside e a j hj]
    _ = _ := by simp only [Finset.prod_map, g, extend_at e e.injective]

theorem value_lift {R : Type*} [CommRing R] (f : Fin m → Fin n) (hf : Function.Injective f)
    (l : List (Term m)) (x : Fin n → R) : value x (liftTable f l) = value (x ∘ f) l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    let e : Fin m ↪ Fin n := ⟨f,hf⟩
    change (t.coefficient : R)*(∏ j, x j^extendPowers e t.powers j) + value x (liftTable f l) =
      (t.coefficient : R)*(∏ i, x (e i)^t.powers i) + value (x ∘ f) l
    rw [prod_lift e x t.powers, ih]

theorem restrict_budget (U : SpectralOrbit.Unitary4) (r : Fin 24) (small : Fin m ↪ Fin 13)
    (large : Fin n ↪ Fin 13) (f : Fin m ↪ Fin n) (haxes : ∀ i, ContactOrbitData.axis r (small i) = large (f i))
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (large i)) < -expectation (weight U) exceptional) :
    (∑ i, (x ∘ f) i * ordinaryCost (weight (stabilizerUnitary r U)) (small i)) <
      -expectation (weight (stabilizerUnitary r U)) exceptional := by
  rw [exceptional_stabilizer]
  simp only [ordinaryCost_stabilizer, haxes, Function.comp_apply]
  apply lt_of_le_of_lt _ hc
  let F := fun i => x i * ordinaryCost (weight U) (large i)
  change (∑ i, F (f i)) ≤ ∑ i, F i
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ =>
    mul_nonneg (hx i) (ordinaryCost_nonneg U _))

theorem positive_lift (r : Fin 24) (small : Fin m ↪ Fin 13) (large : Fin n ↪ Fin 13)
    (f : Fin m → Fin n) (hf : Function.Injective f) (haxes : ∀ i, ContactOrbitData.axis r (small i) = large (f i))
    (l : List (Term m)) (h : PositiveOnBudget small l) : PositiveOnBudget large (liftTable f l) := by
  intro U x hx hc
  let e : Fin m ↪ Fin n := ⟨f,hf⟩
  have hh := h (stabilizerUnitary r U) (x ∘ f) (fun i => hx (f i))
    (restrict_budget U r small large e haxes x hx hc)
  rw [SectionBudget.evaluate, eval₂_polynomial, value_lift f hf]
  simpa only [SectionBudget.evaluate, eval₂_polynomial] using hh

end OMA.MDO4.SectionEmbedding

namespace OMA.MDO4.FiveChamberGenerators

open scoped BigOperators Matrix

open SectionExpression (Expr)

open FiveChamberCertificate (constant coordinate scale sub)

open BlockGapCoordinates (ordinaryCost expectation exceptional)

open SpectralOrbit (Unitary4)

open SectionPolynomial (Term value)

open SectionFactorBudget (PositiveOnBudget)

open SectionEmbedding (restrict_budget liftTable)

open ContactOrbitData (axis)

open BudgetSymmetry (stabilizerUnitary)

variable {s m : ℕ}

def differenceSquare (i j : Fin s) (a b : ℤ) : Expr s :=
  let d := sub (scale a (coordinate i)) (scale b (coordinate j))
  .mul d d

theorem differenceSquare_nonneg (x : Fin s → ℝ) (i j : Fin s) (a b : ℤ) :
    0 ≤ (differenceSquare i j a b).value x := by
  simp only [differenceSquare, Expr.value]
  exact mul_self_nonneg _

def slack (i j : Fin s) : Expr s :=
  sub (constant 1) (.mul (coordinate i) (coordinate j))

theorem slack_pos (U : Unitary4) (axes : Fin s ↪ Fin 13) (i j : Fin s)
    (hi : (axes i).val < 3) (hj : (axes j).val < 3) (hij : i ≠ j)
    (x : Fin s → ℝ) (hx : ∀ k, 0 ≤ x k)
    (hc : (∑ k, x k * ordinaryCost (weight U) (axes k)) < -expectation (weight U) exceptional) :
    0 < (slack i j).value x := by
  have h := PrincipalSectionPositivity.unitary_slack_pos U axes i {j} hi
    (fun k hk => (Finset.mem_singleton.mp hk).symm ▸ hj) (by simpa using hij) x hx hc
  simpa only [slack, FiveChamberCertificate.sub_value, FiveChamberCertificate.constant_value,
    Expr.value, FiveChamberCertificate.coordinate_value, Int.cast_one, Finset.sum_singleton] using h

def dcfLabels : Fin 3 ↪ Fin 13 := ⟨![0,3,9], by decide +kernel⟩

def dffLabels : Fin 3 ↪ Fin 13 := ⟨![0,9,10], by decide +kernel⟩

def ccfLabels : Fin 3 ↪ Fin 13 := ⟨![9,3,4], by decide +kernel⟩

def dcf (f : Fin 3 → Fin s) : Expr s :=
  sub (.add (coordinate (f 1)) (coordinate (f 2)))
    (.mul (.mul (coordinate (f 0)) (coordinate (f 1))) (coordinate (f 2)))

def crossed (f : Fin 3 → Fin s) : Expr s :=
  let a := coordinate (f 0)
  let b := coordinate (f 1)
  let c := coordinate (f 2)
  let one := constant 1
  .add (.mul (.add one b) (.add one c)) (.mul a (sub one (.mul b c)))

@[simp] theorem dcf_value (f : Fin 3 → Fin s) (x : Fin s → ℝ) :
    (dcf f).value x = FiveChamberCosts.joint (x (f 0)) (x (f 1)) (x (f 2)) := by
  simp [dcf, Expr.value, FiveChamberCosts.joint]

@[simp] theorem crossed_value (f : Fin 3 → Fin s) (x : Fin s → ℝ) :
    (crossed f).value x = FiveChamberCosts.crossed (x (f 0)) (x (f 1)) (x (f 2)) := by
  simp [crossed, Expr.value, FiveChamberCosts.crossed]

theorem dcf_nonneg (U : Unitary4) (axes : Fin s ↪ Fin 13) (r : Fin 24)
    (f : Fin 3 ↪ Fin s) (hf : ∀ i, axis r (dcfLabels i) = axes (f i))
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    0 ≤ (dcf f).value x := by
  have h := restrict_budget U r dcfLabels axes f hf x hx hc
  rw [Fin.sum_univ_three] at h
  rw [dcf_value]
  exact FiveChamberCosts.dcf_nonneg (stabilizerUnitary r U) (hx _) (hx _) (hx _) h

theorem dff_pos (U : Unitary4) (axes : Fin s ↪ Fin 13) (r : Fin 24)
    (f : Fin 3 ↪ Fin s) (hf : ∀ i, axis r (dffLabels i) = axes (f i))
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    0 < (crossed f).value x := by
  have h := restrict_budget U r dffLabels axes f hf x hx hc
  rw [Fin.sum_univ_three] at h
  rw [crossed_value]
  exact FiveChamberCosts.dff_pos (stabilizerUnitary r U) (hx _) (hx _) (hx _) h

theorem ccf_pos (U : Unitary4) (axes : Fin s ↪ Fin 13) (r : Fin 24)
    (f : Fin 3 ↪ Fin s) (hf : ∀ i, axis r (ccfLabels i) = axes (f i))
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    0 < (crossed f).value x := by
  have h := restrict_budget U r ccfLabels axes f hf x hx hc
  rw [Fin.sum_univ_three] at h
  rw [crossed_value]
  exact FiveChamberCosts.ccf_pos (stabilizerUnitary r U) (hx _) (hx _) (hx _) h

theorem lift_pos (U : Unitary4) (r : Fin 24) (lower : Fin m ↪ Fin 13) (upper : Fin s ↪ Fin 13)
    (f : Fin m → Fin s) (hf : Function.Injective f) (haxes : ∀ i, axis r (lower i) = upper (f i))
    (g : List (Term m)) (hg : PositiveOnBudget lower g)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (upper i)) < -expectation (weight U) exceptional) :
    0 < (Expr.table (liftTable f g)).value x := by
  have hp := SectionEmbedding.positive_lift r lower upper f hf haxes g hg U x hx hc
  simpa only [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, Expr.value] using hp

end OMA.MDO4.FiveChamberGenerators

namespace OMA.MDO4.SixChamberStar

open scoped BigOperators

open SectionExpression (Expr)

open FiveChamberCertificate (constant coordinate sub)

open BlockGapCoordinates (ordinaryCost expectation exceptional)

open SpectralOrbit (Unitary4)

variable {s : ℕ}

def star (i j k : Fin s) : Expr s :=
  sub (constant 1) (.mul (coordinate i) (.add (coordinate j) (coordinate k)))

theorem star_pos (U : Unitary4) (axes : Fin s ↪ Fin 13) (i j k : Fin s)
    (hi : (axes i).val < 3) (hj : (axes j).val < 3) (hk : (axes k).val < 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : Fin s → ℝ) (hx : ∀ p, 0 ≤ x p)
    (hc : (∑ p, x p * ordinaryCost (weight U) (axes p)) < -expectation (weight U) exceptional) :
    0 < (star i j k).value x := by
  have hne : i ∉ ({j,k} : Finset (Fin s)) := by simp [hij,hik]
  have hp (p : Fin s) (hp : p ∈ ({j,k} : Finset (Fin s))) : (axes p).val < 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hj
    · exact hk
  have h := PrincipalSectionPositivity.unitary_slack_pos U axes i {j,k} hi hp hne x hx hc
  simpa only [star, FiveChamberCertificate.sub_value, FiveChamberCertificate.constant_value,
    Expr.value, FiveChamberCertificate.coordinate_value, Int.cast_one, Finset.sum_pair hjk] using h

end OMA.MDO4.SixChamberStar

namespace OMA.MDO4

open scoped BigOperators

open SpectralOrbit (Unitary4)

open SectionExpression (Expr)

open SectionPolynomial (Term)

open SectionFactorBudget (PositiveOnBudget)

open BlockGapCoordinates (ordinaryCost expectation exceptional)

variable {s m n : ℕ}

private abbrev OnBudget (axes : Fin s ↪ Fin 13) (P : (Fin s → ℝ) → Prop) : Prop :=
  ∀ (U : Unitary4) (x : Fin s → ℝ), (∀ i, 0 ≤ x i) →
    (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional → P x

structure CheckedGenerator (axes : Fin s ↪ Fin 13) where
  expression : Expr s
  strict : Bool
  sound : OnBudget axes (fun x => if strict = true then 0 < expression.value x else 0 ≤ expression.value x)

namespace CheckedGenerator

open FiveChamberGenerators (differenceSquare differenceSquare_nonneg slack slack_pos dcf dcfLabels dcf_nonneg crossed dffLabels dff_pos ccfLabels ccf_pos lift_pos)

open SixChamberStar (star star_pos)

open ContactOrbitData (axis)

open SectionEmbedding (liftTable)

structure Donor (m : ℕ) where
  axes : Fin m ↪ Fin 13
  terms : List (Term m)

inductive Spec (s : ℕ) where
  | slack (i j : Fin s)
  | star (i j k : Fin s)
  | square (i j : Fin s) (a b : ℤ)
  | lift {m : ℕ} (r : Fin 24) (f : Fin m → Fin s) (donor : Donor m)
  | dcf (r : Fin 24) (f : Fin 3 → Fin s)
  | dff (r : Fin 24) (f : Fin 3 → Fin s)
  | ccf (r : Fin 24) (f : Fin 3 → Fin s)
  | product (a b : Spec s)
  | addNonnegative (g : Spec s) (terms : List (Term s))
  | explicit (expression : Expr s) (strict : Bool)

def Spec.expression : Spec s → Expr s
  | .slack i j => FiveChamberGenerators.slack i j
  | .star i j k => SixChamberStar.star i j k
  | .square i j a b => differenceSquare i j a b
  | .lift _ f d => .table (liftTable f d.terms)
  | .dcf _ f => FiveChamberGenerators.dcf f
  | .dff _ f | .ccf _ f => crossed f
  | .product a b => .mul a.expression b.expression
  | .addNonnegative g terms => .add g.expression (.table terms)
  | .explicit expr _ => expr

def Spec.strict : Spec s → Bool
  | .square .. | .dcf .. => false
  | .product a b => a.strict && b.strict
  | .addNonnegative g _ => g.strict
  | .explicit _ strict => strict
  | _ => true

def Spec.compatible (axes : Fin s ↪ Fin 13) : Spec s → Bool
  | .slack i j => decide ((axes i).val < 3 ∧ (axes j).val < 3 ∧ i ≠ j)
  | .star i j k => decide ((axes i).val < 3 ∧ (axes j).val < 3 ∧ (axes k).val < 3 ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k)
  | .lift r f d => decide (∀ i, axis r (d.axes i) = axes (f i))
  | .dcf r f => decide (∀ i, axis r (dcfLabels i) = axes (f i))
  | .dff r f => decide (∀ i, axis r (dffLabels i) = axes (f i))
  | .ccf r f => decide (∀ i, axis r (ccfLabels i) = axes (f i))
  | .product a b => a.compatible axes && b.compatible axes
  | .addNonnegative g terms => g.compatible axes && terms.all (fun t => decide (0 ≤ t.coefficient))
  | .square .. | .explicit .. => true

def Spec.Proof (axes : Fin s ↪ Fin 13) : Spec s → Prop
  | .lift _ _ d => PositiveOnBudget d.axes d.terms
  | .product a b => a.Proof axes ∧ b.Proof axes
  | .addNonnegative g _ => g.Proof axes
  | .explicit expr strict => OnBudget axes (fun x => if strict = true then 0 < expr.value x else 0 ≤ expr.value x)
  | _ => True

private def Spec.needsProof : Spec s → Bool
  | .lift .. | .product .. | .addNonnegative .. | .explicit .. => true
  | _ => false

def proofs (axes : Fin s ↪ Fin 13) : List (Spec s) → Prop
  | [] => True
  | g :: gs => if g.needsProof then g.Proof axes ∧ proofs axes gs else proofs axes gs

private theorem proof_of_mem (axes : Fin s ↪ Fin 13) {gs : List (Spec s)}
    (h : proofs axes gs) (g : Spec s) (hg : g ∈ gs) : g.Proof axes := by
  induction gs with
  | nil => cases hg
  | cons b bs ih =>
    rw [proofs] at h
    by_cases hb : b.needsProof = true
    · rw [if_pos hb] at h
      rcases List.mem_cons.mp hg with rfl | hg
      · exact h.1
      · exact ih h.2 hg
    · rw [if_neg hb] at h
      rcases List.mem_cons.mp hg with rfl | hg
      · cases g <;> simp_all [Spec.needsProof, Spec.Proof]
      · exact ih h hg

private theorem injective {lower : Fin m ↪ Fin 13} {upper : Fin s ↪ Fin 13}
    {r : Fin 24} {f : Fin m → Fin s} (h : ∀ i, axis r (lower i) = upper (f i)) : Function.Injective f := by
  intro i j h'
  apply lower.injective
  apply (axis r).injective
  rw [h i, h j, h']

private theorem Spec.sound (axes : Fin s ↪ Fin 13) (g : Spec s) (h : g.compatible axes = true)
    (hp : g.Proof axes) : OnBudget axes
      (fun x => if g.strict = true then 0 < g.expression.value x else 0 ≤ g.expression.value x) := by
  intro U x hx hc
  induction g with
  | slack i j =>
    obtain ⟨hi, hj, hij⟩ := of_decide_eq_true h
    exact slack_pos U axes i j hi hj hij x hx hc
  | star i j k =>
    obtain ⟨hi, hj, hk, hij, hik, hjk⟩ := of_decide_eq_true h
    exact star_pos U axes i j k hi hj hk hij hik hjk x hx hc
  | square i j a b => exact differenceSquare_nonneg x i j a b
  | lift r f d =>
    have hmap : ∀ i, axis r (d.axes i) = axes (f i) := of_decide_eq_true h
    exact lift_pos U r d.axes axes f (injective hmap) hmap d.terms hp x hx hc
  | dcf r f =>
    have hmap : ∀ i, axis r (dcfLabels i) = axes (f i) := of_decide_eq_true h
    exact dcf_nonneg U axes r ⟨f, injective hmap⟩ hmap x hx hc
  | dff r f =>
    have hmap : ∀ i, axis r (dffLabels i) = axes (f i) := of_decide_eq_true h
    exact dff_pos U axes r ⟨f, injective hmap⟩ hmap x hx hc
  | ccf r f =>
    have hmap : ∀ i, axis r (ccfLabels i) = axes (f i) := of_decide_eq_true h
    exact ccf_pos U axes r ⟨f, injective hmap⟩ hmap x hx hc
  | product a b ihA ihB =>
    simp only [Spec.compatible, Bool.and_eq_true] at h
    have ha := ihA h.1 hp.1
    have hb := ihB h.2 hp.2
    cases sa : a.strict <;> cases sb : b.strict <;>
      simp [Spec.strict, Spec.expression, Expr.value, sa, sb] at ha hb ⊢
    · exact mul_nonneg ha hb
    · exact mul_nonneg ha hb.le
    · exact mul_nonneg ha.le hb
    · exact mul_pos ha hb
  | addNonnegative g terms ih =>
    simp only [Spec.compatible, Bool.and_eq_true] at h
    have hg := ih h.1 hp
    have hr := SectionPolynomial.value_nonneg x hx terms (by
      simpa only [List.all_eq_true, decide_eq_true_eq] using h.2)
    cases hs : g.strict
    · simp [hs] at hg
      simpa [Spec.strict, Spec.expression, Expr.value, hs] using add_nonneg hg hr
    · simp [hs] at hg
      simpa [Spec.strict, Spec.expression, Expr.value, hs] using add_pos_of_pos_of_nonneg hg hr
  | explicit _ _ => exact hp U x hx hc

def certify (axes : Fin s ↪ Fin 13) (g : Spec s) (h : g.compatible axes = true) (hp : g.Proof axes) :
    CheckedGenerator axes :=
  ⟨g.expression, g.strict, g.sound axes h hp⟩

def check (axes : Fin s ↪ Fin 13) (gs : Fin n → Spec s)
    (c : CompactChamberTable.Certificate s n) : Bool :=
  decide (∀ i, (gs i).compatible axes = true) &&
    CompactChamberTable.check (fun i => (gs i).expression) (fun i => (gs i).strict) c

theorem section_pos (axes : Fin s ↪ Fin 13) (gs : Fin n → Spec s)
    (c : CompactChamberTable.Certificate s n) (hc : check axes gs c = true) (hp : proofs axes (List.ofFn gs)) :
    PositiveOnBudget axes c.sectionTable := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hcompat, hcert⟩ := hc
  let cert (i : Fin n) := certify axes (gs i) (hcompat i)
    (proof_of_mem axes hp _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  intro U x hx hb
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  refine CompactChamberTable.section_pos _ _ _ hcert x hx ?_ ?_
  · intro i
    have h := (cert i).sound U x hx hb
    change (if (gs i).strict = true then 0 < (gs i).expression.value x
      else 0 ≤ (gs i).expression.value x) at h
    by_cases hs : (gs i).strict = true
    · rw [if_pos hs] at h
      exact h.le
    · simpa only [if_neg hs] using h
  · intro i hs
    have h := (cert i).sound U x hx hb
    change (if (gs i).strict = true then 0 < (gs i).expression.value x
      else 0 ≤ (gs i).expression.value x) at h
    simpa only [if_pos hs] using h

end CheckedGenerator

end OMA.MDO4

namespace OMA.MDO4.CompactGeneratorProducts

open CheckedGenerator (Spec proofs)

open CompactChamberTable (Certificate)

variable {s n k : ℕ}

structure Product (n : ℕ) where
  first : Fin n
  rest : List (Fin n)

def Product.spec (atoms : Fin n → Spec s) (p : Product n) : Spec s :=
  p.rest.foldl (fun g i => .product g (atoms i)) (atoms p.first)

private theorem proofs_cons (axes : Fin s ↪ Fin 13) (g : Spec s) (gs : List (Spec s)) :
    proofs axes (g :: gs) ↔ g.Proof axes ∧ proofs axes gs := by
  cases g <;> first | exact Iff.rfl | exact ⟨fun h => ⟨trivial, h⟩, And.right⟩

private theorem proofs_iff (axes : Fin s ↪ Fin 13) (gs : List (Spec s)) :
    proofs axes gs ↔ ∀ g ∈ gs, g.Proof axes := by
  induction gs with
  | nil => simp [proofs]
  | cons g gs ih =>
    rw [proofs_cons, ih]
    constructor
    · rintro ⟨hg, hs⟩ _ he
      rcases List.mem_cons.mp he with rfl | he
      · exact hg
      · exact hs _ he
    · intro h
      exact ⟨h _ List.mem_cons_self, fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

private theorem folded (axes : Fin s ↪ Fin 13) (atoms : Fin n → Spec s)
    (h : ∀ i, (atoms i).compatible axes = true ∧ (atoms i).Proof axes)
    (l : List (Fin n)) (g : Spec s) (hg : g.compatible axes = true ∧ g.Proof axes) :
    let product := l.foldl (fun a i => .product a (atoms i)) g
    product.compatible axes = true ∧ product.Proof axes := by
  induction l generalizing g with
  | nil => exact hg
  | cons i l ih =>
    apply ih
    exact ⟨by simp [Spec.compatible, hg.1, (h i).1], hg.2, (h i).2⟩

def check (axes : Fin s ↪ Fin 13) (atoms : Fin n → Spec s) (products : Fin k → Product n)
    (c : Certificate s k) : Bool :=
  decide (∀ i, (atoms i).compatible axes = true) &&
    CompactChamberTable.check (fun i => ((products i).spec atoms).expression)
      (fun i => ((products i).spec atoms).strict) c

theorem section_pos (axes : Fin s ↪ Fin 13) (atoms : Fin n → Spec s) (products : Fin k → Product n)
    (c : Certificate s k) (hc : check axes atoms products c = true)
    (hp : proofs axes (List.ofFn atoms)) : SectionFactorBudget.PositiveOnBudget axes c.sectionTable := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  have h (i : Fin n) : (atoms i).compatible axes = true ∧ (atoms i).Proof axes :=
    ⟨hc.1 i, (proofs_iff axes _).mp hp _ (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩
  let gs (i : Fin k) := (products i).spec atoms
  have hg (i : Fin k) : (gs i).compatible axes = true ∧ (gs i).Proof axes :=
    folded axes atoms h (products i).rest _ (h (products i).first)
  apply CheckedGenerator.section_pos axes gs c
  · simp only [CheckedGenerator.check, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun i => (hg i).1, hc.2⟩
  · apply (proofs_iff axes _).mpr
    intro g hg'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg'
    exact (hg i).2

end OMA.MDO4.CompactGeneratorProducts

namespace OMA.MDO4.CompactCoefficientExpressions

open scoped BigOperators

open SectionPolynomial (Term value)

open SectionExpression (Expr)

variable {s : ℕ}

private def mulTerm (a b : Term s) : Term s :=
  ⟨a.coefficient * b.coefficient, fun i => a.powers i + b.powers i⟩

private def mul (a b : List (Term s)) : List (Term s) :=
  a.flatMap fun t => b.map (mulTerm t)

private def negTerm (a : Term s) : Term s := ⟨-a.coefficient, a.powers⟩

def terms : Expr s → List (Term s)
  | .table l => l
  | .add a b => terms a ++ terms b
  | .mul a b => mul (terms a) (terms b)
  | .neg a => (terms a).map negTerm

section

variable {R : Type*} [CommRing R]

private def termValue (x : Fin s → R) (t : Term s) : R :=
  (t.coefficient : R) * ∏ i, x i ^ t.powers i

private theorem value_append (x : Fin s → R) (a b : List (Term s)) :
    value x (a ++ b) = value x a + value x b := by
  induction a with
  | nil => simp [value]
  | cons t a ih => simp only [List.cons_append, value, ih, add_assoc]

private theorem term_mul (x : Fin s → R) (a b : Term s) :
    termValue x (mulTerm a b) = termValue x a * termValue x b := by
  simp only [termValue, mulTerm, Int.cast_mul, pow_add, Finset.prod_mul_distrib]
  ring

private theorem value_row (x : Fin s → R) (a : Term s) (b : List (Term s)) :
    value x (b.map (mulTerm a)) = termValue x a * value x b := by
  induction b with
  | nil => simp [value]
  | cons t b ih =>
    change termValue x (mulTerm a t) + value x (b.map (mulTerm a)) =
      termValue x a * (termValue x t + value x b)
    rw [term_mul, ih, mul_add]

private theorem value_mul (x : Fin s → R) (a b : List (Term s)) :
    value x (mul a b) = value x a * value x b := by
  induction a with
  | nil => simp [mul, value]
  | cons t a ih =>
    change value x (b.map (mulTerm t) ++ mul a b) = (termValue x t + value x a) * value x b
    rw [value_append, value_row, ih, add_mul]

private theorem value_neg (x : Fin s → R) (l : List (Term s)) :
    value x (l.map negTerm) = -value x l := by
  induction l with
  | nil => simp [value]
  | cons t l ih =>
    change termValue x (negTerm t) + value x (l.map negTerm) = -(termValue x t + value x l)
    simp [termValue, negTerm, ih, add_comm]

@[simp] theorem value_terms (e : Expr s) (x : Fin s → R) : value x (terms e) = e.value x := by
  induction e <;> simp [terms, Expr.value, value_append, value_mul, value_neg, *]

end

end OMA.MDO4.CompactCoefficientExpressions

namespace OMA.MDO4.FiveFractionalBudget

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open CanonicalMatrixBudget (canonicalObstruction unitary_dcf)

open CanonicalCrossedBudget (unitary_dcf_other_singleton)

noncomputable section

private abbrev cost (U : Unitary4) := ordinaryCost (weight U)

private abbrev limit (U : Unitary4) := -expectation (weight U) exceptional

def singletonTotal {R : Type*} [CommRing R] (g : Fin 3) (b c : R) : R :=
  if g = 0 then b else if g = 1 then c else b+c

@[simp] theorem singletonTotal_zero {R : Type*} [CommRing R] (b c : R) :
    singletonTotal 0 b c = b := rfl

@[simp] theorem singletonTotal_one {R : Type*} [CommRing R] (b c : R) :
    singletonTotal 1 b c = c := rfl

@[simp] theorem singletonTotal_two {R : Type*} [CommRing R] (b c : R) :
    singletonTotal 2 b c = b+c := rfl

def spectralDff {R : Type*} [CommRing R] (a d e : R) : R :=
  1+a+(1+a+a^2)*(d+e)+(1+a-2*a^2)*d*e

private theorem singletonTotal_nonneg (g : Fin 3) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ singletonTotal g b c := by
  fin_cases g
  · exact hb
  · exact hc
  · exact add_nonneg hb hc

private theorem singleton_witness (U : Unitary4) (g : Fin 3) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ Y : ℝ, 0 ≤ Y ∧
      canonicalObstruction (weight U) ≤ Real.sqrt (cost U 0)*(Y+Real.sqrt (cost U 9)) ∧
      singletonTotal g b c*Y^2 ≤ b*cost U 3+c*cost U 4 := by
  have h3 := Real.sq_sqrt (ordinaryCost_nonneg U 3)
  have h4 := Real.sq_sqrt (ordinaryCost_nonneg U 4)
  fin_cases g
  · refine ⟨Real.sqrt (cost U 3), Real.sqrt_nonneg _, unitary_dcf U, ?_⟩
    change b*(Real.sqrt (cost U 3))^2 ≤ _
    rw [h3]
    exact le_add_of_nonneg_right (mul_nonneg hc (ordinaryCost_nonneg U 4))
  · refine ⟨Real.sqrt (cost U 4), Real.sqrt_nonneg _, unitary_dcf_other_singleton U, ?_⟩
    change c*(Real.sqrt (cost U 4))^2 ≤ _
    rw [h4]
    exact le_add_of_nonneg_left (mul_nonneg hb (ordinaryCost_nonneg U 3))
  · rcases le_total (cost U 3) (cost U 4) with hh | hh
    · refine ⟨Real.sqrt (cost U 3), Real.sqrt_nonneg _, unitary_dcf U, ?_⟩
      change (b+c)*(Real.sqrt (cost U 3))^2 ≤ _
      rw [h3]
      nlinarith only [mul_le_mul_of_nonneg_left hh hc]
    · refine ⟨Real.sqrt (cost U 4), Real.sqrt_nonneg _, unitary_dcf_other_singleton U, ?_⟩
      change (b+c)*(Real.sqrt (cost U 4))^2 ≤ _
      rw [h4]
      nlinarith only [mul_le_mul_of_nonneg_left hh hb]

private theorem reserve (U : Unitary4) {a s d e Y : ℝ} {θ : ℝ}
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hd : 0 ≤ d) (he : 0 ≤ e) (hY : 0 ≤ Y)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hV : 0 < s+θ*d)
    (hroot : canonicalObstruction (weight U) ≤ Real.sqrt (cost U 0)*(Y+Real.sqrt (cost U 9)))
    (h : a*cost U 0+s*Y^2+d*cost U 9+e*cost U 10 < limit U) :
    let u := 1-a*(s*(θ*d)/(s+θ*d))
    0 < u ∧ a*cost U 0+((1-θ)*d/u)*cost U 9+(e/u)*cost U 10 < limit U := by
  let τ := canonicalObstruction (weight U)
  let A := Real.sqrt (cost U 0)
  let F := Real.sqrt (cost U 9)
  let G := Real.sqrt (cost U 10)
  have hA := Real.sqrt_nonneg (cost U 0)
  have hF := Real.sqrt_nonneg (cost U 9)
  have hm₀ : A^2 = cost U 0 := Real.sq_sqrt (ordinaryCost_nonneg U 0)
  have hm₁ : F^2 = cost U 9 := Real.sq_sqrt (ordinaryCost_nonneg U 9)
  have hm₂ : G^2 = cost U 10 := Real.sq_sqrt (ordinaryCost_nonneg U 10)
  have hcost : a*A^2+s*Y^2+d*F^2+e*G^2 < 2*τ := by
    rw [hm₀,hm₁,hm₂]
    dsimp only [τ, canonicalObstruction]
    linarith only [h]
  have hτ : 0 < τ := by
    have hn : 0 ≤ a*A^2+s*Y^2+d*F^2+e*G^2 := by positivity
    linarith only [hcost,hn]
  have hA' : 0 < A := by
    rcases (show 0 ≤ A from hA).eq_or_lt with hz | hz
    · have hr : τ ≤ A*(Y+F) := hroot
      rw [← hz, zero_mul] at hr
      linarith only [hτ,hr]
    · exact hz
  let paid := s*(θ*d)/(s+θ*d)
  let R := s*Y^2+(θ*d)*F^2
  let S := ((1-θ)*d)*F^2+e*G^2
  have hpaid : 0 ≤ paid := div_nonneg (mul_nonneg hs (mul_nonneg hθ hd)) hV.le
  have hreserve : paid*τ^2 ≤ A^2*R :=
    SpectralOrbit.harmonic_root_budget hτ.le hA hY hF hs (mul_nonneg hθ hd) hV hroot
  have hθc : 0 ≤ 1-θ := sub_nonneg.mpr hθ1
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hsum : a*A^2+R+S < 2*τ := by dsimp only [R,S]; linarith only [hcost]
  obtain ⟨hu,hpart⟩ := SpectralOrbit.compress_by_mass_bound (sq_pos_of_pos hA')
    ha hpaid hS hreserve hsum
  let u := 1-a*paid
  have heq : (((1-θ)*d)/u)*cost U 9+(e/u)*cost U 10 = S/u := by
    rw [← hm₁, ← hm₂]
    dsimp only [S]
    ring
  have hfinal : a*cost U 0+(((1-θ)*d)/u)*cost U 9+(e/u)*cost U 10 < limit U := by
    rw [add_assoc, heq, ← hm₀]
    dsimp only [τ, canonicalObstruction] at hpart
    linarith only [hpart]
  exact ⟨hu,hfinal⟩

private theorem collapsed (U : Unitary4) (g : Fin 3) {a b c d e : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a*cost U 0+b*cost U 3+c*cost U 4+d*cost U 9+e*cost U 10 < limit U) :
    ∃ Y : ℝ, 0 ≤ Y ∧
      canonicalObstruction (weight U) ≤ Real.sqrt (cost U 0)*(Y+Real.sqrt (cost U 9)) ∧
      a*cost U 0+singletonTotal g b c*Y^2+d*cost U 9+e*cost U 10 < limit U := by
  obtain ⟨Y,hY,hroot,hbound⟩ := singleton_witness U g hb hc
  exact ⟨Y,hY,hroot,by linarith only [h,hbound]⟩

theorem merged_nonneg (U : Unitary4) (g : Fin 3) {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : a*cost U 0+b*cost U 3+c*cost U 4+d*cost U 9+e*cost U 10 < limit U) :
    0 ≤ FiveChamberCosts.joint a (singletonTotal g b c) d := by
  let s := singletonTotal g b c
  have hs : 0 ≤ s := singletonTotal_nonneg g hb hc
  by_cases hV : 0 < s+d
  · obtain ⟨Y,hY,hroot,hcost⟩ := collapsed U g hb hc h
    obtain ⟨hu,_⟩ := reserve U ha hs hd he hY (θ := 1) (by norm_num) (le_refl 1)
      (by simpa using hV) hroot hcost
    simp only [one_mul] at hu
    have hr : (s+d)*(1-a*(s*d/(s+d))) = FiveChamberCosts.joint a s d := by
      unfold FiveChamberCosts.joint
      field_simp [hV.ne']
    rw [← hr]
    exact (mul_pos hV hu).le
  · have hs0 : s = 0 := by linarith only [hs,hd,hV]
    have hd0 : d = 0 := by linarith only [hs,hd,hV]
    change 0 ≤ FiveChamberCosts.joint a s d
    simp [FiveChamberCosts.joint,hs0,hd0]

theorem shifted_pos (U : Unitary4) {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : a*cost U 0+b*cost U 3+c*cost U 4+d*cost U 9+e*cost U 10 < limit U) :
    0 < FiveChamberCosts.crossed d b (c+a) ∧ 0 < FiveChamberCosts.crossed d c (b+a) := by
  apply CanonicalCrossedBudget.unitary_shifted_ccf U a b c d ha hb hc hd
  unfold canonicalObstruction
  linarith only [h,mul_nonneg he (ordinaryCost_nonneg U 10)]

end

end OMA.MDO4.FiveFractionalBudget

namespace OMA.MDO4.SixChamberMergedCosts

open scoped BigOperators Matrix

open SectionExpression (Expr)

open FiveChamberCertificate (constant coordinate sub)

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost expectation exceptional)

open BudgetSymmetry (stabilizerUnitary)

variable {s : ℕ}

def labels : Fin 4 ↪ Fin 13 := ⟨![0,3,4,9], by decide +kernel⟩

def merged (f : Fin 4 → Fin s) : Expr s :=
  let s := .add (coordinate (f 1)) (coordinate (f 2))
  let d := coordinate (f 3)
  sub (.add s d) (.mul (.mul (coordinate (f 0)) s) d)

def shifted (flip : Bool) (f : Fin 4 → Fin s) : Expr s :=
  let a := coordinate (f 0)
  let b := coordinate (f (if flip then 2 else 1))
  let c := coordinate (f (if flip then 1 else 2))
  let e := coordinate (f 3)
  let one := constant 1
  .add (.mul (.add one b) (.add one (.add c a))) (.mul e (sub one (.mul b (.add c a))))

private theorem restrict_cost (U : Unitary4) (axes : Fin s ↪ Fin 13) (r : Fin 24)
    (f : Fin 4 ↪ Fin s) (hmap : ∀ i, ContactOrbitData.axis r (labels i) = axes (f i))
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    let V := stabilizerUnitary r U
    x (f 0)*ordinaryCost (weight V) 0+x (f 1)*ordinaryCost (weight V) 3+
      x (f 2)*ordinaryCost (weight V) 4+x (f 3)*ordinaryCost (weight V) 9 <
        -expectation (weight V) exceptional := by
  have h := SectionEmbedding.restrict_budget U r labels axes f hmap x hx hc
  rw [Fin.sum_univ_four] at h
  exact h

theorem merged_nonneg (U : Unitary4) (axes : Fin s ↪ Fin 13) (r : Fin 24)
    (f : Fin 4 ↪ Fin s) (hmap : ∀ i, ContactOrbitData.axis r (labels i) = axes (f i))
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    0 ≤ (merged f).value x := by
  have h := restrict_cost U axes r f hmap x hx hc
  have hp := FiveFractionalBudget.merged_nonneg (stabilizerUnitary r U) 2
    (hx (f 0)) (hx (f 1)) (hx (f 2)) (hx (f 3)) (le_refl (0 : ℝ))
    (by simpa only [zero_mul, add_zero] using h)
  simpa [merged, Expr.value, FiveChamberCosts.joint] using hp

theorem shifted_pos (U : Unitary4) (flip : Bool) (axes : Fin s ↪ Fin 13) (r : Fin 24)
    (f : Fin 4 ↪ Fin s) (hmap : ∀ i, ContactOrbitData.axis r (labels i) = axes (f i))
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    0 < (shifted flip f).value x := by
  have h := restrict_cost U axes r f hmap x hx hc
  obtain ⟨h₁,h₂⟩ := FiveFractionalBudget.shifted_pos (stabilizerUnitary r U)
    (hx (f 0)) (hx (f 1)) (hx (f 2)) (hx (f 3)) (le_refl (0 : ℝ))
    (by simpa only [zero_mul, add_zero] using h)
  cases flip
  · simpa [shifted, Expr.value, FiveChamberCosts.crossed] using h₁
  · simpa [shifted, Expr.value, FiveChamberCosts.crossed] using h₂

end OMA.MDO4.SixChamberMergedCosts

namespace OMA.MDO4.SixDisjointCosts

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open CanonicalMatrixBudget (canonicalObstruction unitary_dcf)

open CanonicalCrossedBudget (unitary_dff unitary_dcf_other_singleton)

open FiveFractionalBudget (singletonTotal singletonTotal_zero singletonTotal_one singletonTotal_two spectralDff)

open FiveChamberCosts (crossed)

noncomputable section

private abbrev cost (U : Unitary4) := ordinaryCost (weight U)

private abbrev limit (U : Unitary4) := -expectation (weight U) exceptional

private theorem group_nonneg (g : Fin 3) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ singletonTotal g b c := by
  fin_cases g
  · exact hb
  · exact hc
  · exact add_nonneg hb hc

private theorem singleton_root (U : Unitary4) (g : Fin 3) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ Y : ℝ, 0 ≤ Y ∧ canonicalObstruction (weight U) ≤ Real.sqrt (cost U 0)*(Y+Real.sqrt (cost U 9)) ∧
      singletonTotal g b c*Y^2 ≤ b*cost U 3+c*cost U 4 := by
  fin_cases g
  · refine ⟨Real.sqrt (cost U 3), Real.sqrt_nonneg _, unitary_dcf U, ?_⟩
    change singletonTotal 0 b c * _ ≤ _
    rw [singletonTotal_zero, Real.sq_sqrt (ordinaryCost_nonneg U 3)]
    exact le_add_of_nonneg_right (mul_nonneg hc (ordinaryCost_nonneg U 4))
  · refine ⟨Real.sqrt (cost U 4), Real.sqrt_nonneg _, unitary_dcf_other_singleton U, ?_⟩
    change singletonTotal 1 b c * _ ≤ _
    rw [singletonTotal_one, Real.sq_sqrt (ordinaryCost_nonneg U 4)]
    exact le_add_of_nonneg_left (mul_nonneg hb (ordinaryCost_nonneg U 3))
  · rcases le_total (cost U 3) (cost U 4) with h | h
    · refine ⟨Real.sqrt (cost U 3), Real.sqrt_nonneg _, unitary_dcf U, ?_⟩
      change singletonTotal 2 b c * _ ≤ _
      rw [singletonTotal_two, Real.sq_sqrt (ordinaryCost_nonneg U 3)]
      nlinarith only [mul_le_mul_of_nonneg_left h hc]
    · refine ⟨Real.sqrt (cost U 4), Real.sqrt_nonneg _, unitary_dcf_other_singleton U, ?_⟩
      change singletonTotal 2 b c * _ ≤ _
      rw [singletonTotal_two, Real.sq_sqrt (ordinaryCost_nonneg U 4)]
      nlinarith only [mul_le_mul_of_nonneg_left h hb]

private theorem dcf_third (U : Unitary4) :
    canonicalObstruction (weight U) ≤ Real.sqrt (cost U 0)*(Real.sqrt (cost U 5)+Real.sqrt (cost U 10)) := by
  let V := BudgetSymmetry.stabilizerUnitary 16 U
  have h := unitary_dcf V
  dsimp only [V, canonicalObstruction] at *
  simpa only [BudgetSymmetry.exceptional_stabilizer, BudgetSymmetry.ordinaryCost_stabilizer,
    show ContactOrbitData.axis 16 0 = 0 by decide +kernel,
    show ContactOrbitData.axis 16 3 = 5 by decide +kernel,
    show ContactOrbitData.axis 16 9 = 10 by decide +kernel] using h

theorem spectral_pos_of_crossed {a d e : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hbudget : 0 < crossed a d e) : 0 < spectralDff a d e := by
  unfold crossed at hbudget
  unfold spectralDff
  by_cases h₁ : a ≤ 1
  · have hd' : 0 ≤ 1+a-2*a^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 2*a+1 by positivity)]
    positivity
  let L := 2*(a+1)-(a-1)*(d+e)
  by_cases hL : 0 < L
  · have hq : 0 ≤ 2*a^2-a-1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h₁)))
        (show 0 ≤ 2*a+1 by positivity)]
    have hp := mul_pos hL (show 0 < (2*a+1)*(d+e)+2 by positivity)
    dsimp only [L] at hp
    nlinarith only [hp,mul_nonneg hq (sq_nonneg (d-e))]
  · have hp := mul_pos (show 0 < 2*a+1 by positivity) hbudget
    have hn := mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt hL)
    dsimp only [L] at hn
    nlinarith only [hp,hn]

def shiftedFactor {R : Type*} [CommRing R] (spectral : Bool) (a d e : R) : R :=
  if spectral then spectralDff a d e else crossed a d e

theorem shifted_pos (U : Unitary4) (g : Fin 3) (spectral : Bool) {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hcost : a*cost U 0+b*cost U 3+c*cost U 4+d*cost U 5+e*cost U 9+f*cost U 10 < limit U) :
    0 < shiftedFactor spectral a e (f+singletonTotal g b c) := by
  let A := Real.sqrt (cost U 0)
  let F := Real.sqrt (cost U 9)
  let G := Real.sqrt (cost U 10)
  let τ := canonicalObstruction (weight U)
  let s := singletonTotal g b c
  have hs := group_nonneg g hb hc
  obtain ⟨Y,hY,hroot,hYcost⟩ := singleton_root U g hb hc
  let T := min G Y
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hT : 0 ≤ T := le_min hG hY
  have hsA : A^2 = cost U 0 := Real.sq_sqrt (ordinaryCost_nonneg U 0)
  have hsF : F^2 = cost U 9 := Real.sq_sqrt (ordinaryCost_nonneg U 9)
  have hsG : G^2 = cost U 10 := Real.sq_sqrt (ordinaryCost_nonneg U 10)
  have hmatrix : 2*τ ≤ A^2+2*A*(F+T)+2*F*T := by
    rcases le_total G Y with hh | hh
    · rw [show T = G from min_eq_left hh, hsA]
      exact unitary_dff U
    · rw [show T = Y from min_eq_right hh]
      change τ ≤ A*(Y+F) at hroot
      nlinarith only [hroot,sq_nonneg A,mul_nonneg hF hY]
  have hfclip : f*T^2 ≤ f*cost U 10 := by
    rw [← hsG]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ hT hG).2 (min_le_left _ _)) hf
  have hsclip : s*T^2 ≤ b*cost U 3+c*cost U 4 :=
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hT hY).2 (min_le_right _ _)) hs).trans hYcost
  have hclip : a*A^2+e*F^2+(f+s)*T^2 < 2*τ := by
    rw [hsA,hsF]
    dsimp only [τ,canonicalObstruction]
    nlinarith only [hcost,hfclip,hsclip,mul_nonneg hd (ordinaryCost_nonneg U 5)]
  have hp : 0 < crossed a e (f+s) := SpectralOrbit.crossed_pair_cost_pos ha he (add_nonneg hf hs) hmatrix hclip
  cases spectral
  · exact hp
  · exact spectral_pos_of_crossed ha he (add_nonneg hf hs) hp

def disjointFactor {R : Type*} [CommRing R] (a s t e f n k : R) : R :=
  let V := k*s+n*e
  let W := k*t+n*f
  V*W-n*a*(s*e*W+t*f*V)

private theorem weighted_eq_zero {k n x y : ℝ} (hk : 0 < k) (hn : 0 < n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ¬0 < k*x+n*y) : x = 0 ∧ y = 0 := by
  have h₁ : k*x=0 := by linarith only [mul_nonneg hk.le hx,mul_nonneg hn.le hy,le_of_not_gt h]
  have h₂ : n*y=0 := by linarith only [mul_nonneg hk.le hx,mul_nonneg hn.le hy,le_of_not_gt h]
  exact ⟨(mul_eq_zero.mp h₁).resolve_left hk.ne', (mul_eq_zero.mp h₂).resolve_left hn.ne'⟩

theorem disjoint_nonneg (U : Unitary4) {a b c d e f n k : ℝ} (hn : 0 < n) (hnk : n ≤ k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hcost : a*cost U 0+b*cost U 3+c*cost U 4+d*cost U 5+e*cost U 9+f*cost U 10 < limit U) :
    0 ≤ disjointFactor a (b+c) d e f n k := by
  let s := b+c
  let V := k*s+n*e
  let W := k*d+n*f
  have hs : 0 ≤ s := add_nonneg hb hc
  have hk : 0 < k := hn.trans_le hnk
  by_cases hV : 0 < V
  swap
  · obtain ⟨hS,hE⟩ := weighted_eq_zero (x := s) hk hn hs he hV
    change 0 ≤ disjointFactor a s d e f n k
    simp [disjointFactor,hS,hE]
  by_cases hW : 0 < W
  swap
  · obtain ⟨hD,hF⟩ := weighted_eq_zero hk hn hd hf hW
    change 0 ≤ disjointFactor a s d e f n k
    simp [disjointFactor,hD,hF]
  let θ := n/k
  have hθ : 0 ≤ θ := div_nonneg hn.le hk.le
  have hθ₁ : θ ≤ 1 := (div_le_one hk).2 hnk
  have hVE : s+θ*e = V/k := by dsimp only [θ,V]; field_simp [hk.ne']
  have hWF : d+θ*f = W/k := by dsimp only [θ,W]; field_simp [hk.ne']
  have hVE' : 0 < s+θ*e := hVE.symm ▸ div_pos hV hk
  have hWF' : 0 < d+θ*f := hWF.symm ▸ div_pos hW hk
  let A := Real.sqrt (cost U 0)
  let F := Real.sqrt (cost U 9)
  let G := Real.sqrt (cost U 10)
  let Z := Real.sqrt (cost U 5)
  let τ := canonicalObstruction (weight U)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hZ : 0 ≤ Z := Real.sqrt_nonneg _
  obtain ⟨Y,hY,hroot,hYcost⟩ := singleton_root U 2 hb hc
  simp only [singletonTotal_two] at hYcost
  change τ ≤ A*(Y+F) at hroot
  have hroot' : τ ≤ A*(Z+G) := dcf_third U
  let R := s*Y^2+(θ*e)*F^2+d*Z^2+(θ*f)*G^2
  have hθe : θ*e ≤ e := mul_le_of_le_one_left he hθ₁
  have hθf : θ*f ≤ f := mul_le_of_le_one_left hf hθ₁
  have h : a*A^2+R < 2*τ := by
    dsimp only [A,F,G,Z,τ,R,canonicalObstruction]
    rw [Real.sq_sqrt (ordinaryCost_nonneg U 0), Real.sq_sqrt (ordinaryCost_nonneg U 9),
      Real.sq_sqrt (ordinaryCost_nonneg U 5), Real.sq_sqrt (ordinaryCost_nonneg U 10)]
    nlinarith only [hcost,hYcost,
      mul_le_mul_of_nonneg_right hθe (ordinaryCost_nonneg U 9),
      mul_le_mul_of_nonneg_right hθf (ordinaryCost_nonneg U 10)]
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hτ : 0 < τ := by linarith only [h,hR,mul_nonneg ha (sq_nonneg A)]
  have hA' : 0 < A := by
    rcases hA.eq_or_lt with heq | hp
    · rw [← heq,zero_mul] at hroot
      linarith only [hroot,hτ]
    · exact hp
  let paid := s*(θ*e)/(s+θ*e)+d*(θ*f)/(d+θ*f)
  have hp₁ := SpectralOrbit.harmonic_root_budget hτ.le hA hY hF hs (mul_nonneg hθ he) hVE' hroot
  have hp₂ := SpectralOrbit.harmonic_root_budget hτ.le hA hZ hG hd (mul_nonneg hθ hf) hWF' hroot'
  have hpaid : 0 ≤ paid := add_nonneg (div_nonneg (mul_nonneg hs (mul_nonneg hθ he)) hVE'.le)
    (div_nonneg (mul_nonneg hd (mul_nonneg hθ hf)) hWF'.le)
  have hh : paid*τ^2 ≤ A^2*R := by dsimp only [paid,R]; nlinarith only [hp₁,hp₂]
  have hu : 0 < 1-a*paid := (SpectralOrbit.compress_by_mass_bound (sq_pos_of_pos hA')
    ha hpaid (le_refl 0) hh (by simpa using h)).1
  have hid : V*W*(1-a*paid) = disjointFactor a s d e f n k := by
    change V*W*(1-a*paid) = V*W-n*a*(s*e*W+d*f*V)
    dsimp only [paid]
    rw [hVE,hWF]
    dsimp only [θ]
    field_simp [hV.ne',hW.ne',hk.ne']
  rw [← hid]
  exact (mul_pos (mul_pos hV hW) hu).le

end

end OMA.MDO4.SixDisjointCosts

namespace OMA.MDO4.CompactBudgetCosts

open CheckedGenerator (Spec)

open SectionExpression (Expr)

open FiveChamberCertificate (constant coordinate scale sub)

open ContactOrbitData (axis)

open BudgetSymmetry (stabilizerUnitary)

variable {s m : ℕ}

private def embedded (axes : Fin s ↪ Fin 13) (labels : Fin m ↪ Fin 13) (r : Fin 24)
    (f : Fin m → Fin s) (hf : ∀ i, axis r (labels i) = axes (f i)) : Fin m ↪ Fin s :=
  ⟨f, by
    intro i j hij
    apply labels.injective
    apply (axis r).injective
    rw [hf i, hf j, hij]⟩

@[simp] private theorem embedded_apply (axes : Fin s ↪ Fin 13) (labels : Fin m ↪ Fin 13)
    (r : Fin 24) (f : Fin m → Fin s) (hf : ∀ i, axis r (labels i) = axes (f i)) (i : Fin m) :
    embedded axes labels r f hf i = f i := rfl

def mergedSpec (f : Fin 4 → Fin s) : Spec s := .explicit (SixChamberMergedCosts.merged f) false

theorem merged_proof (axes : Fin s ↪ Fin 13) (r : Fin 24) (f : Fin 4 → Fin s)
    (hf : ∀ i, axis r (SixChamberMergedCosts.labels i) = axes (f i)) : (mergedSpec f).Proof axes := by
  intro U x hx hc
  exact SixChamberMergedCosts.merged_nonneg U axes r (embedded axes _ r f hf) hf x hx hc

def shiftedCCFSpec (flip : Bool) (f : Fin 4 → Fin s) : Spec s :=
  .explicit (SixChamberMergedCosts.shifted flip f) true

theorem shiftedCCF_proof (axes : Fin s ↪ Fin 13) (flip : Bool) (r : Fin 24) (f : Fin 4 → Fin s)
    (hf : ∀ i, axis r (SixChamberMergedCosts.labels i) = axes (f i)) : (shiftedCCFSpec flip f).Proof axes := by
  intro U x hx hc
  exact SixChamberMergedCosts.shifted_pos U flip axes r (embedded axes _ r f hf) hf x hx hc

private def shiftedExpr (spectral : Bool) (a b c : Expr s) : Expr s :=
  let one := constant 1
  let aa := Expr.mul a a
  if spectral then
    .add (.add one a)
      (.add (.mul (.add (.add one a) aa) (.add b c)) (.mul (.mul (sub (.add one a) (scale 2 aa)) b) c))
  else
    .add (.mul (.add one b) (.add one c)) (.mul a (sub one (.mul b c)))

private theorem shiftedExpr_value {R : Type*} [CommRing R] (spectral : Bool) (a b c : Expr s) (x : Fin s → R) :
    (shiftedExpr spectral a b c).value x = SixDisjointCosts.shiftedFactor spectral (a.value x) (b.value x) (c.value x) := by
  cases spectral <;>
    simp [shiftedExpr, SixDisjointCosts.shiftedFactor, FiveFractionalBudget.spectralDff, FiveChamberCosts.crossed,
      Expr.value, pow_two, add_assoc]

private def tableSpec (e : Expr s) (strict : Bool) : Spec s :=
  .explicit (.table (CompactCoefficientExpressions.terms e)) strict

private theorem tableSpec_proof {axes : Fin s ↪ Fin 13} {e : Expr s} {strict : Bool}
    (h : (Spec.explicit e strict).Proof axes) : (tableSpec e strict).Proof axes := by
  intro U x hx hc
  simpa only [tableSpec, Spec.Proof, Expr.value, CompactCoefficientExpressions.value_terms] using h U x hx hc

def disjointLabels : Fin 6 ↪ Fin 13 := ⟨![0, 3, 4, 5, 9, 10], by decide +kernel⟩

private def singletonExpr (g : Fin 3) (b c : Expr s) : Expr s :=
  if g = 0 then b else if g = 1 then c else .add b c

private theorem singletonExpr_value {R : Type*} [CommRing R] (g : Fin 3) (b c : Expr s)
    (x : Fin s → R) : (singletonExpr g b c).value x =
      FiveFractionalBudget.singletonTotal g (b.value x) (c.value x) := by
  by_cases h₀ : g = 0
  · simp [singletonExpr, FiveFractionalBudget.singletonTotal, h₀]
  by_cases h₁ : g = 1
  · simp [singletonExpr, FiveFractionalBudget.singletonTotal, h₁]
  · simp [singletonExpr, FiveFractionalBudget.singletonTotal, h₀, h₁, Expr.value]

def shiftedDFFSpec (g : Fin 3) (spectral : Bool) (f : Fin 6 → Fin s) : Spec s :=
  tableSpec (shiftedExpr spectral (coordinate (f 0)) (coordinate (f 4))
    (.add (coordinate (f 5)) (singletonExpr g (coordinate (f 1)) (coordinate (f 2))))) true

theorem shiftedDFF_proof (axes : Fin s ↪ Fin 13) (g : Fin 3) (spectral : Bool) (r : Fin 24)
    (f : Fin 6 → Fin s) (hf : ∀ i, axis r (disjointLabels i) = axes (f i)) :
    (shiftedDFFSpec g spectral f).Proof axes := by
  apply tableSpec_proof
  intro U x hx hc
  have h := SectionEmbedding.restrict_budget U r disjointLabels axes (embedded axes _ r f hf) hf x hx hc
  rw [Fin.sum_univ_six] at h
  simp only [Function.comp_apply, embedded_apply] at h
  simpa only [Spec.Proof, if_true, shiftedExpr_value, Expr.value, singletonExpr_value,
    FiveChamberCertificate.coordinate_value] using
    SixDisjointCosts.shifted_pos (stabilizerUnitary r U) g spectral
      (hx (f 0)) (hx (f 1)) (hx (f 2)) (hx (f 3)) (hx (f 4)) (hx (f 5)) h

private def disjointExpr (n k : ℤ) (a l r b c : Expr s) : Expr s :=
  let v := Expr.add (scale k l) (scale n b)
  let w := Expr.add (scale k r) (scale n c)
  sub (.mul v w) (.mul (scale n a) (.add (.mul (.mul l b) w) (.mul (.mul r c) v)))

private theorem disjointExpr_value {R : Type*} [CommRing R] (n k : ℤ) (a l r b c : Expr s)
    (x : Fin s → R) : (disjointExpr n k a l r b c).value x =
      SixDisjointCosts.disjointFactor (a.value x) (l.value x) (r.value x) (b.value x) (c.value x) n k := by
  simp [disjointExpr, SixDisjointCosts.disjointFactor, Expr.value]

def disjointSpec (n k : ℤ) (f : Fin 6 → Fin s) : Spec s :=
  tableSpec (disjointExpr n k (coordinate (f 0)) (.add (coordinate (f 1)) (coordinate (f 2)))
    (coordinate (f 3)) (coordinate (f 4)) (coordinate (f 5))) false

theorem disjoint_proof (axes : Fin s ↪ Fin 13) (n k : ℤ) (hn : 0 < n) (hnk : n ≤ k)
    (r : Fin 24) (f : Fin 6 → Fin s) (hf : ∀ i, axis r (disjointLabels i) = axes (f i)) :
    (disjointSpec n k f).Proof axes := by
  apply tableSpec_proof
  intro U x hx hc
  have h := SectionEmbedding.restrict_budget U r disjointLabels axes (embedded axes _ r f hf) hf x hx hc
  rw [Fin.sum_univ_six] at h
  simp only [Function.comp_apply, embedded_apply] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnk' : (n : ℝ) ≤ k := by exact_mod_cast hnk
  simpa only [Spec.Proof, Bool.false_eq_true, if_false, disjointExpr_value,
    Expr.value, FiveChamberCertificate.coordinate_value] using
    SixDisjointCosts.disjoint_nonneg (stabilizerUnitary r U) hn' hnk'
      (hx (f 0)) (hx (f 1)) (hx (f 2)) (hx (f 3)) (hx (f 4)) (hx (f 5)) h

end OMA.MDO4.CompactBudgetCosts

namespace OMA.MDO4.TripleSectionData

private def axisOrder (j : Fin 16) (i : Fin 3) : Fin 13 :=
  Fin.ofNat 13 ((0x943543a90b70970870a30930830730530430910710310210 >>> (4*(3*j.val+i.val))) % 16)

private theorem axisOrder_injective : ∀ j, Function.Injective (axisOrder j) := by
  decide +kernel

def axes (j : Fin 16) : Fin 3 ↪ Fin 13 := ⟨axisOrder j, axisOrder_injective j⟩

end OMA.MDO4.TripleSectionData

namespace OMA.MDO4.FiveSectionData

private def axisOrder (j : Fin 73) (i : Fin 5) : Fin 13 :=
  Fin.ofNat 13 ((0xb9873c9743b9743a97439874398543a7543975438754376543ba970cb870b9870a9870ca830c9830a9830ca730ba730c9730b9730a9730c8730b8730a873098730cb530c9530b9530a9530c7530b7530a75309753087530a9430c7430b7430a74309743087430a543095430854307543065430ba910c9710b9710a971098710ca310c9310b9310a9310a831098310a73109731087310963108631076310b4310a43109431074310543109721087210832107321043210 >>> (4*(5*j.val+i.val))) % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem axisOrder_injective : ∀ j, Function.Injective (axisOrder j) := by
  decide +kernel

def axes (j : Fin 73) : Fin 5 ↪ Fin 13 := ⟨axisOrder j, axisOrder_injective j⟩

end OMA.MDO4.FiveSectionData

namespace OMA.MDO4.PrincipalDense85Donors

open scoped BigOperators Matrix

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open SectionFactorBudget (PositiveOnBudget)

open SectionPolynomial (Term value)

open FiveFractionalBudget (spectralDff)

open FiveChamberCosts (joint)

def divisor86 : List (Term 3) := [⟨1, ![0, 0, 0]⟩,
    ⟨1, ![0, 0, 1]⟩,
    ⟨1, ![0, 1, 0]⟩,
    ⟨1, ![0, 1, 1]⟩,
    ⟨1, ![1, 0, 0]⟩,
    ⟨1, ![1, 0, 1]⟩,
    ⟨1, ![1, 1, 0]⟩,
    ⟨1, ![1, 1, 1]⟩,
    ⟨1, ![2, 0, 1]⟩,
    ⟨1, ![2, 1, 0]⟩,
    ⟨-2, ![2, 1, 1]⟩]

def divisor87 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨2, ![0, 0, 1, 0]⟩,
    ⟨2, ![0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0]⟩,
    ⟨1, ![0, 0, 2, 1]⟩,
    ⟨2, ![0, 1, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 1]⟩,
    ⟨2, ![0, 1, 1, 0]⟩,
    ⟨2, ![0, 1, 1, 1]⟩,
    ⟨1, ![0, 2, 0, 0]⟩,
    ⟨1, ![0, 2, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 1]⟩,
    ⟨2, ![1, 0, 1, 0]⟩,
    ⟨2, ![1, 0, 1, 1]⟩,
    ⟨1, ![1, 0, 2, 0]⟩,
    ⟨1, ![1, 0, 2, 1]⟩,
    ⟨2, ![1, 1, 0, 0]⟩,
    ⟨2, ![1, 1, 0, 1]⟩,
    ⟨1, ![1, 1, 1, 0]⟩,
    ⟨1, ![1, 1, 1, 1]⟩,
    ⟨-1, ![1, 1, 2, 0]⟩,
    ⟨-1, ![1, 1, 2, 1]⟩,
    ⟨1, ![1, 2, 0, 0]⟩,
    ⟨1, ![1, 2, 0, 1]⟩,
    ⟨-1, ![1, 2, 1, 0]⟩,
    ⟨-1, ![1, 2, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 1, 0]⟩,
    ⟨-1, ![2, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 2, 0]⟩,
    ⟨-2, ![2, 0, 2, 1]⟩,
    ⟨1, ![2, 1, 0, 1]⟩,
    ⟨1, ![2, 1, 1, 0]⟩,
    ⟨-1, ![2, 1, 1, 1]⟩,
    ⟨1, ![2, 1, 2, 1]⟩]

private theorem powersThree (a b c : ℕ) :
    let p : Fin 3 → ℕ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.elim0 : Fin 0 → ℕ)))
    p 0 = a ∧ p 1 = b ∧ p 2 = c := ⟨rfl,rfl,rfl⟩

private theorem powersFour (a b c d : ℕ) :
    let p : Fin 4 → ℕ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.elim0 : Fin 0 → ℕ))))
    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d := ⟨rfl,rfl,rfl,rfl⟩

private theorem value86 (x : Fin 3 → ℝ) : value x divisor86 = spectralDff (x 0) (x 1) (x 2) := by
  unfold spectralDff
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_three, powersThree]
  ring

theorem divisor86_pos : PositiveOnBudget (TripleSectionData.axes 13) divisor86 := by
  intro U x hx hc
  rw [Fin.sum_univ_three] at hc
  change x 0 * ordinaryCost (weight U) 0 + x 1 * ordinaryCost (weight U) 9 +
    x 2 * ordinaryCost (weight U) 10 < -expectation (weight U) exceptional at hc
  have h := FiveChamberCosts.dff_pos U (hx 0) (hx 1) (hx 2) hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, value86]
  exact SixDisjointCosts.spectral_pos_of_crossed (hx 0) (hx 1) (hx 2) h

private def first (a b c : ℝ) : ℝ := a^2*c+(1+a)*(1+b+c)-a*b*c

private def second (a c d : ℝ) : ℝ :=
  (a^2+a+1)*(c+d)+1+a+(1+a-2*a^2)*c*d

private def rowFactor (a b c d : ℝ) : ℝ :=
  let u := 1+a-a*c
  let T := (a^2+a+1)*c+a+1
  let L := a*(a-1)*c*(c-1)+2*c+a^2+2*a+2
  (1+c)*second a c d+b*((1+c)*u+T+d*L)+b^2*(1+d)*u

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem value87 (x : Fin 4 → ℝ) : value x divisor87 = rowFactor (x 0) (x 1) (x 2) (x 3) := by
  unfold rowFactor second
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_four, powersFour]
  ring

private theorem rowFactor_pos {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hB : 0 < first a b c) (hC : 0 < second a c d) :
    0 < rowFactor a b c d := by
  let T := (a^2+a+1)*c+a+1
  have hT : 0 < T := by dsimp only [T]; positivity
  have h : T*rowFactor a b c d = first a b c*((1+c)*second a c d+b*T*(1+d)) +
      b*a^2*c*d*(a*c-a-c-1)^2 := by
    simp only [T, rowFactor, first, second]
    ring
  have hp : 0 < T*rowFactor a b c d := by rw [h]; positivity
  exact (mul_pos_iff_of_pos_left hT).mp hp

theorem divisor87_pos : PositiveOnBudget (FourSectionData.axes 28) divisor87 := by
  intro U x hx hc
  rw [Fin.sum_univ_four] at hc
  let m := ordinaryCost (weight U)
  let t := -expectation (weight U) exceptional
  change x 0*m 0+x 1*m 3+x 2*m 9+x 3*m 10 < t at hc
  have hB : x 0*m 0+x 1*m 3+x 2*m 9 < t :=
    lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (hx 3) (ordinaryCost_nonneg U 10))) hc
  have hC : x 0*m 0+x 2*m 9+x 3*m 10 < t := by
    linarith only [hc,mul_nonneg (hx 1) (ordinaryCost_nonneg U 3)]
  have hDCF := FiveChamberCosts.dcf_nonneg U (hx 0) (hx 1) (hx 2) hB
  have hDFF := FiveChamberCosts.dff_pos U (hx 0) (hx 2) (hx 3) hC
  have f : 0 < first (x 0) (x 1) (x 2) := by
    rw [show first (x 0) (x 1) (x 2) =
      1+x 0+x 0*x 1+x 0*x 2+(x 0)^2*x 2+joint (x 0) (x 1) (x 2) from by
        unfold first joint
        ring]
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have hbase : 0 < 1+x 0+x 0*x 1+x 0*x 2+(x 0)^2*x 2 := by positivity
    exact add_pos_of_pos_of_nonneg hbase hDCF
  have g : 0 < second (x 0) (x 2) (x 3) := by
    have h := SixDisjointCosts.spectral_pos_of_crossed (hx 0) (hx 2) (hx 3) hDFF
    unfold second spectralDff at *
    nlinarith only [h]
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, value87]
  exact rowFactor_pos (hx 0) (hx 1) (hx 2) (hx 3) f g

namespace Faces

open SectionExpression (Expr)

open SectionEmbedding (liftTable)

open FiveChamberCertificate

open FiveChamberGenerators

open FiveSectionData (axes)

end Faces

end OMA.MDO4.PrincipalDense85Donors

namespace OMA.MDO4.OnePrincipalClosedLowerFactors

open SectionExpression (Expr)

open SectionPolynomial (Term)

open SectionFactorBudget (PositiveOnBudget)

open CompactChamberTable FiveChamberGenerators

namespace F4

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
def factor : List (Term 4) := OMA.MDO4.DisjointCoefficientTable.signed ![3,3,3,3] ![27,9,3,1] (-1) 3 (OMA.MDO4.DisjointCoefficientTable.positions 0x1905836ef7fb65f65f) 0x124904104a04c209a6820d06156d369a

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def projection14_4 : Fin 3 ↪ Fin 4 := ⟨![3,1,2], by decide +kernel⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def projection14_5 : Fin 4 ↪ Fin 4 := ⟨![0,1,2,3], by decide +kernel⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def projection14_6 : Fin 4 ↪ Fin 4 := ⟨![0,1,2,3], by decide +kernel⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def projection14_7 : Fin 4 ↪ Fin 4 := ⟨![0,1,2,3], by decide +kernel⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def generators : Fin 8 → Expr 4 := ![differenceSquare 0 1 1 1,differenceSquare 0 2 1 1,differenceSquare 1 3 1 1,differenceSquare 2 3 1 1,crossed projection14_4,SixChamberMergedCosts.merged projection14_5,SixChamberMergedCosts.shifted false projection14_6,SixChamberMergedCosts.shifted true projection14_7]

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def strict : Fin 8 → Bool := ![false,false,false,false,true,false,false,false]

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def certificate : Certificate 4 8 :=
  ⟨factor, [⟨240, ![0,0,0,0]⟩, ⟨28, ![0,0,0,1]⟩, ⟨64, ![0,0,1,0]⟩, ⟨8, ![0,0,1,1]⟩, ⟨52, ![0,1,0,0]⟩, ⟨20, ![0,1,0,1]⟩, ⟨8, ![1,0,0,1]⟩],
   ![[⟨5, ![1,0,1,3]⟩],
    [⟨5, ![1,1,0,3]⟩],
    [⟨20, ![1,0,0,1]⟩, ⟨8, ![2,0,1,1]⟩],
    [⟨8, ![2,1,0,1]⟩],
    OMA.MDO4.DisjointCoefficientTable.signed ![3,2,2,3] ![12,6,3,1] 4 8 (OMA.MDO4.DisjointCoefficientTable.positions 0x1922484d9) 0xc3ca070384c341038044cec,
    [⟨8, ![1,1,1,2]⟩, ⟨5, ![2,0,0,2]⟩],
    OMA.MDO4.DisjointCoefficientTable.signed ![2,3,2,3] ![18,6,3,1] 8 8 (OMA.MDO4.DisjointCoefficientTable.positions 0x1011b3c6) 0x1c000c2c0c2cb40c48e00064,
    OMA.MDO4.DisjointCoefficientTable.signed ![3,2,3,3] ![18,9,3,1] 8 8 (OMA.MDO4.DisjointCoefficientTable.positions 0x8000001190fe) 0x38a000380054d80c98], [], 0, ![3,3,3,3], 19⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private theorem checked : check generators strict certificate = true := by decide +kernel

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
theorem factor_pos : PositiveOnBudget (FourSectionData.axes 14) factor := by
  intro U x hx hc
  have h0 : 0 ≤ (generators 0).value x :=
    differenceSquare_nonneg x 0 1 1 1
  have h1 : 0 ≤ (generators 1).value x :=
    differenceSquare_nonneg x 0 2 1 1
  have h2 : 0 ≤ (generators 2).value x :=
    differenceSquare_nonneg x 1 3 1 1
  have h3 : 0 ≤ (generators 3).value x :=
    differenceSquare_nonneg x 2 3 1 1
  have h4 : 0 < (generators 4).value x :=
    ccf_pos U (FourSectionData.axes 14) 0 projection14_4 (by decide +kernel) x hx hc
  have h5 : 0 ≤ (generators 5).value x :=
    SixChamberMergedCosts.merged_nonneg U (FourSectionData.axes 14) 0 projection14_5 (by decide +kernel) x hx hc
  have h6 : 0 < (generators 6).value x :=
    SixChamberMergedCosts.shifted_pos U false (FourSectionData.axes 14) 0 projection14_6 (by decide +kernel) x hx hc
  have h7 : 0 < (generators 7).value x :=
    SixChamberMergedCosts.shifted_pos U true (FourSectionData.axes 14) 0 projection14_7 (by decide +kernel) x hx hc
  have hg (i : Fin 8) : 0 ≤ (generators i).value x := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4.le
    · exact h5
    · exact h6.le
    · exact h7.le
  have hs (i : Fin 8) (hi : strict i = true) : 0 < (generators i).value x := by
    fin_cases i
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · exact h4
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact section_pos _ _ _ checked x hx hg hs

end F4

namespace F5

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
def factor : List (Term 4) := OMA.MDO4.DisjointCoefficientTable.signed ![2,2,2,2] ![8,4,2,1] (-1) 2 (OMA.MDO4.DisjointCoefficientTable.positions 0x57d7) 0x2aa2aa

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def projection36_0 : Fin 3 ↪ Fin 4 := ⟨![3,1,2], by decide +kernel⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def generators : Fin 1 → Expr 4 := ![crossed projection36_0]

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def strict : Fin 1 → Bool := ![true]

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def certificate : Certificate 4 1 :=
  ⟨factor, [⟨1, ![0,0,0,0]⟩],
   ![[⟨1, ![0,0,0,0]⟩]], [], 0, ![1,1,1,1], 8⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private theorem checked : check generators strict certificate = true := by decide +kernel

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
theorem factor_pos : PositiveOnBudget (FourSectionData.axes 36) factor := by
  intro U x hx hc
  have h0 : 0 < (generators 0).value x :=
    ccf_pos U (FourSectionData.axes 36) 8 projection36_0 (by decide +kernel) x hx hc
  have hg (i : Fin 1) : 0 ≤ (generators i).value x := by
    fin_cases i
    exact h0.le
  have hs (i : Fin 1) (_ : strict i = true) : 0 < (generators i).value x := by
    fin_cases i
    exact h0
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact section_pos _ _ _ checked x hx hg hs

end F5

namespace F6

end F6

namespace F7

end F7

namespace F33

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
def factor : List (Term 4) := OMA.MDO4.DisjointCoefficientTable.signed ![3,2,2,2] ![8,4,2,1] (-1) 2 (OMA.MDO4.DisjointCoefficientTable.positions 0x27f5f) 0xa2aaaaa

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def projection17_0 : Fin 3 ↪ Fin 4 := ⟨![0,1,3], by decide +kernel⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def generators : Fin 1 → Expr 4 := ![dcf projection17_0]

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def strict : Fin 1 → Bool := ![false]

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def certificate : Certificate 4 1 :=
  ⟨factor, [⟨32, ![0,0,0,0]⟩],
   ![[⟨32, ![0,0,0,0]⟩]], [], 1, ![2,1,1,1], 13⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private theorem checked : check generators strict certificate = true := by decide +kernel

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
theorem factor_pos : PositiveOnBudget (FourSectionData.axes 17) factor := by
  intro U x hx hc
  have h0 : 0 ≤ (generators 0).value x :=
    dcf_nonneg U (FourSectionData.axes 17) 0 projection17_0 (by decide +kernel) x hx hc
  have hg (i : Fin 1) : 0 ≤ (generators i).value x := by
    fin_cases i
    exact h0
  have hs (i : Fin 1) (hi : strict i = true) : 0 < (generators i).value x := by
    fin_cases i
    change false = true at hi
    cases hi
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact section_pos _ _ _ checked x hx hg hs

end F33

end OMA.MDO4.OnePrincipalClosedLowerFactors

namespace OMA.MDO4.SixTwoSingletonCosts

open SpectralOrbit (Unitary4 crossed_pair_cost_pos)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open CanonicalMatrixBudget (canonicalObstruction)

private theorem clip_bound {τ A F G X : ℝ} (hF : 0 ≤ F) (hX : 0 ≤ X)
    (hpair : 2*τ ≤ A^2+2*A*(F+G)+2*F*G) (hsingle : τ ≤ A*(X+F)) :
    2*τ ≤ A^2+2*A*(F+min G X)+2*F*min G X := by
  rcases le_total G X with h | h
  · rwa [min_eq_left h]
  · rw [min_eq_right h]
    nlinarith only [hsingle, sq_nonneg A, mul_nonneg hF hX]

theorem shifted_dff_pos (U : Unitary4) (first second : Bool) {a c d f g : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hcost : let m := ordinaryCost (weight U)
      a*m 0+c*m 3+d*m 4+f*m 9+g*m 10 < -expectation (weight U) exceptional) :
    let H := g+(if first then c else 0)+(if second then d else 0)
    0 < (1+f)*(1+H)+a*(1-f*H) ∧
    0 < (a^2+a+1)*(f+H)+1+a+(1+a-2*a^2)*f*H := by
  let m := ordinaryCost (weight U)
  let τ := canonicalObstruction (weight U)
  let A := Real.sqrt (m 0)
  let X := Real.sqrt (m 3)
  let Y := Real.sqrt (m 4)
  let F := Real.sqrt (m 9)
  let G := Real.sqrt (m 10)
  let T := if first then min G X else G
  let Z := if second then min T Y else T
  let H := g+(if first then c else 0)+(if second then d else 0)
  have hm (i : Fin 13) : 0 ≤ m i := ordinaryCost_nonneg U i
  have hA : A^2 = m 0 := Real.sq_sqrt (hm 0)
  have hX : X^2 = m 3 := Real.sq_sqrt (hm 3)
  have hY : Y^2 = m 4 := Real.sq_sqrt (hm 4)
  have hF : F^2 = m 9 := Real.sq_sqrt (hm 9)
  have hG : G^2 = m 10 := Real.sq_sqrt (hm 10)
  have hnX : 0 ≤ X := Real.sqrt_nonneg _
  have hnY : 0 ≤ Y := Real.sqrt_nonneg _
  have hnF : 0 ≤ F := Real.sqrt_nonneg _
  have hnG : 0 ≤ G := Real.sqrt_nonneg _
  have hnT : 0 ≤ T := by
    cases first <;> simp [T,hnG,hnX]
  have hnZ : 0 ≤ Z := by
    cases second <;> simp [Z,hnT,hnY]
  have hTG : T ≤ G := by
    cases first <;> simp [T]
  have hZT : Z ≤ T := by
    cases second <;> simp [Z]
  have hpair : 2*τ ≤ A^2+2*A*(F+G)+2*F*G := by
    rw [hA]
    exact CanonicalCrossedBudget.unitary_dff U
  have hT : 2*τ ≤ A^2+2*A*(F+T)+2*F*T := by
    cases first
    · exact hpair
    · exact clip_bound hnF hnX hpair (CanonicalMatrixBudget.unitary_dcf U)
  have hZ : 2*τ ≤ A^2+2*A*(F+Z)+2*F*Z := by
    cases second
    · exact hT
    · exact clip_bound hnF hnY hT (CanonicalCrossedBudget.unitary_dcf_other_singleton U)
  have hcut (q R : ℝ) (hq : 0 ≤ q) (hqn : Z ≤ R) : q*Z^2 ≤ q*R^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnZ hqn 2) hq
  have hG' : g*Z^2 ≤ g*m 10 := by
    rw [← hG]
    exact hcut g G hg (hZT.trans hTG)
  have hX' : (if first then c else 0)*Z^2 ≤ c*m 3 := by
    cases first
    · simpa using mul_nonneg hc (hm 3)
    · rw [← hX]
      exact hcut c X hc (hZT.trans (min_le_right G X))
  have hY' : (if second then d else 0)*Z^2 ≤ d*m 4 := by
    cases second
    · simpa using mul_nonneg hd (hm 4)
    · rw [← hY]
      exact hcut d Y hd (min_le_right T Y)
  have hτ : -expectation (weight U) exceptional = 2*τ := by
    dsimp [τ, canonicalObstruction]
    ring
  have hcost' : a*A^2+f*F^2+H*Z^2 < 2*τ := by
    rw [hA,hF,← hτ]
    dsimp only [H]
    simp only [add_mul]
    linarith only [hcost,hG',hX',hY']
  have hH : 0 ≤ H := by cases first <;> cases second <;> simp [H] <;> positivity
  have hδ := crossed_pair_cost_pos ha hf hH hZ hcost'
  have hΨ := ThreeAxisPositivity.dff_factor_pos ha hf hH hδ
  refine ⟨hδ,?_⟩
  change 0 < (a^2+a+1)*(f+H)+1+a+(1+a-2*a^2)*f*H
  nlinarith only [hΨ]

end OMA.MDO4.SixTwoSingletonCosts

namespace OMA.MDO4.OnePrincipalFractionalFactor37

open scoped Matrix

open SectionExpression (Expr)

open SectionPolynomial (Term)

open SectionFactorBudget (PositiveOnBudget)

open CompactChamberTable FiveChamberGenerators

open FiveChamberCertificate (coordinate constant sub scale)

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost expectation exceptional)

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def projected (spectral both : Bool) : Expr 5 :=
  let a := coordinate 0
  let d := coordinate 3
  let h := if both then .add (.add (coordinate 4) (coordinate 1)) (coordinate 2) else coordinate 4
  let one := constant 1
  let aa := .mul a a
  if spectral then
    .add (.add (.mul (.add (.add aa a) one) (.add d h)) (.add one a))
      (.mul (.mul (sub (.add one a) (scale 2 aa)) d) h)
  else
    .add (.mul (.add one d) (.add one h)) (.mul a (sub one (.mul d h)))

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private theorem projected_pos (spectral both : Bool) (U : Unitary4) (x : Fin 5 → ℝ)
    (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (FiveSectionData.axes 37 i)) < -expectation (weight U) exceptional) :
    0 < (projected spectral both).value x := by
  have hc' : let m := ordinaryCost (weight U)
      x 0*m 0+x 1*m 3+x 2*m 4+x 3*m 9+x 4*m 10 < -expectation (weight U) exceptional := by
    rw [Fin.sum_univ_five] at hc
    exact hc
  have h := SixTwoSingletonCosts.shifted_dff_pos U both both (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) hc'
  cases spectral <;> cases both
  · simpa [projected, Expr.value, add_assoc] using h.1
  · simpa [projected, Expr.value, add_assoc] using h.1
  · simpa [projected, Expr.value, pow_two, add_assoc] using h.2
  · simpa [projected, Expr.value, pow_two, add_assoc] using h.2

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
def factor : List (Term 5) := OMA.MDO4.DisjointCoefficientTable.signed ![3,3,3,3,2] ![54,18,6,2,1] (-2) 3 (OMA.MDO4.DisjointCoefficientTable.positions 0x1eb80bbe00f3cfcff3fffcf3c33ff3c33ff) 0x4b6cb6cb6196c96c96c96dbb496e425b25b91b91b25b2646c99096f69246e491b91b

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def atom0 : Expr 5 := differenceSquare 1 2 1 1

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def atom1 : Expr 5 := differenceSquare 1 4 1 1

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def atom2 : Expr 5 := differenceSquare 2 4 1 1

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def atom3 : Expr 5 := differenceSquare 3 4 1 1

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def projection37_4 : Fin 3 ↪ Fin 5 := ⟨![0,1,3], by decide +kernel⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def atom4 : Expr 5 := dcf projection37_4

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def projection37_5 : Fin 3 ↪ Fin 5 := ⟨![0,2,3], by decide +kernel⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def atom5 : Expr 5 := dcf projection37_5

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def projection37_6 : Fin 3 ↪ Fin 5 := ⟨![0,3,4], by decide +kernel⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def atom6 : Expr 5 := crossed projection37_6

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def projection37_7 : Fin 3 ↪ Fin 5 := ⟨![3,1,2], by decide +kernel⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def atom7 : Expr 5 := crossed projection37_7

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def projection37_8 : Fin 4 ↪ Fin 5 := ⟨![0,1,2,3], by decide +kernel⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def atom8 : Expr 5 := SixChamberMergedCosts.merged projection37_8

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def projection37_9 : Fin 4 ↪ Fin 5 := ⟨![0,1,2,3], by decide +kernel⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def atom9 : Expr 5 := SixChamberMergedCosts.shifted false projection37_9

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def projection37_10 : Fin 4 ↪ Fin 5 := ⟨![0,1,2,3], by decide +kernel⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def atom10 : Expr 5 := SixChamberMergedCosts.shifted true projection37_10

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def atom11 : Expr 5 := projected true false

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def atom12 : Expr 5 := projected true true

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def atom13 : Expr 5 := projected false true

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def generators : Fin 22 → Expr 5 := ![atom0,atom1,atom2,atom3,atom4,atom5,atom6,atom7,atom8,atom9,atom10,atom11,atom12,.mul atom4 atom6,.mul atom5 atom6,.mul atom6 atom8,.mul atom6 atom9,.mul atom6 atom10,.mul atom7 atom13,.mul atom8 atom13,.mul atom9 atom11,.mul atom10 atom11]

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def strict : Fin 22 → Bool := ![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false]

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def certificate : Certificate 5 22 :=
  ⟨factor, OMA.MDO4.DisjointCoefficientTable.signed ![2,2,2,1,2] ![8,4,2,2,1] 20 7 (OMA.MDO4.DisjointCoefficientTable.positions 0x173f) 0x60c419002800a0a64,
   ![[⟨16, ![3,0,0,2,0]⟩],
    [⟨32, ![3,0,1,1,0]⟩],
    [⟨7, ![3,1,0,1,0]⟩],
    [⟨14, ![1,1,2,0,0]⟩, ⟨14, ![1,2,1,0,0]⟩, ⟨12, ![2,0,0,0,0]⟩, ⟨12, ![3,0,0,0,0]⟩],
    [⟨6, ![1,1,0,1,0]⟩],
    [⟨6, ![1,0,1,1,0]⟩],
    [⟨20, ![1,0,1,1,1]⟩, ⟨20, ![1,1,0,1,1]⟩, ⟨48, ![2,0,0,1,1]⟩],
    OMA.MDO4.DisjointCoefficientTable.signed ![3,2,2,1,3] ![12,6,3,3,1] 4 8 (OMA.MDO4.DisjointCoefficientTable.positions 0x3200d81f8) 0x3c0000c06e087a246c38246c38,
    [⟨34, ![1,1,1,0,1]⟩, ⟨6, ![1,1,1,0,2]⟩, ⟨16, ![2,0,1,1,0]⟩, ⟨16, ![2,1,0,1,0]⟩, ⟨32, ![2,1,1,1,0]⟩],
    OMA.MDO4.DisjointCoefficientTable.signed ![3,3,2,2,3] ![36,12,6,3,1] 16 8 (OMA.MDO4.DisjointCoefficientTable.positions 0x803000c31c60001c71c3000) 0x100c00101010101eb688241804402c04402c18346e202c,
    OMA.MDO4.DisjointCoefficientTable.signed ![3,2,3,2,3] ![36,18,6,3,1] 16 8 (OMA.MDO4.DisjointCoefficientTable.positions 0x23000000c70031801c70070c0) 0x100c0010101eb6881010241804402c18ec6204402c202c,
    [⟨108, ![1,0,0,1,0]⟩, ⟨10, ![1,1,1,0,1]⟩],
    [⟨28, ![1,0,0,1,1]⟩, ⟨16, ![1,0,1,0,1]⟩, ⟨16, ![1,1,0,0,1]⟩],
    [⟨26, ![1,1,0,0,0]⟩],
    [⟨26, ![1,0,1,0,0]⟩],
    [⟨12, ![1,0,0,0,0]⟩, ⟨6, ![1,0,0,0,1]⟩],
    [⟨60, ![0,1,0,0,0]⟩, ⟨20, ![0,1,0,0,1]⟩],
    [⟨60, ![0,0,1,0,0]⟩, ⟨20, ![0,0,1,0,1]⟩],
    [⟨12, ![1,0,0,0,1]⟩],
    [⟨6, ![1,0,0,0,1]⟩],
    [⟨60, ![0,0,0,0,0]⟩, ⟨20, ![0,0,0,0,1]⟩],
    [⟨60, ![0,0,0,0,0]⟩, ⟨20, ![0,0,0,0,1]⟩]], [], 0, ![3,3,3,3,2], 28⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private theorem checked : check generators strict certificate = true := by decide +kernel

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
theorem factor_pos : PositiveOnBudget (FiveSectionData.axes 37) factor := by
  intro U x hx hc
  have h0 : 0 ≤ atom0.value x :=
    differenceSquare_nonneg x 1 2 1 1
  have h1 : 0 ≤ atom1.value x :=
    differenceSquare_nonneg x 1 4 1 1
  have h2 : 0 ≤ atom2.value x :=
    differenceSquare_nonneg x 2 4 1 1
  have h3 : 0 ≤ atom3.value x :=
    differenceSquare_nonneg x 3 4 1 1
  have h4 : 0 ≤ atom4.value x :=
    dcf_nonneg U (FiveSectionData.axes 37) 0 projection37_4 (by decide +kernel) x hx hc
  have h5 : 0 ≤ atom5.value x :=
    dcf_nonneg U (FiveSectionData.axes 37) 6 projection37_5 (by decide +kernel) x hx hc
  have h6 : 0 < atom6.value x :=
    dff_pos U (FiveSectionData.axes 37) 0 projection37_6 (by decide +kernel) x hx hc
  have h7 : 0 < atom7.value x :=
    ccf_pos U (FiveSectionData.axes 37) 0 projection37_7 (by decide +kernel) x hx hc
  have h8 : 0 ≤ atom8.value x :=
    SixChamberMergedCosts.merged_nonneg U (FiveSectionData.axes 37) 0 projection37_8 (by decide +kernel) x hx hc
  have h9 : 0 < atom9.value x :=
    SixChamberMergedCosts.shifted_pos U false (FiveSectionData.axes 37) 0 projection37_9 (by decide +kernel) x hx hc
  have h10 : 0 < atom10.value x :=
    SixChamberMergedCosts.shifted_pos U true (FiveSectionData.axes 37) 0 projection37_10 (by decide +kernel) x hx hc
  have h11 : 0 < atom11.value x :=
    projected_pos true false U x hx hc
  have h12 : 0 < atom12.value x :=
    projected_pos true true U x hx hc
  have h13 : 0 < atom13.value x :=
    projected_pos false true U x hx hc
  have hg (i : Fin 22) : 0 ≤ (generators i).value x := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6.le
    · exact h7.le
    · exact h8
    · exact h9.le
    · exact h10.le
    · exact h11.le
    · exact h12.le
    · exact mul_nonneg h4 h6.le
    · exact mul_nonneg h5 h6.le
    · exact mul_nonneg h6.le h8
    · exact mul_nonneg h6.le h9.le
    · exact mul_nonneg h6.le h10.le
    · exact mul_nonneg h7.le h13.le
    · exact mul_nonneg h8 h13.le
    · exact mul_nonneg h9.le h11.le
    · exact mul_nonneg h10.le h11.le
  have hs (i : Fin 22) (hi : strict i = true) : 0 < (generators i).value x := by
    fin_cases i
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · exact mul_pos h9 h11
    · change false = true at hi
      cases hi
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact section_pos _ _ _ checked x hx hg hs

end OMA.MDO4.OnePrincipalFractionalFactor37

namespace OMA.MDO4.CanonicalContactNormalization

open scoped BigOperators Matrix

open BlockGapCoordinates (blockSets blockIndicatorInt exceptional exceptionalInt ordinary ordinaryCost expectation)

open BlockGapRelabel (Mat permutationEquiv rankTwoGap relabelUnitary)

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

namespace OMA.MDO4.PrincipalCrossedCover

open scoped BigOperators

open BudgetSymmetry (BudgetOn)

open CanonicalContactNormalization (mean_ray)

open ContactOrbitData (axis)

open PrincipalPairClosed (rawGap_iff)

open SevenContactTarget (positiveSupport)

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

private theorem code_testBit (S : Finset (Fin 13)) (j : ℕ) :
    (code S).testBit j = true ↔ j ∈ S.map reverseIndex := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, code_bitIndices]

theorem closed_code_iff (S T : Finset (Fin 13)) : code S &&& code T = code S ↔ S ⊆ T := by
  constructor
  · intro h i hi
    have hs := (code_testBit S (reverseIndex i)).mpr (Finset.mem_map_of_mem _ hi)
    have ht := congrArg (fun m : ℕ => m.testBit (reverseIndex i)) h
    simp only [Nat.testBit_land, hs, Bool.true_and] at ht
    obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp ((code_testBit T _).mp ht)
    exact reverseIndex.injective hji ▸ hj
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_land]
    cases hb : (code S).testBit j with
    | false => rfl
    | true =>
      have ht := (code_testBit T j).mpr (Finset.map_subset_map.mpr h ((code_testBit S j).mp hb))
      simp only [ht, Bool.and_self]

def inClosed (m : ℕ) (closed : List ℕ) : Prop := ∃ t ∈ closed, m &&& t = m

end OMA.MDO4.PrincipalCrossedCover

namespace OMA.MDO4.SixSectionData

private def axisOrder (j : Fin 103) (i : Fin 6) : Fin 13 :=
  Fin.ofNat 13 ((0xcba987ba9873ca9743ba9743b98743a98743b98543ca7543c97543b97543a87543987543976543876543cb9870ba9870ca9830ca9730ba9730cb8730ca8730ba8730c98730b98730a98730cb9530ca9530ba9530cb7530ca7530ba7530c97530b97530a97530c87530b87530987530ca7430ba7430c97430b97430a97430b87430a87430987430a95430b85430a85430985430c75430b75430a75430975430875430965430765430cba910ba9710b98710a98710ca9310ba9310ca8310c98310b98310a98310ca7310c97310b97310a97310a87310987310c96310b96310a96310986310976310876310cb4310ba4310b94310a94310c74310b74310a74310974310874310a54310954310854310754310054316c97210b97210987210a83210a73210973210873210a43210943210743210043215 >>> (4*(6*j.val+i.val))) % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem axisOrder_injective : ∀ j, Function.Injective (axisOrder j) := by
  decide +kernel

def axes (j : Fin 103) : Fin 6 ↪ Fin 13 := ⟨axisOrder j, axisOrder_injective j⟩

private def row57 : List (SectionPolynomial.Term 6) := OMA.MDO4.DisjointCoefficientTable.signed ![3,4,4,4,3,3] ![576,144,36,9,3,1] (-4) 6 (OMA.MDO4.DisjointCoefficientTable.positions 0x289cee00069fd6e000697dae00000000000069fd6e001eafc2e003ebfd6e000000000000697dae003ebfd6e007ab9dee0000000000082c3e3f0082c3e3f0082c3e3f0082c3e3f0183dbfff0597dee3f0597dffc70082c3e3f0597dee3f0d8fc7e3f2dbfdfe3f0082c3e3f0597dffc72dbfdfe3f6ddb5b7ff0082c3e3f0082c3e3f0082c3e3f0080c0e070082c3e3f0496ddfff0496dffff0486c7e3f0082c3e3f0496dffff24b6ffe3f24b6fffff0080c0e070486c7e3f24b6fffff24b6fffff) 0x51431851830c31451431861430c32062050c21861831451430c61461450c51450c61850c30c818814308618614508820314208c20c0082080c51431860c31830c81880c50861860c51450c31851851431451431450c61830c60c32062031421861850c51451430861851820c50c51451431870821481c308314614608828000630a0800862061431870821481c30831461450c61c20852070c20c51850c90833131450002174c51850800893891822c31c708e6430c51497990c20cb48b1831c31c80c83420851c618f3430831ca1c608828000630a0800862061822c31c708e6430c51497990c20cb48b08a00c08a50031c19448881c20c20c50c1422021c51821cf0863451453ce14e3472871ca1c50c61c20852070c20c51851831c31c80c83420851c618f3430831ca1c50880871460873c218d14514f38538d1ca1c72870c50860c50c708a0c71c728a1c71461462061461450c61c20852070c20c51851c228d0001d03420021ca1c70ca34208740d0c20c72871461c520714614708a34000740d08008728718d0c81967c208608da1f0c20c200235634834330e59f08221030da1f0c20c62063563461c828a34630a1d03462061ca1c70ca34208740d0c20c728720d0cc3967c208840c3687c308318818d58d14c3461946d67c518532268da1f2d22cd58d1481c61cc40a34520721440740d1461483081ca1c51871481c518518720a28d18c28740d1881872871481c61cc40a34520721440740d1461483081ca1c518518720a1871481c630a1481c5185188185185

def terms (j : Fin 103) : List (SectionPolynomial.Term 6) :=
  if j = 57 then row57 else []

end OMA.MDO4.SixSectionData

namespace OMA.MDO4.PrincipalCrossedGroups

open scoped BigOperators Matrix

open BlockGapCoordinates (ordinaryCost)

open BlockGapRelabel (Mat)

open BudgetSymmetry (BudgetOn)

open CanonicalContactNormalization (mean_ray ray)

open PrincipalCrossedCover (code closed_code_iff inClosed)

open PrincipalPairClosed (RawGap rawGap_iff)

open SectionSupportTable (activeSet)

open SevenContactTarget (positiveSupport)

open SixSectionData (axes)

open SpectralOrbit (Unitary4)

def rowCodes (rows : List (Fin 103)) : List ℕ :=
  rows.map fun j => code (activeSet (axes j))

theorem closed_of_rows (rows : List (Fin 103))
    (check : ∀ j ∈ rows, ∀ T ⊆ activeSet (axes j), BudgetOn T)
    {S : Finset (Fin 13)} (hs : inClosed (code S) (rowCodes rows)) : BudgetOn S := by
  obtain ⟨m, hm, hsm⟩ := hs
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
  exact check j hj S ((closed_code_iff _ _).mp hsm)

def RawBudget (family : Finset (Fin 13) → Prop) : Prop :=
  ∀ (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 → 0 < μ → (∀ i, 0 ≤ x i) → RawGap A M μ x →
    (∑ s, ray s * weight V s) < 0 → family (positiveSupport x) →
    -(∑ s, ray s * weight V s) ≤ ∑ i, x i * ordinaryCost (weight V) i

theorem raw_of_budget (family : Finset (Fin 13) → Prop)
    (check : ∀ S, family S → BudgetOn S) : RawBudget family := by
  intro V A M μ x hA hμ hx hg hn hs
  have hb := check _ hs V A M μ x hA hμ hx ((rawGap_iff ..).mp hg) rfl ((mean_ray V).symm ▸ hn)
  rwa [mean_ray] at hb

end OMA.MDO4.PrincipalCrossedGroups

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

def diamond (s t a b : ι) : Four ι := ![s,t,a,b]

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

theorem budgetOn_of_nonzero (axes : Fin s ↪ Fin 13) {S : Finset (Fin 13)}
    (hs : S ⊆ Finset.univ.map axes) {q : (Fin s → ℝ) → ℝ} (hid : SectionIdentity axes q)
    (hn : ∀ (U : Unitary4) (y : Fin s → ℝ), (∀ a, 0 ≤ y a) → (∀ a, axes a ∈ S → 0 < y a) →
      (∑ a, y a*ordinaryCost (weight U) (axes a)) < -expectation (weight U) exceptional →
      q y ≠ 0) : BudgetOn S := by
  intro U A M μ x hA hμ hx hg hsupport _
  apply le_of_not_gt
  intro hc
  have hsub := hsupport.symm ▸ hs
  rw [restrict_sum axes x hx hsub] at hc
  have hy (a : Fin s) (ha : axes a ∈ S) : 0 < x (axes a) :=
    (Finset.mem_filter.mp (hsupport.symm ▸ ha : axes a ∈ positiveSupport x)).2
  exact hn U (x ∘ axes) (fun a => hx (axes a)) hy hc (zero_of_realized axes hid A hA M μ hμ x hx hsub hg)

theorem budgetOn_of_positive_terms (axes : Fin s ↪ Fin 13) {S : Finset (Fin 13)}
    (hs : S ⊆ Finset.univ.map axes) (terms : List (Term s))
    (hid : SectionIdentity axes (fun y => value y terms))
    (hp : SectionFactorBudget.PositiveOnBudget axes terms) : BudgetOn S := by
  apply budgetOn_of_nonzero axes hs hid
  intro U y hy _ hc
  simpa only [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] using (hp U y hy hc).ne'

end OMA.MDO4.GaleNumeratorBudget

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

namespace OMA.MDO4.GaleNumeratorSection.Six.Peeling

open scoped Matrix

open SixSectionData (axes terms)

def weights : Fin 2 → Fin 7 → ℕ :=
  ![![1181,1476,331,1026,167,636,0], ![678,1142,788,1186,773,1354,0]]

def comparisonCheck (j : Fin 103) (r : Fin 2) : Bool :=
  fastCheck (axes j) (terms j) (weights r) bits

end OMA.MDO4.GaleNumeratorSection.Six.Peeling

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

namespace OMA.MDO4.PrincipalCrossedSectionChecks

open BudgetSymmetry (BudgetOn)

open GaleNumeratorBudget (SectionIdentity)

open GaleNumeratorSection.Six (boundsCheck identity_of_subset_checks)

open GaleNumeratorSection.Six.Peeling (comparisonCheck)

open SectionFactorBudget (PositiveOnBudget)

open SectionSupportTable (activeSet)

open SixSectionData (axes terms)

private theorem last_weight_zero (i : Fin 2) : GalePeelingCheck.weights i (Fin.last 6) = 0 := by
  fin_cases i <;> decide +kernel

theorem identity (j : Fin 103) (hb : boundsCheck j = true) (hc : ∀ i, comparisonCheck j i = true) :
    SectionIdentity (axes j) (fun x => SectionPolynomial.value x (terms j)) :=
  identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets last_weight_zero j hb hc

theorem closed (j : Fin 103) (hb : boundsCheck j = true) (hc : ∀ i, comparisonCheck j i = true)
    (hp : PositiveOnBudget (axes j) (terms j)) {S : Finset (Fin 13)} (hS : S ⊆ activeSet (axes j)) :
    BudgetOn S :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes j) hS (terms j) (identity j hb hc) hp

end OMA.MDO4.PrincipalCrossedSectionChecks

namespace OMA.MDO4.OnePrincipalClosedDisjoint57

open scoped Matrix

open SectionExpression (Expr)

open CompactChamberTable FiveChamberGenerators

open SectionFactorBudget (PositiveOnBudget)

open SixSectionData (axes terms)

open BudgetSymmetry (BudgetOn)

open GaleNumeratorSection.Six (boundsCheck)

open GaleNumeratorSection.Six.Peeling (comparisonCheck)

open PrincipalCrossedCover (code inClosed)

open PrincipalCrossedGroups (RawBudget rowCodes closed_of_rows raw_of_budget)

open SectionSupportTable (activeSet)

open CheckedGenerator (Spec Donor)

open CompactBudgetCosts

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def donor9 : Donor 3 := ⟨TripleSectionData.axes 13, PrincipalDense85Donors.divisor86⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def donor10 : Donor 4 := ⟨FourSectionData.axes 14, OnePrincipalClosedLowerFactors.F4.factor⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def donor11 : Donor 4 := ⟨FourSectionData.axes 28, PrincipalDense85Donors.divisor87⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def donor14 : Donor 5 := ⟨FiveSectionData.axes 37, OnePrincipalFractionalFactor37.factor⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def donor33 : Donor 4 := ⟨FourSectionData.axes 17, OnePrincipalClosedLowerFactors.F33.factor⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def donor37 : Donor 4 := ⟨FourSectionData.axes 36, OnePrincipalClosedLowerFactors.F5.factor⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def atoms : Fin 28 → Spec 6 := ![
    .square 1 2 1 1,
    .square 4 5 1 1,
    .dcf 16 ![0,3,5],
    .dff 0 ![0,4,5],
    shiftedCCFSpec false ![0,1,2,4],
    shiftedCCFSpec true ![0,1,2,4],
    .lift 0 ![0,4,5] donor9,
    .lift 0 ![0,1,2,4] donor10,
    .lift 0 ![0,1,4,5] donor11,
    .lift 6 ![0,2,4,5] donor11,
    .lift 16 ![0,3,5,4] donor11,
    .lift 0 ![0,1,2,4,5] donor14,
    disjointSpec 4 5 id,
    disjointSpec 3 5 id,
    .square 0 1 1 1,
    .ccf 0 ![4,1,2],
    .square 0 2 1 1,
    .lift 12 ![3,1,2,4] donor37,
    .dcf 0 ![0,1,4],
    shiftedDFFSpec 1 false id,
    .dcf 6 ![0,2,4],
    shiftedDFFSpec 0 false id,
    mergedSpec ![0,1,2,4],
    disjointSpec 1 1 id,
    .lift 0 ![0,1,3,4] donor33,
    .lift 6 ![0,2,3,4] donor33,
    .lift 16 ![0,3,1,5] donor33,
    .lift 17 ![0,3,2,5] donor33]

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def products : Fin 45 → CompactGeneratorProducts.Product 28 :=
  ![⟨0, []⟩,⟨1, []⟩,⟨2, []⟩,⟨3, []⟩,⟨4, []⟩,⟨5, []⟩,⟨6, []⟩,⟨7, []⟩,⟨8, []⟩,⟨9, []⟩,⟨10, []⟩,⟨11, []⟩,⟨12, []⟩,⟨13, []⟩,⟨14, [1]⟩,⟨14, [15]⟩,⟨16, [1]⟩,⟨16, [15]⟩,⟨0, [15]⟩,⟨0, [17]⟩,⟨18, [19]⟩,⟨20, [21]⟩,⟨2, [3]⟩,⟨2, [15]⟩,⟨2, [17]⟩,⟨2, [13]⟩,⟨3, [15]⟩,⟨3, [22]⟩,⟨3, [23]⟩,⟨15, [15]⟩,⟨15, [22]⟩,⟨15, [24]⟩,⟨15, [25]⟩,⟨15, [26]⟩,⟨15, [27]⟩,⟨15, [17]⟩,⟨15, [13]⟩,⟨24, [17]⟩,⟨25, [17]⟩,⟨26, [17]⟩,⟨27, [17]⟩,⟨17, [17]⟩,⟨17, [23]⟩,⟨17, [12]⟩,⟨17, [13]⟩]

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def certificate : Certificate 6 45 :=
  ⟨terms 57, constTable 9500969520000,
   ![[⟨1017961020000, ![1,0,0,2,0,2]⟩, ⟨1633697280000, ![1,1,1,1,2,1]⟩],
    [⟨125045268000, ![0,3,3,1,0,0]⟩],
    [⟨4599675720000, ![0,0,1,1,0,1]⟩, ⟨4599675720000, ![0,1,0,1,0,1]⟩],
    [⟨150809040000, ![0,1,1,1,1,1]⟩, ⟨9500969520000, ![1,0,0,1,1,1]⟩],
    [⟨1244463546000, ![0,1,2,1,1,0]⟩, ⟨928416036000, ![0,2,1,1,1,0]⟩, ⟨2252809536000, ![0,2,2,1,1,0]⟩],
    [⟨928416036000, ![0,1,2,1,1,0]⟩, ⟨1244463546000, ![0,2,1,1,1,0]⟩, ⟨2252809536000, ![0,2,2,1,1,0]⟩],
    [⟨4901293800000, ![0,0,1,1,1,1]⟩, ⟨4901293800000, ![0,1,0,1,1,1]⟩, ⟨9350160480000, ![0,1,1,1,1,1]⟩],
    [⟨173861652000, ![0,0,0,1,0,0]⟩, ⟨326574114000, ![0,0,1,1,0,1]⟩, ⟨326574114000, ![0,1,0,1,0,1]⟩],
    [⟨4599675720000, ![0,0,1,1,0,1]⟩],
    [⟨4599675720000, ![0,1,0,1,0,1]⟩],
    [⟨4901293800000, ![0,0,1,1,0,0]⟩, ⟨4901293800000, ![0,1,0,1,0,0]⟩, ⟨75404520000, ![0,1,1,1,0,0]⟩],
    OMA.MDO4.DisjointCoefficientTable.signed ![1,2,2,3,1,2] ![24,12,6,2,2,1] 2116300386000 44 (OMA.MDO4.DisjointCoefficientTable.positions 0x1d75c7) 0xf2143efabf06b760949cb06b760949cb000000000000e835495f3906b760949cb06b760949cb000000000000e835495f3906b760949cb06b760949cb084ffe0c8d106b760949cb06b760949cb0,
    OMA.MDO4.DisjointCoefficientTable.signed ![2,3,3,3,2,2] ![108,36,12,4,2,1] 9736034400 40 (OMA.MDO4.DisjointCoefficientTable.positions 0x40000060660040660440010070020070560000020000040) 0x163d7b8800645eb74cc387fd8e84580405b99a2d00000000007a7aeffd0e87fd8e8458163d7b88000405b99a2d4b666273007a7aeffd0e87fd8e845857e88265c8a18766035e67f8ca7d487255f5de54229a0d66c04170faab981c74fdd1907255f5de54164fee3c604170faab981884a2aa0700f1cc0a28943bf748e0d3b3e9f28c1c74fdd19021d6308840,
    [⟨610894867200, ![0,0,1,1,0,1]⟩, ⟨1042681900800, ![0,1,0,1,0,1]⟩],
    [⟨363443595000, ![0,1,2,1,0,0]⟩],
    [⟨1063882134000, ![0,0,2,1,1,0]⟩],
    [⟨363443595000, ![0,2,1,1,0,0]⟩],
    [⟨1063882134000, ![0,2,0,1,1,0]⟩],
    [⟨601841922000, ![1,0,0,2,1,0]⟩],
    [⟨2111326560000, ![1,0,0,1,0,2]⟩],
    [⟨1170998556000, ![0,1,1,1,0,0]⟩],
    [⟨1170998556000, ![0,1,1,1,0,0]⟩],
    [⟨9500969520000, ![0,0,0,1,0,0]⟩],
    [⟨5863446352320, ![0,0,0,2,0,0]⟩],
    [⟨3637523167680, ![0,0,0,1,0,0]⟩, ⟨3146305260000, ![0,0,0,1,1,0]⟩],
    [⟨444768412800, ![0,0,1,1,0,0]⟩, ⟨12981379200, ![0,1,0,1,0,0]⟩],
    [⟨3894394476000, ![0,0,0,1,0,0]⟩],
    [⟨1370571144000, ![0,0,0,1,0,0]⟩],
    [⟨9500969520000, ![0,0,0,1,0,0]⟩],
    [⟨1336112280000, ![0,0,0,1,0,0]⟩],
    [⟨1063882134000, ![1,0,1,1,0,0]⟩, ⟨1063882134000, ![1,1,0,1,0,0]⟩],
    [⟨928416036000, ![0,1,0,1,0,0]⟩],
    [⟨928416036000, ![0,0,1,1,0,0]⟩],
    [⟨1358044932000, ![0,0,1,1,1,0]⟩],
    [⟨1358044932000, ![0,1,0,1,1,0]⟩],
    [⟨657983640000, ![0,0,0,1,0,0]⟩],
    [⟨399499472320, ![0,0,1,1,0,0]⟩, ⟨399499472320, ![0,1,0,1,0,0]⟩],
    [⟨125045268000, ![0,1,1,1,0,0]⟩],
    [⟨125045268000, ![0,1,1,1,0,0]⟩],
    [⟨877494270000, ![0,0,0,1,1,0]⟩, ⟨125045268000, ![0,1,1,1,0,0]⟩],
    [⟨877494270000, ![0,0,0,1,1,0]⟩, ⟨125045268000, ![0,1,1,1,0,0]⟩],
    [⟨1809435987000, ![0,0,1,1,0,0]⟩, ⟨1809435987000, ![0,1,0,1,0,0]⟩, ⟨6508338072000, ![0,1,1,1,0,0]⟩],
    [⟨4599675720000, ![0,0,0,1,0,0]⟩],
    [⟨2103874440, ![0,0,1,1,0,0]⟩, ⟨2103874440, ![0,1,0,1,0,0]⟩],
    [⟨305557466880, ![0,0,1,1,0,0]⟩, ⟨305557466880, ![0,1,0,1,0,0]⟩]], [], 0, ![2,3,3,3,2,2], 60⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private theorem checked : CompactGeneratorProducts.check (axes 57) atoms products certificate = true := by
  decide +kernel

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
theorem row57_pos : PositiveOnBudget (axes 57) (terms 57) :=
  CompactGeneratorProducts.section_pos (axes 57) atoms products certificate checked
    ⟨shiftedCCF_proof (axes 57) false 0 ![0,1,2,4] (by decide +kernel),
     shiftedCCF_proof (axes 57) true 0 ![0,1,2,4] (by decide +kernel),
     PrincipalDense85Donors.divisor86_pos,
     OnePrincipalClosedLowerFactors.F4.factor_pos,
     PrincipalDense85Donors.divisor87_pos,
     PrincipalDense85Donors.divisor87_pos,
     PrincipalDense85Donors.divisor87_pos,
     OnePrincipalFractionalFactor37.factor_pos,
     disjoint_proof (axes 57) 4 5 (by decide +kernel) (by decide +kernel) 0 id (by decide +kernel),
     disjoint_proof (axes 57) 3 5 (by decide +kernel) (by decide +kernel) 0 id (by decide +kernel),
     OnePrincipalClosedLowerFactors.F5.factor_pos,
     shiftedDFF_proof (axes 57) 1 false 0 id (by decide +kernel),
     shiftedDFF_proof (axes 57) 0 false 0 id (by decide +kernel),
     merged_proof (axes 57) 0 ![0,1,2,4] (by decide +kernel),
     disjoint_proof (axes 57) 1 1 (by decide +kernel) (by decide +kernel) 0 id (by decide +kernel),
     OnePrincipalClosedLowerFactors.F33.factor_pos,
     OnePrincipalClosedLowerFactors.F33.factor_pos,
     OnePrincipalClosedLowerFactors.F33.factor_pos,
     OnePrincipalClosedLowerFactors.F33.factor_pos,
     True.intro⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def rows : List (Fin 103) := [57]

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private def indices : Fin 1 → Fin 103 := ![57]

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private theorem row_codes : rowCodes rows = [5004] := by decide +kernel

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private theorem bounds (r : Fin 1) : boundsCheck (indices r) = true := by
  fin_cases r
  decide +kernel

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private theorem comparison (r : Fin 1) (a : Fin 2) : comparisonCheck (indices r) a = true := by
  fin_cases r
  fin_cases a <;> decide +kernel

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
private theorem checked_faces (j : Fin 103) (hj : j ∈ rows) (S : Finset (Fin 13))
    (hS : S ⊆ activeSet (axes j)) : BudgetOn S := by
  have eqn : j = 57 := List.mem_singleton.mp hj
  subst j
  exact PrincipalCrossedSectionChecks.closed 57 (bounds 0) (comparison 0) row57_pos hS

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
theorem budget : RawBudget (fun S => inClosed (code S) [5004]) :=
  raw_of_budget _ fun _ h => closed_of_rows rows checked_faces (row_codes.symm ▸ h)

end OMA.MDO4.OnePrincipalClosedDisjoint57


theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := OMA.MDO4.OnePrincipalClosedDisjoint57.budget
