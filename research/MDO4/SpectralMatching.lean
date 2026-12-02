import Mathlib

/-! Necessary equations for the real spectral heights of the four-dimensional H2.
The fourteen coordinates are bipartite bracket matchings of eight binary
vectors. The cubic is the skew cubic of Howard, Millson, Snowden and Vakil.
The equations used here are verified directly on the H2 vertices. -/

namespace OMA.MDO4.SpectralMatching

open scoped BigOperators Matrix
open Matrix

set_option maxRecDepth 8000

/-- Indices in lexicographic order of the independent matching coordinates. -/
def basisIndex : Fin 14 → Fin 24 := ![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 16, 18]

/-- Complex products whose real parts are the H2 support heights. -/
noncomputable def scores (c : Fin 4 → ℂ) (α β : ℂ) : Fin 14 → ℂ :=
  let p := fun i j l : Fin 4 => c i * (1 + c j) * (α + β * c l)
  ![p 0 1 2, p 0 1 3, p 0 2 1, p 0 2 3, p 0 3 1, p 1 0 2, p 1 0 3, p 1 2 0, p 1 2 3, p 1 3 0, p 2 0 1, p 2 0 3, p 2 3 0, p 3 0 1]

/-- Real matching coordinates in the same order as `basisIndex`. -/
noncomputable def realScores (c : Fin 4 → ℂ) (α β : ℂ) : Fin 14 → ℝ :=
  fun j => (scores c α β j).re

/-- Hessian of the skew cubic in the fourteen permutation coordinates. -/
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

theorem sum14 {K : Type*} [AddCommMonoid K] (v : Fin 14 → K) :
    ∑ i, v i = v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9 + v 10 + v 11 + v 12 + v 13 := by
  simp [Fin.sum_univ_succ, add_assoc]

private theorem hessian_symmetric {K : Type*} [CommRing K] (x : Fin 14 → K) :
    (hessian x).transpose = hessian x := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem hessian_swap {K : Type*} [CommRing K] (x y : Fin 14 → K) :
    hessian x *ᵥ y = hessian y *ᵥ x := by
  ext i
  fin_cases i <;> simp [hessian, mulVec, dotProduct, sum14] <;> ring

/-- Each of the fourteen quadratic partial derivatives vanishes on the complex scores. -/
theorem complex_score_quadrics (c : Fin 4 → ℂ) (α β : ℂ) :
    hessian (scores c α β) *ᵥ scores c α β = 0 := by
  ext1 i
  fin_cases i <;> simp [hessian, scores, mulVec, dotProduct, sum14] <;> ring

set_option maxHeartbeats 4000000 in
private theorem real_imag_quadrics (z : Fin 14 → ℂ) (hz : hessian z *ᵥ z = 0) :
    let x := fun i => (z i).re
    let y := fun i => (z i).im
    hessian x *ᵥ x = hessian y *ᵥ y ∧ hessian x *ᵥ y = 0 := by
  dsimp only
  constructor
  · ext i
    have h := congrArg Complex.re (congrFun hz i)
    fin_cases i <;>
      simp [hessian, mulVec, dotProduct, sum14, Complex.mul_re, Complex.add_re,
        Complex.sub_re, Complex.neg_re, Complex.mul_im, Complex.add_im,
        Complex.sub_im, Complex.neg_im] at h ⊢ <;> linarith only [h]
  · ext i
    have h := congrArg Complex.im (congrFun hz i)
    fin_cases i <;>
      simp [hessian, mulVec, dotProduct, sum14, Complex.mul_re, Complex.add_re,
        Complex.sub_re, Complex.neg_re, Complex.mul_im, Complex.add_im,
        Complex.sub_im, Complex.neg_im] at h ⊢ <;> linarith only [h]

private theorem cyclic_evaluation (u v : Fin 14 → ℝ) :
    v ⬝ᵥ (hessian u *ᵥ v) = u ⬝ᵥ (hessian v *ᵥ v) := by
  rw [hessian_swap u v, dotProduct_mulVec, ← mulVec_transpose, hessian_symmetric]
  exact dotProduct_comm _ _

/-- The actual imaginary scores lie in the real Hessian kernel and give
the same value as the real scores for every quadratic form of the matching pencil. -/
theorem imaginary_score_kernel_quadrics (c : Fin 4 → ℂ) (α β : ℂ) :
    let x := realScores c α β
    let y : Fin 14 → ℝ := fun j => (scores c α β j).im
    hessian x *ᵥ y = 0 ∧ hessian x *ᵥ x = hessian y *ᵥ y ∧
    ∀ u : Fin 14 → ℝ, x ⬝ᵥ (hessian u *ᵥ x) = y ⬝ᵥ (hessian u *ᵥ y) := by
  let x := realScores c α β
  let y : Fin 14 → ℝ := fun j => (scores c α β j).im
  obtain ⟨hq, hk⟩ : hessian x *ᵥ x = hessian y *ᵥ y ∧ hessian x *ᵥ y = 0 :=
    real_imag_quadrics _ (complex_score_quadrics c α β)
  refine ⟨hk, hq, fun u => ?_⟩
  change x ⬝ᵥ (hessian u *ᵥ x) = y ⬝ᵥ (hessian u *ᵥ y)
  rw [cyclic_evaluation u x, cyclic_evaluation u y, hq]

/-- Real parts of complex spectral scores lie on the cubic and have singular Hessian. -/
theorem real_score_constraints (c : Fin 4 → ℂ) (α β : ℂ) :
    let x := realScores c α β
    x ⬝ᵥ (hessian x *ᵥ x) = 0 ∧ (hessian x).det = 0 := by
  let z := scores c α β
  let x := realScores c α β
  let y : Fin 14 → ℝ := fun i => (z i).im
  obtain ⟨h₁, h₂⟩ : hessian x *ᵥ x = hessian y *ᵥ y ∧ hessian x *ᵥ y = 0 :=
    real_imag_quadrics z (complex_score_quadrics c α β)
  change x ⬝ᵥ (hessian x *ᵥ x) = 0 ∧ (hessian x).det = 0
  constructor
  · rw [h₁, dotProduct_mulVec, ← mulVec_transpose, hessian_symmetric,
      hessian_swap y x, h₂, zero_dotProduct]
  · by_contra hn
    have hy : y = 0 := Matrix.eq_zero_of_mulVec_eq_zero hn h₂
    have hx : x = 0 := Matrix.eq_zero_of_mulVec_eq_zero hn (by simpa [hy] using h₁)
    have hzero : hessian (0 : Fin 14 → ℝ) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hessian]
    simp [hx, hzero] at hn

end OMA.MDO4.SpectralMatching
