import Mathlib

/-!
# Exact counterexample to the fixed-order block-sum relaxation

The rows `(i, j, l, k)` are `(0, 1, 2, 3)`. We use integer numerators
for the weights from PR #44345, with common denominator 3. A permutation
code uses one-based digits, as in the PR.
-/

namespace MDO4.Certificate

open scoped BigOperators

abbrev Perm := Equiv.Perm (Fin 4)

def code (σ : Perm) : ℕ :=
  1111 + 1000 * (σ 0).val + 100 * (σ 1).val + 10 * (σ 2).val + (σ 3).val

def numerator (σ : Perm) : ℤ :=
  match code σ with
  | 1342 | 1423 | 3214 | 4132 => 1
  | 1432 => -1
  | _ => 0

def blockNumerator (I J : Finset (Fin 4)) : ℤ :=
  ∑ σ : Perm, if I.image σ = J then numerator σ else 0

def nodes : Fin 4 → ℤ × ℤ := ![(0, -1), (-1, -1), (-1, 1), (1, -1)]

def multiply (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def point (σ : Perm) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let b := nodes (σ 1)
  let p := multiply (nodes (σ 0)) (1 + b.1, b.2)
  (p, multiply p (nodes (σ 2)))

def height (σ : Perm) : ℤ :=
  let v := point σ
  5 * v.1.1 + v.1.2 - v.2.1 + 2 * v.2.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem blocks_nonnegative :
    ∀ I J : Finset (Fin 4), I.card = J.card → 0 ≤ blockNumerator I J := by
  decide

set_option maxRecDepth 4096 in
theorem total_numerator : ∑ σ : Perm, numerator σ = 3 := by
  decide

set_option maxRecDepth 4096 in
theorem height_bound : ∀ σ : Perm, height σ ≤ 4 := by
  decide

set_option maxRecDepth 4096 in
theorem weighted_height_numerator : ∑ σ : Perm, numerator σ * height σ = 13 := by
  decide

def s : Perm := Equiv.swap 1 2

theorem height_maximum : height s = 4 := by decide

def negative : Perm := Equiv.swap 1 3

theorem negative_below_plane : numerator negative = -1 ∧ height negative = -8 := by
  decide

set_option maxRecDepth 4096 in
theorem B24_zero : blockNumerator ({1} : Finset (Fin 4)) {3} = 0 := by
  decide

theorem maximizers_avoid_B24 : ∀ σ : Perm, height σ = 4 → σ 1 ≠ 3 := by
  decide

noncomputable section

def weights (σ : Perm) : ℝ := (numerator σ : ℝ) / 3

def blockWeight (I J : Finset (Fin 4)) : ℝ :=
  ∑ σ : Perm, if I.image σ = J then weights σ else 0

theorem blockWeight_eq (I J : Finset (Fin 4)) :
    blockWeight I J = (blockNumerator I J : ℝ) / 3 := by
  simp [blockWeight, blockNumerator, weights, Finset.sum_div, ite_div]

theorem blockWeight_nonnegative (I J : Finset (Fin 4)) (h : I.card = J.card) :
    0 ≤ blockWeight I J := by
  rw [blockWeight_eq]
  exact div_nonneg (by exact_mod_cast blocks_nonnegative I J h) (by norm_num)

theorem weights_mass : ∑ σ : Perm, weights σ = 1 := by
  simp only [weights, ← Finset.sum_div, ← Int.cast_sum, total_numerator]
  norm_num

private def asComplex (z : ℤ × ℤ) : ℂ := ⟨z.1, z.2⟩

private lemma asComplex_multiply (a b : ℤ × ℤ) :
    asComplex (multiply a b) = asComplex a * asComplex b := by
  apply Complex.ext <;> simp [asComplex, multiply, Complex.mul_re, Complex.mul_im]

private lemma asComplex_add_one (b : ℤ × ℤ) :
    asComplex (1 + b.1, b.2) = 1 + asComplex b := by
  apply Complex.ext <;> simp [asComplex]

def complexNodes (r : Fin 4) : ℂ := asComplex (nodes r)

def vertex (σ : Perm) : ℂ × ℂ :=
  let p := complexNodes (σ 0) * (1 + complexNodes (σ 1))
  (p, p * complexNodes (σ 2))

private lemma vertex_eq (σ : Perm) : vertex σ = (asComplex (point σ).1, asComplex (point σ).2) := by
  simp [vertex, complexNodes, point, asComplex_multiply, asComplex_add_one]

def score : (ℂ × ℂ) →ₗ[ℝ] ℝ :=
  5 • (Complex.reLm.comp (LinearMap.fst ℝ ℂ ℂ)) +
  Complex.imLm.comp (LinearMap.fst ℝ ℂ ℂ) -
  Complex.reLm.comp (LinearMap.snd ℝ ℂ ℂ) +
  2 • (Complex.imLm.comp (LinearMap.snd ℝ ℂ ℂ))

private lemma score_apply (z : ℂ × ℂ) :
    score z = 5 * z.1.re + z.1.im - z.2.re + 2 * z.2.im := by
  simp [score, nsmul_eq_mul]

theorem score_eq_height (σ : Perm) : score (vertex σ) = (height σ : ℝ) := by
  rw [vertex_eq, score_apply]
  simp [height, asComplex]

theorem score_sees_Q : ∃ q : ℂ, score (0, q) ≠ 0 := by
  use 1
  norm_num [score_apply]

theorem score_supports (σ : Perm) : score (vertex σ) ≤ score (vertex s) := by
  rw [score_eq_height, score_eq_height, height_maximum]
  exact_mod_cast height_bound σ

theorem negative_weight_strict :
    weights negative < 0 ∧ score (vertex negative) < score (vertex s) := by
  rw [weights, score_eq_height, score_eq_height, height_maximum,
    negative_below_plane.1, negative_below_plane.2]
  norm_num

theorem mean_exceeds_plane : score (vertex s) < ∑ σ : Perm, weights σ * score (vertex σ) := by
  simp only [score_eq_height, height_maximum, weights, div_mul_eq_mul_div,
    ← Int.cast_mul, ← Finset.sum_div, ← Int.cast_sum, weighted_height_numerator]
  norm_num

theorem fails_term_bound :
    (∏ r : Fin 4, blockWeight {r} {negative r}) < (weights negative) ^ 2 := by
  have h : blockWeight ({1} : Finset (Fin 4)) {negative 1} = 0 := by
    have hcol : negative 1 = (3 : Fin 4) := by decide
    rw [hcol, blockWeight_eq, B24_zero]
    norm_num
  rw [Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 4)) h, weights, negative_below_plane.1]
  norm_num

private def topA : Perm := ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩
private def topB : Perm := ⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩
private def topC : Perm := ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩

private theorem s_point : point s = ((1, 0), (-1, -1)) := by decide
private theorem topA_point : point topA = ((0, 2), (2, 2)) := by decide
private theorem topB_point : point topB = ((1, 1), (2, 0)) := by decide
private theorem topC_point : point topC = ((0, -2), (-2, 2)) := by decide

private lemma linearCoordinates (g : (ℂ × ℂ) →ₗ[ℝ] ℝ) (z : ℂ × ℂ) :
    g z = z.1.re * g (1, 0) + z.1.im * g (Complex.I, 0) +
      z.2.re * g (0, 1) + z.2.im * g (0, Complex.I) := by
  have hz : z = z.1.re • ((1 : ℂ), (0 : ℂ)) + z.1.im • (Complex.I, 0) +
      z.2.re • (0, 1) + z.2.im • (0, Complex.I) := by
    apply Prod.ext <;> apply Complex.ext <;> simp
  calc
    g z = g (z.1.re • ((1 : ℂ), (0 : ℂ)) + z.1.im • (Complex.I, 0) +
        z.2.re • (0, 1) + z.2.im • (0, Complex.I)) := congrArg g hz
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]

theorem relative_facet (g : (ℂ × ℂ) →ₗ[ℝ] ℝ)
    (hg : ∀ τ : Perm, score (vertex τ) = score (vertex s) → g (vertex τ) = g (vertex s)) :
    ∃ r : ℝ, ∀ τ : Perm, g (vertex τ) - g (vertex s) =
      r * (score (vertex τ) - score (vertex s)) := by
  have hA := hg topA (by
    rw [score_eq_height, score_eq_height]
    exact_mod_cast (show height topA = height s by decide))
  have hB := hg topB (by
    rw [score_eq_height, score_eq_height]
    exact_mod_cast (show height topB = height s by decide))
  have hC := hg topC (by
    rw [score_eq_height, score_eq_height]
    exact_mod_cast (show height topC = height s by decide))
  rw [linearCoordinates g (vertex topA), linearCoordinates g (vertex s)] at hA
  rw [linearCoordinates g (vertex topB), linearCoordinates g (vertex s)] at hB
  rw [linearCoordinates g (vertex topC), linearCoordinates g (vertex s)] at hC
  simp [vertex_eq, topA_point, topB_point, topC_point, s_point, asComplex] at hA hB hC
  have hx : g (1, 0) = 5 * g (Complex.I, 0) := by linarith
  have hy : g (0, 1) = -g (Complex.I, 0) := by linarith
  have hz : g (0, Complex.I) = 2 * g (Complex.I, 0) := by linarith
  refine ⟨g (Complex.I, 0), fun τ => ?_⟩
  rw [linearCoordinates g (vertex τ), linearCoordinates g (vertex s), hx, hy, hz,
    score_apply, score_apply]
  ring

end

end MDO4.Certificate
