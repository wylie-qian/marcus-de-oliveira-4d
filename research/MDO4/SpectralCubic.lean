import MDO4.SpectralMatching
import MDO4.RelaxedOrdersData

/-! Polynomial identities relating rank-two permutation products to the full
fourteen-coordinate matching Hessian. -/

namespace OMA.MDO4.SpectralCubic

open scoped BigOperators Matrix Topology
open Matrix SpectralMatching
open RelaxedOrders (permutation)

set_option maxRecDepth 8000

/-- Permutation products in lexicographic order. -/
def products {K : Type*} [CommRing K] (A : Matrix (Fin 4) (Fin 4) K) : Fin 24 → K :=
  fun p => ∏ i, A i (permutation p i)

/-- The fourteen basis entries of the permutation products. -/
def coordinates {K : Type*} [CommRing K] (A : Matrix (Fin 4) (Fin 4) K) : Fin 14 → K :=
  fun i => products A (basisIndex i)

private def otherIndices (i : Fin 4) : Fin 3 → Fin 4 :=
  (![![1,2,3], ![0,2,3], ![0,1,3], ![0,1,2]] : Fin 4 → Fin 3 → Fin 4) i

/-- The determinant obtained by deleting row `i` and column `j`. -/
def minor3 {K : Type*} [CommRing K] (A : Matrix (Fin 4) (Fin 4) K) (i j : Fin 4) : K :=
  (A.submatrix (otherIndices i) (otherIndices j)).det

private theorem minor3_expand {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) (i j : Fin 4) :
    minor3 A i j =
      let z r s := A (otherIndices i r) (otherIndices j s)
      z 0 0 * z 1 1 * z 2 2 - z 0 0 * z 1 2 * z 2 1
      - z 0 1 * z 1 0 * z 2 2 + z 0 1 * z 1 2 * z 2 0
      + z 0 2 * z 1 0 * z 2 1 - z 0 2 * z 1 1 * z 2 0 :=
  Matrix.det_fin_three (A.submatrix (otherIndices i) (otherIndices j))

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

set_option maxHeartbeats 8500000 in
private theorem hessian_coordinates_formula {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) (i : Fin 14) :
    (hessian (coordinates A) *ᵥ coordinates A) i = 2 * minorQuadrics A i := by
  fin_cases i <;>
    simp [hessian, coordinates, products, permutation, basisIndex, Matrix.mulVec, dotProduct,
      sum14, Fin.prod_univ_four, minorQuadrics, minor3_expand, otherIndices] <;> ring

/-- The matching quadrics hold whenever all three-by-three minors vanish.
The identities work over any commutative ring. -/
theorem hessian_coordinates_of_minors {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) (hm : ∀ i j, minor3 A i j = 0) :
    hessian (coordinates A) *ᵥ coordinates A = 0 := by
  funext i
  rw [hessian_coordinates_formula]
  fin_cases i <;> simp [minorQuadrics, hm]

/-- Rank at most two forces each of these minors to vanish. -/
theorem minors_eq_zero_of_rank_le_two {K : Type*} [Field K]
    (A : Matrix (Fin 4) (Fin 4) K) (hr : A.rank ≤ 2) : ∀ i j, minor3 A i j = 0 := by
  intro i j
  by_contra h
  have hl := Matrix.rank_of_det_ne_zero h
  have hu := (Matrix.rank_submatrix_le A (otherIndices i) (otherIndices j)).trans hr
  rw [hl] at hu
  norm_num at hu

/-- All rank-at-most-two matrices satisfy the fourteen matching quadrics. -/
theorem hessian_coordinates_of_rank_le_two {K : Type*} [Field K]
    (A : Matrix (Fin 4) (Fin 4) K) (hr : A.rank ≤ 2) :
    hessian (coordinates A) *ᵥ coordinates A = 0 :=
  hessian_coordinates_of_minors A (minors_eq_zero_of_rank_le_two A hr)

/-- The constant matching coordinate vector. -/
def ones {K : Type*} [One K] : Fin 14 → K := fun _ => 1

/-- The trilinear polarized form of the matching cubic. -/
def polar {K : Type*} [CommRing K] (u v w : Fin 14 → K) : K :=
  u ⬝ᵥ (hessian v *ᵥ w)

def cubic {K : Type*} [CommRing K] (x : Fin 14 → K) : K := polar x x x

def quadratic {K : Type*} [CommRing K] (x : Fin 14 → K) : K := polar x ones x

theorem hessian_transpose {K : Type*} [CommRing K] (x : Fin 14 → K) :
    (hessian x).transpose = hessian x := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem hessian_mulVec_swap {K : Type*} [CommRing K] (x y : Fin 14 → K) :
    hessian x *ᵥ y = hessian y *ᵥ x := by
  ext i
  fin_cases i <;> simp [hessian, mulVec, dotProduct, sum14] <;> ring

theorem hessian_add {K : Type*} [CommRing K] (x y : Fin 14 → K) :
    hessian (x + y) = hessian x + hessian y := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [hessian_mulVec_swap (x+y), mulVec_add, ← hessian_mulVec_swap x,
    ← hessian_mulVec_swap y, add_mulVec]

theorem hessian_smul {K : Type*} [CommRing K] (r : K) (x : Fin 14 → K) :
    hessian (r • x) = r • hessian x := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [hessian_mulVec_swap (r • x), mulVec_smul, ← hessian_mulVec_swap x, smul_mulVec]

theorem hessian_zero {K : Type*} [CommRing K] : hessian (0 : Fin 14 → K) = 0 := by
  simpa using hessian_smul (0 : K) (0 : Fin 14 → K)

theorem polar_exchange_outer {K : Type*} [CommRing K] (u v w : Fin 14 → K) :
    polar u v w = polar w v u := by
  unfold polar
  rw [dotProduct_mulVec, ← mulVec_transpose, hessian_transpose, dotProduct_comm]

theorem polar_exchange_last {K : Type*} [CommRing K] (u v w : Fin 14 → K) :
    polar u v w = polar u w v := by
  unfold polar
  rw [hessian_mulVec_swap v w]

/-- The coefficient linear in a displacement is three times the polarized quadratic form. -/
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

theorem hessian_ones_mulVec_ones {K : Type*} [CommRing K] :
    hessian (ones : Fin 14 → K) *ᵥ ones = 0 := by
  ext i
  fin_cases i <;> simp [hessian, ones, mulVec, dotProduct, sum14] <;> ring

/-- The cubic equation of a gap is linear in the common height. -/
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

set_option maxHeartbeats 4000000 in
/-- Polarization of the complex quadrics into real and imaginary equations. -/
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

/-- Real and imaginary parts have equal values for every Hessian quadratic form. -/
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

/-- The ordinary matching cubic and Hessian constraints hold for real parts
of arbitrary complex rank-two permutation products. -/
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

/-- A definite tangent form on the Hessian kernel rules out any complex matching lift. -/
theorem no_matching_lift_of_definite_tangent (x d : Fin 14 → ℝ)
    (hk : quadratic x ≠ 0) (ht : polar x d x = 0)
    (hdef : ∀ y : Fin 14 → ℝ, hessian x *ᵥ y = 0 → polar y d y = 0 → y = 0) :
    ¬ ∃ z : Fin 14 → ℂ, (fun i => (z i).re) = x ∧ hessian z *ᵥ z = 0 := by
  rintro ⟨z, hreal, hz⟩
  let y := fun i => (z i).im
  have he := real_imag_quadrics z hz
  change (hessian (fun i => (z i).re) *ᵥ y = 0) ∧
    hessian (fun i => (z i).re) *ᵥ (fun i => (z i).re) = hessian y *ᵥ y at he
  rw [hreal] at he
  have hval := polar_eq_of_quadrics x y he.2
  have hy := hdef y he.1 ((hval d).symm.trans ht)
  apply hk
  change polar x ones x = 0
  rw [hval ones, hy]
  simp [polar]

/-- The derivative along a matching-coordinate curve is three times its
polarized evaluation on the tangent vector. -/
theorem hasDerivAt_cubic {x : ℝ → Fin 14 → ℝ} {d : Fin 14 → ℝ} {t : ℝ}
    (hx : HasDerivAt x d t) :
    HasDerivAt (fun s => cubic (x s)) (3 * polar (x t) d (x t)) t := by
  have hc i := hasDerivAt_pi.mp hx i
  have hh (i j : Fin 14) : HasDerivAt (fun s => hessian (x s) i j) (hessian d i j) t := by
    let L : (Fin 14 → ℝ) →ₗ[ℝ] ℝ := {
      toFun := fun v => hessian v i j
      map_add' := by intro v w; simp [hessian_add]
      map_smul' := by intro a v; simp [hessian_smul] }
    change HasDerivAt (fun s => L (x s)) (L d) t
    exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hx
  have hm (i : Fin 14) : HasDerivAt (fun s => (hessian (x s) *ᵥ x s) i)
      ((hessian d *ᵥ x t) i + (hessian (x t) *ᵥ d) i) t := by
    simpa only [Matrix.mulVec, dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using
      HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) => (hh i j).mul (hc j))
  have ht : HasDerivAt (fun s => cubic (x s))
      (polar d (x t) (x t) + polar (x t) d (x t) + polar (x t) (x t) d) t := by
    simpa only [cubic, polar, dotProduct, Pi.mul_apply, mul_add, Finset.sum_add_distrib, add_assoc] using
      HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) => (hc i).mul (hm i))
  have e := polar_exchange_last (x t) (x t) d
  rw [(polar_exchange_outer d (x t) (x t)).trans e, e] at ht
  exact ht.congr_deriv (by ring)

/-- A differentiable curve on the cubic supplies the tangent equality in the
definite-kernel exclusion. -/
theorem no_matching_lift_of_cubic_curve {x : ℝ → Fin 14 → ℝ} {d : Fin 14 → ℝ} {t : ℝ}
    (hx : HasDerivAt x d t) (hc : (fun s => cubic (x s)) =ᶠ[𝓝 t] fun _ => 0)
    (hk : quadratic (x t) ≠ 0)
    (hdef : ∀ y : Fin 14 → ℝ, hessian (x t) *ᵥ y = 0 → polar y d y = 0 → y = 0) :
    ¬ ∃ z : Fin 14 → ℂ, (fun i => (z i).re) = x t ∧ hessian z *ᵥ z = 0 := by
  have h := ((hasDerivAt_cubic hx).congr_of_eventuallyEq hc.symm).unique
    (hasDerivAt_const t (0 : ℝ))
  exact no_matching_lift_of_definite_tangent _ _ hk (by linarith only [h]) hdef

/-- Reconstruct the twenty-four scores from their fourteen basis evaluations. -/
def interpolate {K : Type*} [CommRing K] (x : Fin 14 → K) : Fin 24 → K :=
  ![x 0, x 1, x 2, x 3, x 4, x 0 - x 1 - x 2 + x 3 + x 4,
    x 5, x 6, x 7, x 8, x 9, x 5 - x 6 - x 7 + x 8 + x 9,
    x 10, x 11, x 0 - x 2 - x 5 + x 7 + x 10, x 1 - x 3 - x 6 + x 8 + x 11,
    x 12, -x 0 + x 1 + x 2 - x 3 + x 5 - x 6 - x 7 + x 8 + x 12,
    x 13, x 5 - x 6 - x 10 + x 11 + x 13, x 1 - x 4 - x 6 + x 9 + x 13,
    x 1 + x 2 - x 3 - x 4 + x 5 - 2*x 6 - x 7 + x 8 + x 9 - x 10 + x 11 + x 13,
    -x 0 + x 1 + x 2 - x 4 + x 5 - x 6 - x 10 + x 12 + x 13,
    -x 0 + x 1 + 2*x 2 - x 3 - x 4 + x 5 - x 6 - x 7 + x 8 - x 10 + x 12 + x 13]

private def interpolationMinors {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) : Fin 24 → K :=
  let m i j := A i j * minor3 A i j
  ![0, 0, 0, 0, 0, -m 0 0, 0, 0, 0, 0, 0, -m 0 1, 0, 0, -m 3 3, -m 2 3,
    0, -m 0 2 - m 2 3 + m 3 3, 0, -m 1 0, -m 3 2,
    m 0 3 - m 1 0 - m 1 2 - m 3 2, -m 2 0 - m 3 2 + m 3 3,
    m 0 0 - m 1 0 - m 1 2 - m 3 1]

set_option maxHeartbeats 6000000 in
private theorem products_interpolation_formula {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) (p : Fin 24) :
    products A p - interpolate (coordinates A) p = interpolationMinors A p := by
  fin_cases p <;>
    simp [interpolate, coordinates, products, permutation, basisIndex, Fin.prod_univ_four,
      interpolationMinors, minor3_expand, otherIndices] <;> ring

/-- The complete score array is recovered by the interpolation at rank at most two. -/
theorem interpolate_coordinates_of_rank_le_two {K : Type*} [Field K]
    (A : Matrix (Fin 4) (Fin 4) K) (hr : A.rank ≤ 2) : interpolate (coordinates A) = products A := by
  have hm := minors_eq_zero_of_rank_le_two A hr
  funext p
  symm
  apply sub_eq_zero.mp
  rw [products_interpolation_formula]
  fin_cases p <;> simp [interpolationMinors, hm]

private def permutationSigns : Fin 24 → ℤ :=
  ![1,-1,-1,1,1,-1,-1,1,1,-1,-1,1,1,-1,-1,1,1,-1,-1,1,1,-1,-1,1]

set_option maxHeartbeats 16000000 in
private theorem permutationSigns_eq :
    ∀ p : Fin 24, permutationSigns p = (Equiv.Perm.sign (permutation p) : ℤ) := by
  decide +kernel

set_option maxHeartbeats 12000000 in
/-- The constant Hessian quadratic is the alternating sum of the squares
of all twenty-four reconstructed scores. -/
theorem quadratic_eq_alternating_squares {K : Type*} [CommRing K] (x : Fin 14 → K) :
    quadratic x = ∑ p, ((Equiv.Perm.sign (permutation p) : ℤ) : K) * (interpolate x p)^2 := by
  simp only [← permutationSigns_eq]
  simp [quadratic, polar, ones, hessian, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    interpolate, permutationSigns]
  ring

set_option maxHeartbeats 24000000 in
private theorem permutation_bijective : Function.Bijective permutation := by
  decide +kernel

private theorem determinant_eq_signed_products {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) :
    A.det = ∑ p, ((Equiv.Perm.sign (permutation p) : ℤ) : K) * products A p := by
  rw [← Matrix.det_transpose A, Matrix.det_apply']
  let e := Equiv.ofBijective permutation permutation_bijective
  simpa [e, products] using
    (Equiv.sum_comp e (fun σ => ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, A i (σ i))).symm

private theorem interpolate_re (z : Fin 14 → ℂ) (p : Fin 24) :
    interpolate (fun i => (z i).re) p = (interpolate z p).re := by
  fin_cases p <;> simp [interpolate, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re]

/-- The real quadratic on a rank-two score equals half the determinant of
the matrix of squared moduli. -/
theorem quadratic_re_eq_det_normSq (A : Matrix (Fin 4) (Fin 4) ℂ) (hr : A.rank ≤ 2) :
    2 * quadratic (fun i => (coordinates A i).re) = (A.map Complex.normSq).det := by
  have hcoords := interpolate_coordinates_of_rank_le_two A hr
  have hq : quadratic (coordinates A) = 0 := by
    unfold quadratic
    rw [polar_exchange_last, polar_exchange_outer]
    simp [polar, hessian_coordinates_of_rank_le_two A hr]
  have hs : ∑ p, ((Equiv.Perm.sign (permutation p) : ℤ) : ℂ) * (products A p)^2 = 0 := by
    simpa only [hcoords] using (quadratic_eq_alternating_squares (coordinates A)).symm.trans hq
  have hsre : ∑ p, ((Equiv.Perm.sign (permutation p) : ℤ) : ℝ) * ((products A p)^2).re = 0 := by
    simpa only [Complex.re_sum, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      zero_mul, sub_zero, Complex.zero_re] using congrArg Complex.re hs
  have hz (z : ℂ) : 2*z.re^2 = (z^2).re + Complex.normSq z := by
    simp [pow_two, Complex.mul_re, Complex.normSq_apply]
    ring
  calc
    _ = ∑ p, ((Equiv.Perm.sign (permutation p) : ℤ) : ℝ) *
        (((products A p)^2).re + Complex.normSq (products A p)) := by
      rw [quadratic_eq_alternating_squares, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [interpolate_re, hcoords, ← hz]
      ring
    _ = ∑ p, ((Equiv.Perm.sign (permutation p) : ℤ) : ℝ) * Complex.normSq (products A p) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hsre, zero_add]
    _ = _ := by rw [determinant_eq_signed_products]; simp [products, map_prod]

end OMA.MDO4.SpectralCubic
