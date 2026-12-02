import MDO4.RealSupport
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree

/-! The single mixed term in the signed support polynomial of a four-dimensional
left-isoclinic rotation. The coefficients depend only on the vertex gaps. -/

namespace OMA.MDO4.Isoclinic

open scoped BigOperators Matrix Polynomial

abbrev Perm := Equiv.Perm (Fin 4)

/-- Left quaternion multiplication in a fixed orthonormal coordinate system. -/
def left (q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![q 0, q 1, q 2, q 3], ![-q 1, q 0, -q 3, q 2],
    ![-q 2, q 3, q 0, -q 1], ![-q 3, -q 2, q 1, q 0]]

/-- A unit quaternion gives a real orthogonal matrix. -/
def leftOrthogonal (q : Fin 4 → ℝ) (hq : ∑ i, q i ^ 2 = 1) :
    Matrix.orthogonalGroup (Fin 4) ℝ := by
  refine ⟨left q, (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).mpr ?_⟩
  have h : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hq
  ext i j
  change (left q * (left q)ᵀ) i j = _
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> norm_num [left, Fin.sum_univ_succ] <;> nlinarith [h]

private def swap (i j : Fin 4) : Perm := Equiv.swap i j
private def p0123 : Perm := 1
private def p0132 : Perm := swap 2 3
private def p0213 : Perm := swap 1 2
private def p0231 : Perm := swap 1 3 * swap 1 2
private def p0312 : Perm := swap 2 3 * swap 1 2
private def p0321 : Perm := swap 1 3
private def p1023 : Perm := swap 0 1
private def p1032 : Perm := swap 2 3 * swap 0 1
private def p1203 : Perm := swap 0 2 * swap 0 1
private def p1230 : Perm := swap 0 3 * swap 0 2 * swap 0 1
private def p1302 : Perm := swap 2 3 * swap 0 2 * swap 0 1
private def p1320 : Perm := swap 0 3 * swap 0 1
private def p2013 : Perm := swap 1 2 * swap 0 1
private def p2031 : Perm := swap 1 3 * swap 1 2 * swap 0 1
private def p2103 : Perm := swap 0 2
private def p2130 : Perm := swap 0 3 * swap 0 2
private def p2301 : Perm := swap 1 3 * swap 0 2
private def p2310 : Perm := swap 1 2 * swap 0 3 * swap 0 1
private def p3012 : Perm := swap 2 3 * swap 1 2 * swap 0 1
private def p3021 : Perm := swap 1 3 * swap 0 1
private def p3102 : Perm := swap 2 3 * swap 0 2
private def p3120 : Perm := swap 0 3
private def p3201 : Perm := swap 1 3 * swap 0 2 * swap 0 1
private def p3210 : Perm := swap 1 2 * swap 0 3

private def permutations : List Perm :=
  [p0123, p0132, p0213, p0231, p0312, p0321, p1023, p1032,
   p1203, p1230, p1302, p1320, p2013, p2031, p2103, p2130,
   p2301, p2310, p3012, p3021, p3102, p3120, p3201, p3210]

private theorem permutations_nodup : permutations.Nodup := by decide

private theorem permutations_complete : permutations.toFinset = Finset.univ := by decide

/-- The coefficient of each fourth power, the coefficients of the three pairs
of complementary biquadratic terms, and the coefficient of the mixed term. -/
structure Coefficients where
  diagonal : Fin 4 → ℝ
  near : Fin 3 → ℝ
  far : Fin 3 → ℝ
  mixed : ℝ

def coefficients (g : Perm → ℝ) : Coefficients where
  diagonal := ![g p0123, g p1032, g p2301, g p3210]
  near := ![g p0132 + g p1023, g p0321 + g p2103, g p0213 + g p3120]
  far := ![g p2310 + g p3201, g p1230 + g p3012, g p1302 + g p2031]
  mixed := g p0312 + g p1203 + g p2130 + g p3021 -
    (g p0231 + g p1320 + g p2013 + g p3102)

private def evenPart (C : Coefficients) (q : Fin 4 → ℝ) : ℝ :=
  (∑ i, C.diagonal i * q i ^ 4) +
    C.near 0 * (q 0 * q 1) ^ 2 + C.far 0 * (q 2 * q 3) ^ 2 +
    C.near 1 * (q 0 * q 2) ^ 2 + C.far 1 * (q 1 * q 3) ^ 2 +
    C.near 2 * (q 0 * q 3) ^ 2 + C.far 2 * (q 1 * q 2) ^ 2

private def product (q : Fin 4 → ℝ) : ℝ := q 0 * q 1 * q 2 * q 3

def quartic (C : Coefficients) (q : Fin 4 → ℝ) : ℝ :=
  evenPart C q + C.mixed * product q

theorem signed_sum_eq_quartic (q : Fin 4 → ℝ) (g : Perm → ℝ) :
    (∑ σ : Perm, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (∏ i, left q i (σ i)) * g σ) = quartic (coefficients g) q := by
  rw [← permutations_complete, List.sum_toFinset _ permutations_nodup]
  simp only [permutations, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    quartic, evenPart, product, coefficients, Fin.sum_univ_four, Fin.prod_univ_four, Matrix.cons_val_zero]
  simp (disch := decide) [left, p0123, p0132, p0213, p0231, p0312, p0321,
    p1023, p1032, p1203, p1230, p1302, p1320, p2013, p2031, p2103, p2130,
    p2301, p2310, p3012, p3021, p3102, p3120, p3201, p3210,
    swap, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Equiv.Perm.sign_swap']
  ring

/-- The coefficients of the even powers are nonnegative in a support gap. -/
def Coefficients.Nonnegative (C : Coefficients) : Prop :=
  (∀ i, 0 ≤ C.diagonal i) ∧ (∀ i, 0 ≤ C.near i) ∧ (∀ i, 0 ≤ C.far i)

theorem coefficients_nonnegative (g : Perm → ℝ) (hg : ∀ σ, 0 ≤ g σ) :
    (coefficients g).Nonnegative := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;>
    simp [coefficients, hg, add_nonneg]

private theorem evenPart_nonnegative (C : Coefficients) (hC : C.Nonnegative) (q : Fin 4 → ℝ) :
    0 ≤ evenPart C q := by
  rcases hC with ⟨hd, ha, hb⟩
  have hsum : 0 ≤ ∑ i, C.diagonal i * q i ^ 4 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hd i) (by positivity))
  unfold evenPart
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hsum
    (mul_nonneg (ha 0) (sq_nonneg _))) (mul_nonneg (hb 0) (sq_nonneg _)))
    (mul_nonneg (ha 1) (sq_nonneg _))) (mul_nonneg (hb 1) (sq_nonneg _)))
    (mul_nonneg (ha 2) (sq_nonneg _))) (mul_nonneg (hb 2) (sq_nonneg _))

private theorem evenPart_abs (C : Coefficients) (q : Fin 4 → ℝ) :
    evenPart C (fun i => |q i|) = evenPart C q := by
  have hfour (x : ℝ) : |x| ^ 4 = x ^ 4 := by
    calc
      |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := congrArg (fun z : ℝ => z ^ 2) (sq_abs x)
      _ = x ^ 4 := by ring
  simp [evenPart, hfour, mul_pow, sq_abs]

/-- The even part divided by the absolute value of the mixed monomial, in
three independent positive ratios of complementary coordinate products. -/
noncomputable def ratio (C : Coefficients) (x y z : ℝ) : ℝ :=
  C.near 0 * x + C.far 0 / x + C.near 1 * y + C.far 1 / y +
    C.near 2 * z + C.far 2 / z +
    C.diagonal 0 * (x * y * z) + C.diagonal 1 * (x / (y * z)) +
    C.diagonal 2 * (y / (x * z)) + C.diagonal 3 * (z / (x * y))

private theorem evenPart_eq_ratio (C : Coefficients) (q : Fin 4 → ℝ)
    (h0 : q 0 ≠ 0) (h1 : q 1 ≠ 0) (h2 : q 2 ≠ 0) (h3 : q 3 ≠ 0) :
    evenPart C q = product q * ratio C
      (q 0 * q 1 / (q 2 * q 3)) (q 0 * q 2 / (q 1 * q 3)) (q 0 * q 3 / (q 1 * q 2)) := by
  simp only [evenPart, Fin.sum_univ_four, ratio, product]
  field_simp
  ring

private theorem ratio_from_sqrts (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let q : Fin 4 → ℝ := ![√x * √y * √z, √x, √y, √z]
    q 0 * q 1 / (q 2 * q 3) = x ∧ q 0 * q 2 / (q 1 * q 3) = y ∧
      q 0 * q 3 / (q 1 * q 2) = z := by
  have hx' := (Real.sqrt_pos.2 hx).ne'
  have hy' := (Real.sqrt_pos.2 hy).ne'
  have hz' := (Real.sqrt_pos.2 hz).ne'
  change ((√x * √y * √z) * √x / (√y * √z) = x) ∧
    ((√x * √y * √z) * √y / (√x * √z) = y) ∧
    ((√x * √y * √z) * √z / (√x * √y) = z)
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = (√x) ^ 2 := by field_simp
      _ = x := Real.sq_sqrt hx.le
  · calc
      _ = (√y) ^ 2 := by field_simp
      _ = y := Real.sq_sqrt hy.le
  · calc
      _ = (√z) ^ 2 := by field_simp
      _ = z := Real.sq_sqrt hz.le

private theorem quartic_flip (C : Coefficients) (q : Fin 4 → ℝ) :
    quartic C ![-q 0, q 1, q 2, q 3] = evenPart C q - C.mixed * product q := by
  simp [quartic, product, evenPart, Fin.sum_univ_four]
  ring

theorem quartic_all_iff_ratios (C : Coefficients) (hC : C.Nonnegative) :
    (∀ q, 0 ≤ quartic C q) ↔
      ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → |C.mixed| ≤ ratio C x y z := by
  constructor
  · intro h x y z hx hy hz
    let q : Fin 4 → ℝ := ![√x * √y * √z, √x, √y, √z]
    have h0 : 0 < q 0 := mul_pos (mul_pos (Real.sqrt_pos.2 hx) (Real.sqrt_pos.2 hy))
      (Real.sqrt_pos.2 hz)
    have h1 : 0 < q 1 := Real.sqrt_pos.2 hx
    have h2 : 0 < q 2 := Real.sqrt_pos.2 hy
    have h3 : 0 < q 3 := Real.sqrt_pos.2 hz
    have hp : 0 < product q := mul_pos (mul_pos (mul_pos h0 h1) h2) h3
    obtain ⟨hxq, hyq, hzq⟩ := ratio_from_sqrts x y z hx hy hz
    have he := evenPart_eq_ratio C q h0.ne' h1.ne' h2.ne' h3.ne'
    change q 0 * q 1 / (q 2 * q 3) = x at hxq
    change q 0 * q 2 / (q 1 * q 3) = y at hyq
    change q 0 * q 3 / (q 1 * q 2) = z at hzq
    rw [hxq, hyq, hzq] at he
    have ha := h q
    rw [quartic, he] at ha
    have hb := h ![-q 0, q 1, q 2, q 3]
    rw [quartic_flip, he] at hb
    have hb' : C.mixed ≤ ratio C x y z := (mul_le_mul_iff_right₀ hp).mp (by linarith)
    have ha' : -C.mixed ≤ ratio C x y z := (mul_le_mul_iff_right₀ hp).mp (by linarith)
    exact abs_le.mpr ⟨by linarith, hb'⟩
  · intro h q
    by_cases hq : product q = 0
    · simpa [quartic, hq] using evenPart_nonnegative C hC q
    · let u (i : Fin 4) := |q i|
      have hu (i : Fin 4) : 0 < u i := by
        rw [abs_pos]
        intro hzero
        apply hq
        fin_cases i <;> simp_all [product]
      have hprod : 0 ≤ product u :=
        (mul_pos (mul_pos (mul_pos (hu 0) (hu 1)) (hu 2)) (hu 3)).le
      have habs : |product q| = product u := by simp [product, u, abs_mul]
      have he := evenPart_eq_ratio C u (hu 0).ne' (hu 1).ne' (hu 2).ne' (hu 3).ne'
      rw [show evenPart C u = evenPart C q from evenPart_abs C q] at he
      have hr := h (u 0 * u 1 / (u 2 * u 3)) (u 0 * u 2 / (u 1 * u 3))
        (u 0 * u 3 / (u 1 * u 2))
        (div_pos (mul_pos (hu 0) (hu 1)) (mul_pos (hu 2) (hu 3)))
        (div_pos (mul_pos (hu 0) (hu 2)) (mul_pos (hu 1) (hu 3)))
        (div_pos (mul_pos (hu 0) (hu 3)) (mul_pos (hu 1) (hu 2)))
      have hl := mul_le_mul_of_nonneg_right hr hprod
      have hm := neg_abs_le (C.mixed * product q)
      rw [abs_mul, habs] at hm
      rw [quartic, he]
      linarith

private theorem amgm_two (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * √(a * b) ≤ a + b := by
  rw [← sq_le_sq₀ (by positivity : 0 ≤ 2 * √(a * b)) (add_nonneg ha hb)]
  nlinarith [Real.sq_sqrt (mul_nonneg ha hb), sq_nonneg (a - b)]

private theorem reciprocal_bound_iff (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∀ z : ℝ, 0 < z → t ≤ a * z + b / z) ↔ t ≤ 2 * √(a * b) := by
  constructor
  · intro H
    by_cases h : t ≤ 0
    · exact h.trans (by positivity)
    have ht : 0 < t := lt_of_not_ge h
    by_cases ha0 : a = 0
    · let z := b / t + 1
      have hz : 0 < z := add_pos_of_nonneg_of_pos (div_nonneg hb ht.le) zero_lt_one
      have hh := H z hz
      rw [ha0, zero_mul, zero_add] at hh
      have hmul := (le_div_iff₀ hz).mp hh
      dsimp [z] at hmul
      rw [mul_add, mul_div_cancel₀ _ ht.ne', mul_one] at hmul
      linarith
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      by_cases hb0 : b = 0
      · have hpos : 0 < t / (2 * a) := by positivity
        have hh := H _ hpos
        rw [hb0, zero_div, add_zero] at hh
        have hle : a * (t / (2 * a)) = t / 2 := by field_simp
        rw [hle] at hh
        linarith
      · have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        let s := √(a * b)
        let z := s / a
        have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hap hbp)
        have hs2 : s ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha hb)
        have hz : 0 < z := div_pos hs hap
        have hza : a * z = s := by
          dsimp [z]
          field_simp
        have hzb : b / z = s := by
          apply (div_eq_iff hz.ne').mpr
          dsimp [z]
          field_simp
          nlinarith
        simpa only [hza, hzb, two_mul] using H z hz
  · intro h z hz
    have he : (a * z) * (b / z) = a * b := by field_simp
    refine h.trans ?_
    rw [← he]
    exact amgm_two _ _ (mul_nonneg ha hz.le) (div_nonneg hb hz.le)

private noncomputable def positiveCoeff (C : Coefficients) (x y : ℝ) : ℝ :=
  C.near 2 + C.diagonal 0 * x * y + C.diagonal 3 / (x * y)

private noncomputable def reciprocalCoeff (C : Coefficients) (x y : ℝ) : ℝ :=
  C.far 2 + C.diagonal 1 * x / y + C.diagonal 2 * y / x

private noncomputable def otherTerms (C : Coefficients) (x y : ℝ) : ℝ :=
  C.near 0 * x + C.far 0 / x + C.near 1 * y + C.far 1 / y

noncomputable def threshold (C : Coefficients) (x y : ℝ) : ℝ :=
  otherTerms C x y + 2 * √(positiveCoeff C x y * reciprocalCoeff C x y)

private theorem ratio_split (C : Coefficients) (x y z : ℝ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ratio C x y z = otherTerms C x y + positiveCoeff C x y * z +
      reciprocalCoeff C x y / z := by
  unfold ratio otherTerms positiveCoeff reciprocalCoeff
  field_simp
  ring

/-- The exact mixed-term threshold, after eliminating one of the three positive ratios. -/
theorem quartic_all_iff_threshold (C : Coefficients) (hC : C.Nonnegative) :
    (∀ q, 0 ≤ quartic C q) ↔ ∀ x y : ℝ, 0 < x → 0 < y → |C.mixed| ≤ threshold C x y := by
  rw [quartic_all_iff_ratios C hC]
  refine forall_congr' fun x => forall_congr' fun y => ?_
  by_cases hx : 0 < x <;> by_cases hy : 0 < y <;> simp only [hx, hy, true_implies,
    false_implies, implies_true]
  rw [show (∀ z, 0 < z → |C.mixed| ≤ ratio C x y z) ↔
      ∀ z, 0 < z → |C.mixed| - otherTerms C x y ≤
        positiveCoeff C x y * z + reciprocalCoeff C x y / z by
    apply forall_congr'
    intro z
    by_cases hz : 0 < z
    · simp only [hz, true_implies, ratio_split C x y z hx.ne' hy.ne' hz.ne']
      constructor <;> intro h <;> linarith
    · simp [hz]]
  have ha : 0 ≤ positiveCoeff C x y := by
    unfold positiveCoeff
    have h0 := hC.1 0
    have h3 := hC.1 3
    have h2 := hC.2.1 2
    positivity
  have hb : 0 ≤ reciprocalCoeff C x y := by
    unfold reciprocalCoeff
    have h1 := hC.1 1
    have h2 := hC.1 2
    have h3 := hC.2.2 2
    positivity
  rw [reciprocal_bound_iff _ _ _ ha hb]
  unfold threshold
  constructor <;> intro h <;> linarith

/-- The orientation and normalization of left quaternion multiplication. -/
theorem left_det (q : Fin 4 → ℝ) : (left q).det = (∑ i, q i ^ 2) ^ 2 := by
  calc
    _ = quartic (coefficients fun _ => 1) q := by
      rw [← Matrix.det_transpose (left q), Matrix.det_apply']
      simpa only [Matrix.transpose_apply, mul_one] using signed_sum_eq_quartic q (fun _ => 1)
    _ = _ := by
      norm_num [quartic, evenPart, product, coefficients, Fin.sum_univ_four,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring

theorem weight_sum_eq_quartic (q : Fin 4 → ℝ) (hq : ∑ i, q i ^ 2 = 1) (g : Perm → ℝ) :
    (∑ σ : Perm, weight (complexOrthogonal (leftOrthogonal q hq)) σ * g σ) =
      quartic (coefficients g) q := by
  let U := complexOrthogonal (leftOrthogonal q hq)
  have hd : U.val.det = 1 := by
    change ((left q).map Complex.ofReal).det = 1
    rw [show ((left q).map Complex.ofReal).det = ((left q).det : ℂ) from
      (RingHom.map_det Complex.ofRealHom (left q)).symm, left_det, hq]
    norm_num
  have hs : (star U.val).det = 1 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hd, star_one]
  change (∑ σ : Perm, weight U σ * g σ) = _
  rw [← signed_sum_eq_quartic]
  apply Finset.sum_congr rfl
  intro σ _
  have hp : (∏ i, U.val i (σ i)) = ((∏ i, left q i (σ i) : ℝ) : ℂ) :=
    (Complex.ofReal_prod Finset.univ (fun i => left q i (σ i))).symm
  rw [weight, hs, mul_one, hp, ← Complex.ofReal_intCast (Equiv.Perm.sign σ : ℤ),
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The chosen maximizing vertex gives the gap coefficients. -/
noncomputable def scoreGap (i j l : Fin 4) (c : Fin 4 → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ)
    (s : Perm) (σ : Perm) : ℝ :=
  f (DenseNodes.liftedVertex i j l c s) - f (DenseNodes.liftedVertex i j l c σ)

theorem support_iff_quartic (q : Fin 4 → ℝ) (hq : ∑ i, q i ^ 2 = 1)
    (i j l : Fin 4) (c : Fin 4 → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (s : Perm)
    (hs : ∀ σ, f (DenseNodes.liftedVertex i j l c σ) ≤ f (DenseNodes.liftedVertex i j l c s)) :
    DenseNodes.HasSupport (weight (complexOrthogonal (leftOrthogonal q hq))) i j l c f ↔
      0 ≤ quartic (coefficients (scoreGap i j l c f s)) q := by
  have hmass : (∑ σ : Perm, weight (complexOrthogonal (leftOrthogonal q hq)) σ) = 1 :=
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one _
  rw [← weight_sum_eq_quartic q hq]
  simp only [scoreGap, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul,
    sub_nonneg, DenseNodes.HasSupport]
  constructor
  · rintro ⟨t, ht⟩
    exact ht.trans (hs t)
  · exact fun h => ⟨s, h⟩

private theorem quartic_scale (C : Coefficients) (a : ℝ) (q : Fin 4 → ℝ) :
    quartic C (fun i => a * q i) = a ^ 4 * quartic C q := by
  simp only [quartic, evenPart, product, Fin.sum_univ_four]
  ring

private theorem quartic_all_iff_unit (C : Coefficients) :
    (∀ q, 0 ≤ quartic C q) ↔ ∀ q : Fin 4 → ℝ, (∑ i, q i ^ 2) = 1 → 0 ≤ quartic C q := by
  refine ⟨fun H q _ => H q, ?_⟩
  intro H q
  let m := ∑ i, q i ^ 2
  have hm0 : 0 ≤ m := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hm : m = 0
  · have hzero (i : Fin 4) : q i = 0 := by
      have hsq : q i ^ 2 ≤ m := Finset.single_le_sum (fun j _ => sq_nonneg (q j))
        (Finset.mem_univ _)
      nlinarith
    simp [quartic, evenPart, product, hzero]
  · let a := √m
    have ha : 0 < a := Real.sqrt_pos.2 (lt_of_le_of_ne hm0 (Ne.symm hm))
    let u (i : Fin 4) := q i / a
    have hu : (∑ i, u i ^ 2) = 1 := by
      simp only [u, div_pow, ← Finset.sum_div, a, Real.sq_sqrt hm0]
      exact div_self hm
    have he : (fun i => a * u i) = q := by
      funext i
      dsimp [u]
      field_simp
    calc
      0 ≤ a ^ 4 * quartic C u := mul_nonneg (by positivity) (H u hu)
      _ = quartic C q := by rw [← quartic_scale, he]

/-- The scalar threshold is equivalent to support for the whole left-isoclinic
family for fixed spectral data and functional. -/
theorem all_support_iff_threshold (i j l : Fin 4) (c : Fin 4 → ℂ)
    (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (s : Perm)
    (hs : ∀ σ, f (DenseNodes.liftedVertex i j l c σ) ≤ f (DenseNodes.liftedVertex i j l c s)) :
    (∀ q : Fin 4 → ℝ, ∀ hq : (∑ i, q i ^ 2) = 1,
      DenseNodes.HasSupport (weight (complexOrthogonal (leftOrthogonal q hq))) i j l c f) ↔
    ∀ x y : ℝ, 0 < x → 0 < y →
      |(coefficients (scoreGap i j l c f s)).mixed| ≤
        threshold (coefficients (scoreGap i j l c f s)) x y := by
  have hC : (coefficients (scoreGap i j l c f s)).Nonnegative :=
    coefficients_nonnegative _ (fun σ => sub_nonneg.mpr (hs σ))
  rw [← quartic_all_iff_threshold _ hC, quartic_all_iff_unit]
  exact forall_congr' fun q => forall_congr' fun hq => support_iff_quartic q hq i j l c f s hs

private noncomputable def remainingMix (C : Coefficients) (x : ℝ) : ℝ :=
  |C.mixed| - C.near 0 * x - C.far 0 / x

/-- The quadratic that selects the interval where the square-root bound matters. -/
noncomputable def activePolynomial (C : Coefficients) (x : ℝ) : ℝ[X] :=
  .C (remainingMix C x) * .X - .C (C.near 1) * .X ^ 2 - .C (C.far 1)

private noncomputable def positivePolynomial (C : Coefficients) (x : ℝ) : ℝ[X] :=
  .C (C.near 2) * .X + .C (C.diagonal 0 * x) * .X ^ 2 + .C (C.diagonal 3 / x)

private noncomputable def reciprocalPolynomial (C : Coefficients) (x : ℝ) : ℝ[X] :=
  .C (C.far 2) * .X + .C (C.diagonal 2 / x) * .X ^ 2 + .C (C.diagonal 1 * x)

/-- The quartic obtained by squaring on the active interval. -/
noncomputable def mixedGapPolynomial (C : Coefficients) (x : ℝ) : ℝ[X] :=
  .C 4 * positivePolynomial C x * reciprocalPolynomial C x - activePolynomial C x ^ 2

theorem mixedGap_derivative_degree (C : Coefficients) (x : ℝ) :
    (mixedGapPolynomial C x).derivative.natDegree ≤ 3 := by
  have hd : (mixedGapPolynomial C x).natDegree ≤ 4 := by
    unfold mixedGapPolynomial activePolynomial positivePolynomial reciprocalPolynomial
    compute_degree
  exact (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right hd 1)

private theorem positive_polynomials (C : Coefficients) (hC : C.Nonnegative) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ (positivePolynomial C x).eval y ∧ 0 ≤ (reciprocalPolynomial C x).eval y := by
  have h0 := hC.1 0
  have h1 := hC.1 1
  have h2 := hC.1 2
  have h3 := hC.1 3
  have ha := hC.2.1 2
  have hb := hC.2.2 2
  simp [positivePolynomial, reciprocalPolynomial]
  constructor <;> positivity

theorem threshold_iff_mixedGapPolynomial (C : Coefficients) (hC : C.Nonnegative)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    |C.mixed| ≤ threshold C x y ↔
      0 < (activePolynomial C x).eval y → 0 ≤ (mixedGapPolynomial C x).eval y := by
  have ha : (positivePolynomial C x).eval y = y * positiveCoeff C x y := by
    simp [positivePolynomial, positiveCoeff]
    field_simp
  have hb : (reciprocalPolynomial C x).eval y = y * reciprocalCoeff C x y := by
    simp [reciprocalPolynomial, reciprocalCoeff]
    field_simp
    ring
  obtain ⟨hap, hbp⟩ := positive_polynomials C hC x y hx.le hy.le
  rw [ha] at hap
  rw [hb] at hbp
  have hp : 0 ≤ positiveCoeff C x y * reciprocalCoeff C x y :=
    mul_nonneg (nonneg_of_mul_nonneg_right hap hy) (nonneg_of_mul_nonneg_right hbp hy)
  let root := 2 * y * √(positiveCoeff C x y * reciprocalCoeff C x y)
  have hroot : 0 ≤ root := by dsimp [root]; positivity
  have hg : (mixedGapPolynomial C x).eval y = root ^ 2 - (activePolynomial C x).eval y ^ 2 := by
    simp only [mixedGapPolynomial, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, ha, hb, root, mul_pow, Real.sq_sqrt hp]
    ring
  have hs : |C.mixed| * y - threshold C x y * y = (activePolynomial C x).eval y - root := by
    simp [activePolynomial, remainingMix, threshold, root, otherTerms]
    field_simp
    ring
  have he : |C.mixed| ≤ threshold C x y ↔ (activePolynomial C x).eval y ≤ root := by
    calc
      |C.mixed| ≤ threshold C x y ↔ |C.mixed| * y ≤ threshold C x y * y :=
        (mul_le_mul_iff_left₀ hy).symm
      _ ↔ _ := by rw [← sub_nonpos, hs, sub_nonpos]
  rw [he, hg]
  constructor
  · intro h hy'
    exact sub_nonneg.mpr ((sq_le_sq₀ hy'.le hroot).mpr h)
  · intro h
    by_cases hpos : 0 < (activePolynomial C x).eval y
    · exact (sq_le_sq₀ hpos.le hroot).mp (sub_nonneg.mp (h hpos))
    · exact (le_of_not_gt hpos).trans hroot

private theorem mixedGap_at_boundary (C : Coefficients) (hC : C.Nonnegative) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : (activePolynomial C x).eval y = 0) :
    0 ≤ (mixedGapPolynomial C x).eval y := by
  obtain ⟨hp, hq⟩ := positive_polynomials C hC x y hx hy
  simp only [mixedGapPolynomial, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, ha, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  positivity

/-- For a fixed first ratio, check the cubic critical points on the active
interval, and the sign at infinity if that interval is unbounded. -/
def finiteThreshold (C : Coefficients) (x : ℝ) : Prop :=
  let G := mixedGapPolynomial C x
  (C.near 1 = 0 → 0 < remainingMix C x → 0 ≤ G.leadingCoeff) ∧
    (∀ y : ℝ, 0 < y → 0 < (activePolynomial C x).eval y →
      G.derivative ≠ 0 → G.derivative.eval y = 0 → 0 ≤ G.eval y)

private theorem active_at_large (C : Coefficients) (hC : C.Nonnegative) (x : ℝ)
    (hna : C.near 1 = 0) (hM : 0 < remainingMix C x) (y : ℝ)
    (hy : C.far 1 / remainingMix C x + 1 ≤ y) :
    0 < y ∧ 0 < (activePolynomial C x).eval y := by
  have hCfar := hC.2.2 1
  have hdiv := div_nonneg hCfar hM.le
  have hmul := (div_lt_iff₀ hM).mp (show C.far 1 / remainingMix C x < y by linarith)
  simp [activePolynomial, hna]
  constructor <;> linarith

theorem quartic_all_iff_finite_threshold (C : Coefficients) (hC : C.Nonnegative) :
    (∀ q, 0 ≤ quartic C q) ↔ ∀ x : ℝ, 0 < x → finiteThreshold C x := by
  rw [quartic_all_iff_threshold C hC]
  constructor
  · intro H x hx
    let G := mixedGapPolynomial C x
    have H' (y : ℝ) (hy : 0 < y) (ha : 0 < (activePolynomial C x).eval y) : 0 ≤ G.eval y :=
      (threshold_iff_mixedGapPolynomial C hC x y hx hy).mp (H x y hx hy) ha
    refine ⟨?_, fun y hy ha _ _ => H' y hy ha⟩
    intro hna hM
    change 0 ≤ G.leadingCoeff
    let B := C.far 1 / remainingMix C x + 1
    by_contra! hnegative
    by_cases hdegree : 0 < G.degree
    · have hneg := (G.tendsto_atBot_of_leadingCoeff_nonpos hdegree hnegative.le).eventually_lt_atBot 0
      obtain ⟨y, hy, hn⟩ := ((Filter.eventually_ge_atTop B).and hneg).exists
      obtain ⟨hpos, hactive⟩ := active_at_large C hC x hna hM y hy
      exact hn.not_ge (H' y hpos hactive)
    · have hconst := Polynomial.eq_C_of_degree_le_zero (le_of_not_gt hdegree)
      obtain ⟨hpos, hactive⟩ := active_at_large C hC x hna hM B le_rfl
      have he : G.eval B = G.leadingCoeff := by rw [hconst]; simp
      exact hnegative.not_ge (he ▸ H' B hpos hactive)
  · intro H x y hx hy
    apply (threshold_iff_mixedGapPolynomial C hC x y hx hy).mpr
    intro hactive
    by_contra! hneg
    let A := activePolynomial C x
    let G := mixedGapPolynomial C x
    let K := {z : ℝ | 0 ≤ z ∧ 0 ≤ A.eval z ∧ G.eval z ≤ G.eval y}
    have hnonzero : G.derivative ≠ 0 := by
      intro hzero
      have hA0 : A.eval 0 ≤ 0 := by simp [A, activePolynomial, hC.2.2 1]
      obtain ⟨z, hz, hz0⟩ := (intermediate_value_Icc hy.le A.continuous.continuousOn)
        (show 0 ∈ Set.Icc (A.eval 0) (A.eval y) from ⟨hA0, hactive.le⟩)
      have hg : G = Polynomial.C (G.coeff 0) := Polynomial.eq_C_of_derivative_eq_zero hzero
      have hG : 0 ≤ G.eval z := mixedGap_at_boundary C hC x z hx.le hz.1 hz0
      have hval : G.eval y = G.eval z := by rw [hg]; simp
      rw [← hval] at hG
      exact hneg.not_ge hG
    have hK : IsClosed K :=
      (isClosed_le continuous_const continuous_id).inter
        ((isClosed_le continuous_const A.continuous).inter
          (isClosed_le G.continuous continuous_const))
    have hcompact : IsCompact K := by
      by_cases hnear : 0 < C.near 1
      · have hbnd : K ⊆ Set.Icc 0 (|remainingMix C x| / C.near 1 + 1) := by
          intro z hz
          refine ⟨hz.1, ?_⟩
          by_contra! hz'
          have hzpos : 0 < z := lt_of_lt_of_le (by positivity)
            (show |remainingMix C x| / C.near 1 + 1 ≤ z from hz'.le)
          have hh : |remainingMix C x| / C.near 1 < z := by linarith
          have hprod := (div_lt_iff₀ hnear).mp hh
          have hmul : z * (remainingMix C x - z * C.near 1) < 0 :=
            mul_neg_of_pos_of_neg hzpos (by linarith [le_abs_self (remainingMix C x)])
          have he := hz.2.1
          simp [A, activePolynomial] at he
          nlinarith [hC.2.2 1]
        exact isCompact_Icc.of_isClosed_subset hK hbnd
      · have hna : C.near 1 = 0 := le_antisymm (le_of_not_gt hnear) (hC.2.1 1)
        have hM : 0 < remainingMix C x := by
          by_contra! hn
          have hbad := mul_nonpos_of_nonpos_of_nonneg hn hy.le
          simp [activePolynomial, hna] at hactive
          linarith [hC.2.2 1]
        have hLC : 0 ≤ G.leadingCoeff := (H x hx).1 hna hM
        have hdeg : 0 < G.degree := by
          by_contra! hh
          have hg := Polynomial.eq_C_of_degree_le_zero hh
          have hz : G.derivative = 0 := by rw [hg, Polynomial.derivative_C]
          exact hnonzero hz
        obtain ⟨B, hB⟩ := Filter.eventually_atTop.1
          ((G.tendsto_atTop_of_leadingCoeff_nonneg hdeg hLC).eventually_gt_atTop (G.eval y))
        have hbnd : K ⊆ Set.Icc 0 B := by
          intro z hz
          refine ⟨hz.1, ?_⟩
          by_contra! hz'
          exact (hB z hz'.le).not_ge hz.2.2
        exact isCompact_Icc.of_isClosed_subset hK hbnd
    have hKy : y ∈ K := ⟨hy.le, hactive.le, le_rfl⟩
    obtain ⟨z, hz, hmin⟩ := hcompact.exists_isMinOn ⟨y, hKy⟩ G.continuous.continuousOn
    have hzneg : G.eval z < 0 := (hmin hKy).trans_lt hneg
    have hza : 0 < A.eval z := by
      by_contra! hz'
      have he : A.eval z = 0 := le_antisymm hz' hz.2.1
      exact hzneg.not_ge (mixedGap_at_boundary C hC x z hx.le hz.1 he)
    have hzp : 0 < z := by
      by_contra! hn
      have he : z = 0 := le_antisymm hn hz.1
      rw [he] at hza
      simp [A, activePolynomial] at hza
      linarith [hC.2.2 1]
    have ho : IsOpen {z : ℝ | 0 < z ∧ 0 < A.eval z} :=
      (isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_const A.continuous)
    have hl : IsLocalMin (fun u => G.eval u) z := by
      filter_upwards [ho.mem_nhds (show z ∈ {u : ℝ | 0 < u ∧ 0 < A.eval u} from ⟨hzp, hza⟩)]
        with u hu
      by_cases hGu : G.eval u ≤ G.eval y
      · exact hmin (show u ∈ K from ⟨hu.1.le, hu.2.le, hGu⟩)
      · exact (hmin hKy).trans (le_of_not_ge hGu)
    have hder : G.derivative.eval z = 0 := by
      simpa only [Polynomial.deriv] using hl.deriv_eq_zero
    exact hzneg.not_ge ((H x hx).2 z hzp hza hnonzero hder)

/-- When the second pair is present, the active interval is bounded and only
the cubic critical points need checking. -/
theorem quartic_all_iff_critical (C : Coefficients) (hC : C.Nonnegative) (hnear : 0 < C.near 1) :
    (∀ q, 0 ≤ quartic C q) ↔ ∀ x y : ℝ, 0 < x → 0 < y →
      0 < (activePolynomial C x).eval y → (mixedGapPolynomial C x).derivative ≠ 0 →
      (mixedGapPolynomial C x).derivative.eval y = 0 →
      0 ≤ (mixedGapPolynomial C x).eval y := by
  rw [quartic_all_iff_finite_threshold C hC]
  exact ⟨fun h x y hx => (h x hx).2 y,
    fun h x hx => ⟨fun hzero => (hnear.ne' hzero).elim, fun y => h x y hx⟩⟩

theorem all_support_iff_finite_threshold (i j l : Fin 4) (c : Fin 4 → ℂ)
    (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (s : Perm)
    (hs : ∀ σ, f (DenseNodes.liftedVertex i j l c σ) ≤ f (DenseNodes.liftedVertex i j l c s)) :
    (∀ q : Fin 4 → ℝ, ∀ hq : (∑ i, q i ^ 2) = 1,
      DenseNodes.HasSupport (weight (complexOrthogonal (leftOrthogonal q hq))) i j l c f) ↔
    ∀ x : ℝ, 0 < x → finiteThreshold (coefficients (scoreGap i j l c f s)) x := by
  let C := coefficients (scoreGap i j l c f s)
  have hC : C.Nonnegative := coefficients_nonnegative _ (fun σ => sub_nonneg.mpr (hs σ))
  exact (all_support_iff_threshold i j l c f s hs).trans
    ((quartic_all_iff_threshold C hC).symm.trans (quartic_all_iff_finite_threshold C hC))

/-- For fixed spectral data, the isoclinic support test is a one-parameter
family of finite polynomial checks whenever the second pair is present. -/
theorem all_support_iff_critical (i j l : Fin 4) (c : Fin 4 → ℂ)
    (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (s : Perm)
    (hs : ∀ σ, f (DenseNodes.liftedVertex i j l c σ) ≤ f (DenseNodes.liftedVertex i j l c s))
    (hnear : 0 < (coefficients (scoreGap i j l c f s)).near 1) :
    let C := coefficients (scoreGap i j l c f s)
    (∀ q : Fin 4 → ℝ, ∀ hq : (∑ i, q i ^ 2) = 1,
      DenseNodes.HasSupport (weight (complexOrthogonal (leftOrthogonal q hq))) i j l c f) ↔
    ∀ x y : ℝ, 0 < x → 0 < y → 0 < (activePolynomial C x).eval y →
      (mixedGapPolynomial C x).derivative ≠ 0 → (mixedGapPolynomial C x).derivative.eval y = 0 →
      0 ≤ (mixedGapPolynomial C x).eval y := by
  let C := coefficients (scoreGap i j l c f s)
  have hC : C.Nonnegative := coefficients_nonnegative _ (fun σ => sub_nonneg.mpr (hs σ))
  change _ ↔ _
  exact (all_support_iff_threshold i j l c f s hs).trans
    ((quartic_all_iff_threshold C hC).symm.trans (quartic_all_iff_critical C hC hnear))

end OMA.MDO4.Isoclinic
