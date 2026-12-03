import MDO4.WeightedRowBound
import MDO4.ProductCone

/-! A disk containing every matching product also bounds the unitary mean when centered at zero. -/
namespace OMA.MDO4.MatchingDisk

open scoped BigOperators Matrix
open ProductCone (Label Mat Perm products)

private theorem row_mass_one (U : unitary (Matrix Label Label ℂ)) (i : Label) :
    ∑ j, rowMarginal U i j = 1 := by
  have h := congrArg (fun A : Mat => (A i i).re) (Unitary.coe_mul_star_self U)
  simpa [rowMarginal_eq_normSq, Matrix.mul_apply, Complex.mul_conj] using h

private theorem unit_radius (U : unitary (Matrix Label Label ℂ)) (A : Mat)
    (h : ∀ s, ‖products A s‖ ≤ 1) :
    ‖∑ s : Perm, (weight U s : ℂ) * products A s‖ ≤ 1 := by
  obtain ⟨B, _, hprod, hb⟩ := ProductCone.exists_bounded_representative A (le_refl 1) h
  rw [← hprod]
  have hrow (i : Label) : ∑ j, rowMarginal U i j * Complex.normSq (B i j) ≤ 1 := by
    rw [← row_mass_one U i]
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_of_le_one_right
    · rw [rowMarginal_eq_normSq]
      exact Complex.normSq_nonneg _
    · rw [Complex.normSq_eq_norm_sq]
      nlinarith [hb i j, norm_nonneg (B i j), sq_nonneg (1 - ‖B i j‖)]
  have hdet := WeightedRowBound.weighted_complex_product_sq_le U B
  change Complex.normSq (∑ s : Perm, (weight U s : ℂ) * products B s) ≤ _ at hdet
  have hnonneg (i : Label) : 0 ≤ ∑ j, rowMarginal U i j * Complex.normSq (B i j) := by
    simp_rw [rowMarginal_eq_normSq]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  have ht := Finset.prod_le_prod (s := Finset.univ) (fun i _ => hnonneg i) (fun i _ => hrow i)
  have hs : ‖∑ s : Perm, (weight U s : ℂ) * products B s‖ ^ 2 ≤ 1 := by
    simpa only [Complex.normSq_eq_norm_sq, Finset.prod_const_one] using hdet.trans ht
  nlinarith only [hs, sq_nonneg (‖∑ s : Perm, (weight U s : ℂ) * products B s‖ - 1)]

/-- For an arbitrary complex four-by-four matrix, the modulus of the unitary
weighted mean is bounded by any common upper bound for the matching moduli. -/
theorem norm_mean_le (U : unitary (Matrix Label Label ℂ)) (A : Mat) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ s, ‖products A s‖ ≤ R) :
    ‖∑ s : Perm, (weight U s : ℂ) * products A s‖ ≤ R := by
  rcases hR.eq_or_lt with hr | hpos
  · have hz (s : Perm) : products A s = 0 := norm_le_zero_iff.mp (hr ▸ h s)
    simp [hz, ← hr]
  let d : Label → ℂ := fun i => if i = 0 then (R : ℂ)⁻¹ else 1
  let B : Mat := Matrix.diagonal d * A
  have hd : ∏ i, d i = (R : ℂ)⁻¹ := by simp [d]
  have hp (s : Perm) : products B s = (R : ℂ)⁻¹ * products A s := by
    simp only [B, products, Matrix.diagonal_mul, Finset.prod_mul_distrib, hd]
  have hb (s : Perm) : ‖products B s‖ ≤ 1 := by
    rw [hp, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, ← div_eq_inv_mul]
    exact (div_le_one hpos).mpr (h s)
  have hbnd := unit_radius U B hb
  simp_rw [hp, mul_left_comm _ (R : ℂ)⁻¹, ← Finset.mul_sum] at hbnd
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, ← div_eq_inv_mul] at hbnd
  exact (div_le_one hpos).mp hbnd

/-- The normalized lifted H2 vertices satisfy every complex modulus test with
the retained rows fixed before the nodes and the two functional coefficients. -/
theorem lifted_modulus_support (U : unitary (Matrix Label Label ℂ))
    (c : Label → ℂ) (α β : ℂ) :
    let p (s : Perm) := c (s 0) * (1 + c (s 1)) * (α + β * c (s 2))
    ∃ s : Perm, ‖∑ t : Perm, (weight U t : ℂ) * p t‖ ≤ ‖p s‖ := by
  intro p
  let A : Mat := Matrix.of ![c, fun j => 1 + c j, fun j => α + β * c j, fun _ => 1]
  have ha (s : Perm) : products A s = p s := by
    simp [A, p, products, Fin.prod_univ_four]
  obtain ⟨s, _, hs⟩ := Finset.univ.exists_max_image (fun s : Perm => ‖p s‖) Finset.univ_nonempty
  have h := norm_mean_le U A (norm_nonneg (p s))
    (fun t => (congrArg norm (ha t)).trans_le (hs t (Finset.mem_univ t)))
  exact ⟨s, by simpa only [ha] using h⟩

/-- When the translated scores are again matching products, a disk bound gives
the corresponding upper support bound on the real parts of the original scores. -/
theorem translated_support (U : unitary (Matrix Label Label ℂ)) (p : Perm → ℂ)
    (A : Mat) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) (hp : ∀ s, products A s = p s - z)
    (h : ∀ s, ‖p s - z‖ ≤ R) : (∑ s, weight U s * (p s).re) ≤ z.re + R := by
  have hmass : ∑ s : Perm, weight U s = 1 := by
    have hs := row_mass_one U 0
    unfold rowMarginal at hs
    rw [Finset.sum_comm] at hs
    simpa using hs
  have b := norm_mean_le U A hR (fun s => hp s ▸ h s)
  have hb := (Complex.re_le_norm _).trans b
  simp only [Complex.re_sum, hp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.sub_re, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hmass, one_mul, Complex.im_sum, Finset.sum_const_zero] at hb
  linarith only [hb]

/-- The two independent swaps give the same eight entries on the two sides. -/
theorem disjoint_swap_rectangle (A : Mat) :
    products A 1 * products A (Equiv.swap 0 1 * Equiv.swap 2 3) =
      products A (Equiv.swap 0 1) * products A (Equiv.swap 2 3) := by
  simp [products, Fin.prod_univ_four, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  ring

/-- On any matching rectangle with unequal diagonal sums, the only additive
translation that is still a matching array is zero. -/
theorem translation_eq_zero_of_rectangle (p q r s : Perm)
    (rectangle : ∀ C : Mat, products C p * products C s = products C q * products C r)
    (A B : Mat) (z : ℂ) (ht : ∀ t, products B t = products A t - z)
    (hne : products A p + products A s ≠ products A q + products A r) : z = 0 := by
  have h := rectangle B
  simp only [ht] at h
  have hz : z * (products A p + products A s - (products A q + products A r)) = 0 := by
    linear_combination rectangle A - h
  exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne)

/-- For the lifted nodes 1, 2, 3, 5 and the functional Re(P+Q), the rectangle
has products 12, 16, 18, 24. Every realizable translation has zero center. -/
theorem lifted_translation_zero (B : Mat) (z : ℂ)
    (h : let c : Label → ℂ := ![1,2,3,5]
         ∀ t : Perm, products B t = c (t 0) * (1+c (t 1)) * (1+c (t 2)) - z) : z = 0 := by
  let c : Label → ℂ := ![1,2,3,5]
  change ∀ t : Perm, products B t = c (t 0) * (1+c (t 1)) * (1+c (t 2)) - z at h
  have ha : ∀ i : Label, Equiv.swap (0 : Label) 1 i = ![1,0,2,3] i := by decide +kernel
  have hb : ∀ i : Label, Equiv.swap (2 : Label) 3 i = ![0,1,3,2] i := by decide +kernel
  have hc : ∀ i : Label, (Equiv.swap (0 : Label) 1 * Equiv.swap 2 3 : Perm) i = ![1,0,3,2] i :=
    by decide +kernel
  have hr := disjoint_swap_rectangle B
  norm_num [h, c, ha, hb, hc, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three] at hr
  linear_combination -(1/2 : ℂ) * hr

end OMA.MDO4.MatchingDisk
