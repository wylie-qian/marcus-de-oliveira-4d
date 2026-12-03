import MDO4.BudgetSymmetry
import MDO4.SpectralCoefficientBound
import MDO4.SpectralEliminantContinuity

/-! Integer section identities and pointwise polynomial positivity imply actual unitary budgets. -/

namespace OMA.MDO4.SectionBudget

open scoped BigOperators Matrix
open BlockGapCoordinates (exceptional ordinary ordinaryCost expectation)
open BlockGapRelabel (Mat rankTwoGap)
open BudgetSymmetry (BudgetOn)
open SevenContactTarget (positiveSupport)
open SpectralCubic (coordinates products ones)
open SpectralMatching (basisIndex)
open SpectralCoefficientBound (sectionGap)
open SpectralEliminant (eliminant)
open SpectralOrbit (Unitary4)

noncomputable section

private def scaleFirstRow (r : ℝ) (A : Mat) : Mat :=
  Matrix.diagonal (fun i : Fin 4 => if i = 0 then (r : ℂ) else 1) * A

private theorem products_scaleFirstRow (r : ℝ) (A : Mat) (p : Fin 24) :
    products (scaleFirstRow r A) p = (r : ℂ) * products A p := by
  simp [products, scaleFirstRow, Matrix.diagonal_mul, Fin.prod_univ_four, mul_assoc]

private theorem real_coordinates_scaleFirstRow (r : ℝ) (A : Mat) (j : Fin 14) :
    (coordinates (scaleFirstRow r A) j).re = r * (coordinates A j).re := by
  simpa only [coordinates, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    using congrArg Complex.re (products_scaleFirstRow r A (basisIndex j))

/-- The gap divided by its positive exceptional coefficient is still a genuine matching gap,
so the eliminant vanishes on it even at zero quadratic invariant. -/
theorem eliminant_zero_of_scaled_gap (A : Mat) (M μ : ℝ) (g : Fin 14 → ℝ)
    (hr : A.rank ≤ 2) (hμ : 0 < μ)
    (hgap : ∀ j, M - (coordinates A j).re = μ*g j) : eliminant g = 0 := by
  let B := scaleFirstRow μ⁻¹ A
  have hB : B.rank ≤ 2 := (Matrix.rank_mul_le_right _ _).trans hr
  apply SpectralEliminant.eliminant_zero_of_every_rank_two (M/μ) B hB
  funext j
  simp only [Pi.sub_apply, Pi.smul_apply, ones, smul_eq_mul, mul_one]
  rw [show (coordinates B j).re = _ from real_coordinates_scaleFirstRow μ⁻¹ A j]
  field_simp [hμ.ne']
  linarith only [hgap j]

/-- Evaluate an integer section polynomial at real ordinary coefficients. -/
def evaluate {s : ℕ} (x : Fin s → ℝ) : MvPolynomial (Fin s) ℤ →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x

theorem evaluate_sectionGap {s : ℕ} (axes : Fin s → Fin 13) (x : Fin s → ℝ) (i : Fin 14) :
    evaluate x (sectionGap axes i) = exceptional (basisIndex i) +
      ∑ a, x a * ordinary (axes a) (basisIndex i) := by
  simp only [evaluate, sectionGap, exceptional, ordinary, map_add, map_sum, map_mul,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Int.coe_castRingHom]

private theorem sum_over_axes {s : ℕ} (axes : Fin s ↪ Fin 13) (x : Fin 13 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hS : positiveSupport x ⊆ Finset.univ.map axes)
    (f : Fin 13 → ℝ) : (∑ i, x i * f i) = ∑ i, x (axes i) * f (axes i) := by
  classical
  have hs : (∑ i, x i*f i) = ∑ i ∈ Finset.univ.map axes, x i*f i := by
    apply Eq.symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hnot : ¬ 0 < x i := fun hp => hi (hS (by simpa [positiveSupport] using hp))
    rw [le_antisymm (le_of_not_gt hnot) (hx i), zero_mul]
  rw [hs, Finset.sum_map]

/-- On the specified support, only the coordinates it contains have to be strictly positive. -/
private theorem budgetOn_of_square_with_support {s : ℕ} (axes : Fin s ↪ Fin 13) {S : Finset (Fin 13)}
    (hS : S ⊆ Finset.univ.map axes) (q : MvPolynomial (Fin s) ℤ)
    (hsquare : eliminant (sectionGap axes) = -(432 : MvPolynomial (Fin s) ℤ) * q^2)
    (hpositive : ∀ (U : Unitary4) (y : Fin s → ℝ), (∀ a, 0 ≤ y a) → (∀ a, axes a ∈ S → 0 < y a) →
      (∑ a, y a * ordinaryCost (weight U) (axes a)) < -expectation (weight U) exceptional →
      0 < evaluate y q) : BudgetOn S := by
  intro U A M μ x hA hμ hx hgap hsupport _
  by_contra! hbad
  let y : Fin s → ℝ := x ∘ axes
  have hsum (f : Fin 13 → ℝ) : (∑ i, x i * f i) = ∑ a, y a * f (axes a) :=
    sum_over_axes axes x hx (hsupport.symm ▸ hS) f
  rw [hsum] at hbad
  have hq := hpositive U y (fun a => hx (axes a)) (fun a ha => by
    have h : axes a ∈ positiveSupport x := hsupport.symm ▸ ha
    exact (Finset.mem_filter.mp h).2) hbad
  let g := evaluate y ∘ sectionGap axes
  have hg (i : Fin 14) : M-(coordinates A i).re = μ*g i := by
    have ht := hgap (basisIndex i)
    change M-(coordinates A i).re = _ at ht
    change M-(coordinates A i).re = μ*evaluate y (sectionGap axes i)
    rw [evaluate_sectionGap, ← hsum (fun j => ordinary j (basisIndex i))]
    exact ht
  have he := eliminant_zero_of_scaled_gap A M μ g hA hμ hg
  have hmap := SpectralEliminant.map_eliminant (evaluate y) (sectionGap axes)
  change evaluate y (eliminant (sectionGap axes)) = eliminant g at hmap
  rw [hsquare, he, map_mul, map_neg, map_ofNat, map_pow] at hmap
  exact (mul_ne_zero (by norm_num : -(432 : ℝ) ≠ 0) (pow_ne_zero _ hq.ne')) hmap

/-- An exact section square and positivity on its strict ordinary budget give the canonical
unitary budget for every support contained in the listed axes. -/
theorem budgetOn_of_section_square {s : ℕ} (axes : Fin s ↪ Fin 13) {S : Finset (Fin 13)}
    (hS : S ⊆ Finset.univ.map axes) (q : MvPolynomial (Fin s) ℤ)
    (hsquare : eliminant (sectionGap axes) = -(432 : MvPolynomial (Fin s) ℤ) * q^2)
    (hpositive : ∀ (U : Unitary4) (y : Fin s → ℝ), (∀ a, 0 ≤ y a) →
      (∑ a, y a * ordinaryCost (weight U) (axes a)) < -expectation (weight U) exceptional →
      0 < evaluate y q) : BudgetOn S :=
  budgetOn_of_square_with_support axes hS q hsquare (fun U y hy _ => hpositive U y hy)

/-- For the full listed support, strict positivity on the open orthant suffices. -/
theorem budgetOn_of_interior_square {s : ℕ} (axes : Fin s ↪ Fin 13) (q : MvPolynomial (Fin s) ℤ)
    (hsquare : eliminant (sectionGap axes) = -(432 : MvPolynomial (Fin s) ℤ) * q^2)
    (hpositive : ∀ (U : Unitary4) (y : Fin s → ℝ), (∀ a, 0 < y a) →
      (∑ a, y a * ordinaryCost (weight U) (axes a)) < -expectation (weight U) exceptional →
      0 < evaluate y q) : BudgetOn (Finset.univ.map axes) :=
  budgetOn_of_square_with_support axes (Finset.Subset.refl _) q hsquare (fun U y _ hp =>
    hpositive U y (fun a => hp a (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩)))

/-- Nonnegative integer coefficients with a positive constant give strictly positive
evaluation at all nonnegative real assignments. -/
theorem evaluate_pos_of_nonneg_coeff {s : ℕ} (q : MvPolynomial (Fin s) ℤ)
    (hc : ∀ m, 0 ≤ q.coeff m) (hconstant : 0 < q.coeff 0)
    (x : Fin s → ℝ) (hx : ∀ a, 0 ≤ x a) : 0 < evaluate x q := by
  have hm : (0 : Fin s →₀ ℕ) ∈ q.support := MvPolynomial.mem_support_iff.mpr hconstant.ne'
  let term (m : Fin s →₀ ℕ) : ℝ := (Int.castRingHom ℝ) (q.coeff m) * ∏ a, (x a)^(m a)
  have hterm (m : Fin s →₀ ℕ) : 0 ≤ term m := by
    apply mul_nonneg
    · change 0 ≤ ((q.coeff m : ℤ) : ℝ)
      exact_mod_cast hc m
    · exact Finset.prod_nonneg fun a _ => pow_nonneg (hx a) (m a)
  change 0 < q.eval₂ (Int.castRingHom ℝ) x
  rw [MvPolynomial.eval₂_eq']
  change 0 < ∑ m ∈ q.support, term m
  have hzero : 0 < term 0 := by
    have hc₀ : (0 : ℝ) < ((q.coeff 0 : ℤ) : ℝ) := by exact_mod_cast hconstant
    simpa [term] using hc₀
  exact hzero.trans_le (Finset.single_le_sum (fun m _ => hterm m) hm)

/-- A section square with nonnegative coefficients and positive constant passes the actual
budget on every support contained in the axes. -/
theorem budgetOn_of_nonneg_section_square {s : ℕ} (axes : Fin s ↪ Fin 13) {S : Finset (Fin 13)}
    (hS : S ⊆ Finset.univ.map axes) (q : MvPolynomial (Fin s) ℤ)
    (hsquare : eliminant (sectionGap axes) = -(432 : MvPolynomial (Fin s) ℤ) * q^2)
    (hc : ∀ m, 0 ≤ q.coeff m) (hconstant : 0 < q.coeff 0) : BudgetOn S :=
  budgetOn_of_section_square axes hS q hsquare
    (fun _ y hy _ => evaluate_pos_of_nonneg_coeff q hc hconstant y hy)

/-- Every normalized rank-two lift is a zero of a certified section factor. -/
theorem evaluate_zero_of_matching {s : ℕ} (axes : Fin s → Fin 13) (q : MvPolynomial (Fin s) ℤ)
    (hsquare : eliminant (sectionGap axes) = -(432 : MvPolynomial (Fin s) ℤ)*q^2)
    (B : Mat) (hB : B.rank ≤ 2) (m : ℝ) (y : Fin s → ℝ)
    (hm : ∀ p, (products B p).re = m-(exceptional p+∑ a, y a*ordinary (axes a) p)) :
    evaluate y q = 0 := by
  let g := evaluate y ∘ sectionGap axes
  have hz : eliminant g = 0 := by
    apply SpectralEliminant.eliminant_zero_of_every_rank_two m B hB
    funext i
    simpa only [coordinates,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ones,mul_one,g,
      Function.comp_apply,evaluate_sectionGap] using hm (basisIndex i)
  have he := SpectralEliminant.map_eliminant (evaluate y) (sectionGap axes)
  change evaluate y (eliminant (sectionGap axes)) = eliminant g at he
  rw [hsquare,hz,map_mul,map_neg,map_ofNat,map_pow] at he
  by_contra h
  exact (mul_ne_zero (by norm_num : -(432 : ℝ) ≠ 0) (pow_ne_zero 2 h)) he

/-- A square certificate gives a signed root on every actual rank-two lift. A section
can exclude this root using any of its 24 products and the cost of the same unitary. -/
theorem budgetOn_of_square_exclusion {s : ℕ} (axes : Fin s ↪ Fin 13) {S : Finset (Fin 13)}
    (hS : S ⊆ Finset.univ.map axes) (q : MvPolynomial (Fin s) ℤ)
    (hsquare : eliminant (sectionGap axes) = -(432 : MvPolynomial (Fin s) ℤ)*q^2)
    (hn : ∀ (U : Unitary4) (B : Mat) (m : ℝ) (y : Fin s → ℝ), B.rank ≤ 2 →
      (∀ a, 0 ≤ y a) → (∀ a, axes a ∈ S → 0 < y a) →
      (∑ a, y a*ordinaryCost (weight U) (axes a)) < -expectation (weight U) exceptional →
      (∀ p, (products B p).re = m-(exceptional p+∑ a, y a*ordinary (axes a) p)) →
      evaluate y q = 0 → False) : BudgetOn S := by
  intro U A M μ x hA hμ hx hg hs _
  apply le_of_not_gt
  intro hc
  let y : Fin s → ℝ := x ∘ axes
  let B := scaleFirstRow μ⁻¹ A
  have hB : B.rank ≤ 2 := (Matrix.rank_mul_le_right _ _).trans hA
  have hsum (f : Fin 13 → ℝ) : (∑ i, x i*f i) = ∑ a, y a*f (axes a) :=
    sum_over_axes axes x hx (hs.symm ▸ hS) f
  rw [hsum] at hc
  have hm (p : Fin 24) : (products B p).re = M/μ-(exceptional p+∑ a, y a*ordinary (axes a) p) := by
    have hp := hg p
    change M-(products A p).re = _ at hp
    rw [hsum] at hp
    rw [products_scaleFirstRow]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    field_simp [hμ.ne']
    linarith only [hp]
  apply hn U B (M/μ) y hB (fun a => hx _) (fun a ha =>
    (Finset.mem_filter.mp (hs.symm ▸ ha : axes a ∈ positiveSupport x)).2) hc hm
  exact evaluate_zero_of_matching axes q hsquare B hB (M/μ) y hm

end

end OMA.MDO4.SectionBudget
