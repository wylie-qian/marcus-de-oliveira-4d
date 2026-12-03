import MDO4.PairedSingletonSpectral
import MDO4.PairedSingletonBoundary
import MDO4.SixChamberTriangleCosts
import MDO4.SixKroneckerBatch59
import MDO4.SixKroneckerSquare

/-! The two-singleton crossed triangle passes the strict unitary budget by a paired rectangle. -/

namespace OMA.MDO4.PairedSingletonBudget

open Matrix SpectralCubic
open PairedSingletonSpectral (gap score)
open SixChamberTriangleFactors (axes terms)
open SixChamberTriangleDomain (Admissible)
open BlockGapCoordinates (ordinary ordinaryCost expectation exceptional)
open BlockGapRelabel (Mat rankTwoGap)
open SpectralOrbit (Unitary4)
open SevenContactTarget (positiveSupport)
open SectionPolynomial (value)
open scoped BigOperators Matrix

noncomputable section

private theorem section_square : SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes) =
    -(432 : MvPolynomial (Fin 6) ℤ) * (SectionPolynomial.polynomial terms)^2 :=
  SixKroneckerSquare.square_of_checked 63 (fun i => SixKroneckerBatch59.checked 4 i)

private def scaleRow (μ : ℝ) (A : Mat) : Mat :=
  Matrix.diagonal (fun i : Fin 4 => if i=0 then ((μ⁻¹ : ℝ) : ℂ) else 1)*A

private theorem scale_products (μ : ℝ) (A : Mat) (j : Fin 24) :
    products (scaleRow μ A) j = ((μ⁻¹ : ℝ) : ℂ)*products A j := by
  simp [products,scaleRow,Matrix.diagonal_mul,Fin.prod_univ_four,mul_assoc]

private theorem actual_zero (A : Mat) (hA : A.rank ≤ 2) (m : ℝ) (x : Fin 6 → ℝ)
    (h : ∀ p, (products A p).re = score m x p)
    (hsquare : SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes) =
      -(432 : MvPolynomial (Fin 6) ℤ) * (SectionPolynomial.polynomial terms)^2) : value x terms = 0 := by
  let g := SectionBudget.evaluate x ∘ SpectralCoefficientBound.sectionGap axes
  have hg (i : Fin 14) : m - (coordinates A i).re = (1 : ℝ)*g i := by
    simp only [coordinates,h,score,gap,one_mul,g,Function.comp_apply,SectionBudget.evaluate_sectionGap]
    ring
  have hzero := SectionBudget.eliminant_zero_of_scaled_gap A m 1 g hA zero_lt_one hg
  have he := SpectralEliminant.map_eliminant (SectionBudget.evaluate x) (SpectralCoefficientBound.sectionGap axes)
  change SectionBudget.evaluate x (SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes)) =
    SpectralEliminant.eliminant g at he
  rw [hsquare,hzero,map_mul,map_neg,map_ofNat,map_pow] at he
  have hv := (mul_eq_zero.mp he).resolve_left (by norm_num : -(432 : ℝ) ≠ 0)
  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial] at hv
  by_contra hn
  exact pow_ne_zero 2 hn hv

private theorem matching_excluded (A : Mat) (hA : A.rank ≤ 2) (m : ℝ) (x : Fin 6 → ℝ)
    (hx : ∀ i, 0 < x i) (hc : Admissible (x 0) (x 1) (x 2) (x 4))
    (h : ∀ p, (products A p).re = score m x p)
    (hz : value x terms = 0) : False := by
  have he : (![x 0,x 1,x 2,x 3,x 4,x 5] : Fin 6 → ℝ) = x := by funext i; fin_cases i <;> rfl
  have ht := PairedSingletonSpectral.paired_nonneg A hA m (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    (by have := hx 3; have := hx 1; positivity) (by simpa only [he] using h)
  exact (PairedSingletonBoundary.pairedFactor_neg_of_root (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (hx 5) hc
    (by rwa [he])).not_ge ht

/-- A signed root under the genuine unitary budget excludes a rank-two lift on the open section. -/
theorem excluded_of_unitary_root (U : Unitary4) (A : Mat) (m : ℝ) (x : Fin 6 → ℝ)
    (hA : A.rank ≤ 2) (hx : ∀ i, 0 < x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional)
    (h : ∀ p, (products A p).re = score m x p) (hz : value x terms = 0) : False :=
  matching_excluded A hA m x hx (SixChamberTriangleCosts.admissible_of_unitary U x (fun i => (hx i).le) hc) h hz

/-- The budget proof takes any exact square certificate for the canonical section. -/
theorem budgetOn_of_section_square
    (hsquare : SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes) =
      -(432 : MvPolynomial (Fin 6) ℤ) * (SectionPolynomial.polynomial terms)^2) :
    BudgetSymmetry.BudgetOn ({0,3,4,7,9,12} : Finset (Fin 13)) := by
  rw [show ({0,3,4,7,9,12} : Finset (Fin 13)) = Finset.univ.map axes by decide +kernel]
  intro U A M μ x hA hμ hx hgap hs _
  by_contra! hc
  let y : Fin 6 → ℝ := x ∘ axes
  have hy (i : Fin 6) : 0 < y i := by
    have hi : axes i ∈ positiveSupport x := hs.symm ▸ Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    exact (Finset.mem_filter.mp hi).2
  have hsum (v : Fin 13 → ℝ) : (∑ i, x i*v i) = ∑ i : Fin 6, y i*v (axes i) := by
    have he : (∑ i, x i*v i) = ∑ i ∈ Finset.univ.map axes, x i*v i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hn : ¬ 0 < x i := fun hp => hi (hs ▸ (by simpa [positiveSupport] using hp : i ∈ positiveSupport x))
      rw [le_antisymm (le_of_not_gt hn) (hx i),zero_mul]
    rw [he,Finset.sum_map]
    rfl
  rw [hsum] at hc
  let B := scaleRow μ A
  have hB : B.rank ≤ 2 := (Matrix.rank_mul_le_right _ _).trans hA
  have hr (p : Fin 24) : (products B p).re = score (M/μ) y p := by
    have ht := hgap p
    change M-(products A p).re = _ at ht
    rw [hsum] at ht
    rw [scale_products]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,score,gap]
    field_simp [hμ.ne']
    linarith only [ht]
  exact matching_excluded B hB (M/μ) y hy
    (SixChamberTriangleCosts.admissible_of_unitary U y (fun i => (hy i).le) hc) hr
    (actual_zero B hB _ y hr hsquare)

/-- The canonical two-singleton crossed triangle passes the exact budget. -/
theorem budgetOn : BudgetSymmetry.BudgetOn ({0,3,4,7,9,12} : Finset (Fin 13)) :=
  budgetOn_of_section_square section_square

end

end OMA.MDO4.PairedSingletonBudget
