import MDO4.PairedPrincipalSpectral
import MDO4.PairedPrincipalData
import MDO4.PrincipalTriangleDomain
import MDO4.SixKroneckerBatch7
import MDO4.SixKroneckerSquare

/-! The three-principal section passes the budget by six paired discriminants. -/
namespace OMA.MDO4.PairedPrincipalBudget

open Matrix
open SectionExpression (Expr)
open SectionPolynomial (value)
open FiveChamberCertificate (constant coordinate sub constant_value coordinate_value sub_value)
open LaurentSection (Represents scalarProduct)
open PrincipalTriangleCertificate (axes terms projected rotate principalIndex crossedIndex lift_value)
open PrincipalTriangleDomain (Feasible)
open PairedPrincipalSpectral (score delta deltaExpr)
open PairedPrincipalData (residual)
open BlockGapCoordinates (ordinary ordinaryCost expectation exceptional)
open BlockGapRelabel (Mat rankTwoGap)
open SpectralCubic (coordinates products)
open SpectralMatching (basisIndex)
open SpectralOrbit (Unitary4)
open SevenContactTarget (positiveSupport)
open scoped BigOperators Matrix

noncomputable section

private def pairExpr (x : Fin 6 → Expr 6) : Expr 6 := .add (deltaExpr false x) (deltaExpr true x)

private def correctedExpr : Expr 6 :=
  sub (.mul (constant 2) (.table terms))
    (.add (.add (.mul (coordinate 3) (pairExpr (coordinate ∘ rotate)))
        (.mul (coordinate 4) (pairExpr (coordinate ∘ rotate ∘ rotate))))
      (.mul (coordinate 5) (pairExpr coordinate)))

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
set_option Elab.async false in
private theorem corrected_checked : SectionExpression.check 4 (.table residual) correctedExpr = true := by
  decide +kernel

private def pairValue (x : Fin 6 → ℝ) : ℝ := delta false x + delta true x

theorem residual_identity (x : Fin 6 → ℝ) :
    value x residual = 2*value x terms -
      (x 3*pairValue (x ∘ rotate)+x 4*pairValue (x ∘ rotate ∘ rotate)+x 5*pairValue x) := by
  have h := SectionExpression.value_eq_of_check 4 _ _ corrected_checked x
  simpa only [correctedExpr,pairExpr,Expr.value,sub_value,coordinate_value,constant_value,
    Int.cast_ofNat,PairedPrincipalSpectral.deltaExpr_value,Function.comp_def,pairValue] using h

private def width : Fin 7 → ℕ := ![0,0,0,0,0,0,6]

set_option maxRecDepth 95000 in
set_option maxHeartbeats 220000000 in
set_option Elab.async false in
private theorem chart_checked (j : Fin 7) :
    PrincipalTriangleCertificate.check (projected j) width residual 1 34 = true := by
  fin_cases j
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def joint (u : Fin 3 → ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  Fin.append u (x ∘ crossedIndex)

private theorem joint_prefix (u : Fin 3 → ℝ) (x : Fin 6 → ℝ) :
    joint u x ∘ principalIndex = u := by
  funext i
  simp [joint,Function.comp_apply,principalIndex]

private theorem joint_nonneg (u : Fin 3 → ℝ) (x : Fin 6 → ℝ) (hu : ∀ i, 0 ≤ u i) (hx : ∀ i, 0 ≤ x i) :
    ∀ i, 0 ≤ joint u x i := by
  intro i
  refine Fin.addCases (m := 3) (n := 3) (fun j => ?_) (fun j => ?_) i
  · simpa [joint] using hu j
  · change 0 ≤ Fin.append u (x ∘ crossedIndex) (Fin.natAdd 3 j)
    rw [Fin.append_right]
    exact hx (crossedIndex j)

private theorem chart_rep (j : Fin 7) (x : Fin 6 → ℝ) (u : Fin 3 → ℝ)
    (h : ProjectiveSection.Represents (PrincipalCharts.three j) (x ∘ principalIndex) u) :
    Represents (projected j) x (joint u x) := by
  have he (i : Fin 3) : x (principalIndex i)*((PrincipalCharts.three j).denominator.value u) =
      ((PrincipalCharts.three j).numerator i).value u := by
    rw [mul_comm]
    exact (h.2 i).symm
  constructor
  · intro i
    fin_cases i <;> norm_num [projected,scalarProduct,Fin.prod_univ_succ,Matrix.cons_val_succ',
      Matrix.cons_val_zero',lift_value,joint_prefix] <;> exact h.1
  · intro i
    fin_cases i <;> norm_num [projected,scalarProduct,Fin.prod_univ_succ,Matrix.cons_val_succ',
      Matrix.cons_val_zero',lift_value,joint_prefix] <;> first | exact he 0 | exact he 1 | exact he 2 | rfl

/-- The residual with the fifth-degree crossed terms removed is strictly positive on the full projection. -/
theorem residual_pos (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (h : Feasible (x ∘ principalIndex)) :
    0 < value x residual := by
  obtain ⟨j,u,hu,hr⟩ := h.covers (fun i => hx (principalIndex i))
  have hrep := chart_rep j x u hr
  have ht := chart_checked j
  simp only [PrincipalTriangleCertificate.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ht
  have hp := SectionExpression.nonneg_of_checkNonnegative 34 _ ht.2 (joint u x) (joint_nonneg u x hu hx)
  simp only [Expr.value,constant_value,Int.cast_one,
    LaurentSection.cleared_value _ _ _ _ _ hrep ht.1] at hp
  have hd : 0 ≤ scalarProduct (projected j) (joint u x) width := by
    norm_num [projected,width,scalarProduct,Fin.prod_univ_succ,Matrix.cons_val_succ',
      Matrix.cons_val_zero',lift_value,joint_prefix]
    exact pow_nonneg hr.1.le 6
  exact pos_of_mul_pos_right (by linarith only [hp]) hd

private def principalEmbedding : Fin 3 ↪ Fin 6 := ⟨principalIndex,Fin.castAdd_injective 3 3⟩

private theorem projected_budget (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    Feasible (x ∘ principalIndex) := by
  have he : ∀ i, ContactOrbitData.axis 0 (PrincipalCharts.firstThree i) = axes (principalEmbedding i) := by
    decide +kernel
  apply PrincipalTriangleDomain.feasible_of_unitary (BudgetSymmetry.stabilizerUnitary 0 U)
    (x ∘ principalIndex) (fun i => hx (principalIndex i))
  exact SectionEmbedding.restrict_budget U 0 PrincipalCharts.firstThree axes principalEmbedding he x hx hc

private def scaleRow (μ : ℝ) (A : Mat) : Mat :=
  Matrix.diagonal (fun i : Fin 4 => if i=0 then ((μ⁻¹ : ℝ) : ℂ) else 1)*A

private theorem scale_products (μ : ℝ) (A : Mat) (j : Fin 24) :
    products (scaleRow μ A) j = ((μ⁻¹ : ℝ) : ℂ)*products A j := by
  simp [products,scaleRow,Matrix.diagonal_mul,Fin.prod_univ_four,mul_assoc]

private theorem section_square : SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes) =
    -(432 : MvPolynomial (Fin 6) ℤ) * (SectionPolynomial.polynomial terms)^2 :=
  SixKroneckerSquare.square_of_checked 10 (fun i => SixKroneckerBatch7.checked 3 i)

private theorem actual_zero (A : Mat) (hA : A.rank ≤ 2) (m : ℝ) (x : Fin 6 → ℝ)
    (h : ∀ p, (products A p).re = score m x p)
    (hsquare : SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes) =
      -(432 : MvPolynomial (Fin 6) ℤ) * (SectionPolynomial.polynomial terms)^2) : value x terms = 0 := by
  let g := SectionBudget.evaluate x ∘ SpectralCoefficientBound.sectionGap axes
  have hg (i : Fin 14) : m - (coordinates A i).re = (1 : ℝ)*g i := by
    simp only [coordinates,h,score,PairedPrincipalSpectral.gap,one_mul,g,Function.comp_apply,
      SectionBudget.evaluate_sectionGap]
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
    (hx : ∀ i, 0 ≤ x i) (hc : Feasible (x ∘ principalIndex))
    (h : ∀ p, (products A p).re = score m x p)
    (hz : value x terms = 0) : False := by
  let B := BudgetSymmetry.stabilizerMatrix 11 A
  let C := BudgetSymmetry.stabilizerMatrix 11 B
  have hB : B.rank ≤ 2 := (BudgetSymmetry.rank_stabilizerMatrix 11 A).trans_le hA
  have hC : C.rank ≤ 2 := (BudgetSymmetry.rank_stabilizerMatrix 11 B).trans_le hB
  have hxB := PairedPrincipalSpectral.rotate_scores A m x h
  have hxC := PairedPrincipalSpectral.rotate_scores B m (x ∘ rotate) hxB
  have hp (D : Mat) (hD : D.rank ≤ 2) (y : Fin 6 → ℝ)
      (hy : ∀ p, (products D p).re = score m y p) : 0 ≤ pairValue y :=
    add_nonneg (PairedPrincipalSpectral.delta_nonneg D hD m y hy false)
      (PairedPrincipalSpectral.delta_nonneg D hD m y hy true)
  have hneg := add_nonneg (add_nonneg (mul_nonneg (hx 3) (hp B hB _ hxB))
    (mul_nonneg (hx 4) (hp C hC _ hxC))) (mul_nonneg (hx 5) (hp A hA _ h))
  have hn : 0 ≤ x 3*pairValue (x ∘ rotate)+x 4*pairValue (x ∘ rotate ∘ rotate)+x 5*pairValue x := hneg
  have he := residual_identity x
  rw [hz,mul_zero,zero_sub] at he
  have hpos := residual_pos x hx hc
  rw [he] at hpos
  exact (neg_nonpos.mpr hn).not_gt hpos

/-- A genuine unitary budget and a signed root exclude all rank-two lifts on this closed section. -/
theorem excluded_of_unitary_root (U : Unitary4) (A : Mat) (m : ℝ) (x : Fin 6 → ℝ)
    (hA : A.rank ≤ 2) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional)
    (h : ∀ p, (products A p).re = score m x p) (hz : value x terms = 0) : False :=
  matching_excluded A hA m x hx (projected_budget U x hx hc) h hz

/-- An exact polynomial square gives the paired budget on the section and all its faces. -/
theorem budgetOn_of_section_square {S : Finset (Fin 13)} (hS : S ⊆ Finset.univ.map axes)
    (hsquare : SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes) =
      -(432 : MvPolynomial (Fin 6) ℤ) * (SectionPolynomial.polynomial terms)^2) :
    BudgetSymmetry.BudgetOn S := by
  intro U A M μ x hA hμ hx hgap hs _
  by_contra! hc
  let y : Fin 6 → ℝ := x ∘ axes
  have hsum (v : Fin 13 → ℝ) : (∑ i, x i*v i) = ∑ i : Fin 6, y i*v (axes i) := by
    have he : (∑ i, x i*v i) = ∑ i ∈ Finset.univ.map axes, x i*v i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hn : ¬ 0 < x i := fun hp => hi (hS (hs ▸ (by simpa [positiveSupport] using hp : i ∈ positiveSupport x)))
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
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,score,
      PairedPrincipalSpectral.gap]
    field_simp [hμ.ne']
    linarith only [ht]
  exact matching_excluded B hB (M/μ) y (fun i => hx (axes i))
    (projected_budget U y (fun i => hx (axes i)) hc) hr (actual_zero B hB _ y hr hsquare)

/-- The paired proof also covers every lower-support face of the section. -/
theorem budgetOn_subset {S : Finset (Fin 13)} (hS : S ⊆ Finset.univ.map axes) :
    BudgetSymmetry.BudgetOn S :=
  budgetOn_of_section_square hS section_square

/-- The canonical six-axis budget follows without a root graph. -/
theorem budgetOn : BudgetSymmetry.BudgetOn ({0,1,2,7,9,12} : Finset (Fin 13)) :=
  budgetOn_subset (by decide +kernel)

end

end OMA.MDO4.PairedPrincipalBudget
