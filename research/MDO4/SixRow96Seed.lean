import MDO4.SixRow96SeedData
import MDO4.SixRow96Spectrum
import MDO4.PureSixCycleSeed

/-! Exact reference values for the two endpoint indices of a section 96 crossing ray. -/
namespace OMA.MDO4.SixRow96Seed

open scoped Matrix BigOperators Polynomial
open Matrix Polynomial SpectralCubic QuadraticForm
open SpectralMatching (hessian)
open SixRow96Radial (axes terms radial moving coeff_radial eval_radial)
open SixRow96Spectrum (along gap_formula)
open SixRow96SeedData (doubledGap quadraticValue cubicValue congruence signedDiagonal referenceCoefficients)
open CrossedScalePolynomial (scale slice)
open HessianRadialFamily (gap clearedReal)
open SectionPolynomial (value)

def reference {R : Type*} [DivisionRing R] : Fin 6 → R := ![1/2,1/2,1/2,1,1,1]

private def integerHessian : Matrix (Fin 14) (Fin 14) ℤ :=
  hessian (cubicValue • ones - (3*quadraticValue) • doubledGap)

private theorem invariants : cubic doubledGap = cubicValue ∧ quadratic doubledGap = quadraticValue := by
  decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 16000000 in
private theorem congruence_check : congruenceᵀ*integerHessian*congruence = diagonal signedDiagonal := by
  decide +kernel

private theorem diagonal_check : ∀ i, signedDiagonal i ≠ 0 := by decide +kernel

private theorem doubled_gap_real : (Int.castRingHom ℝ) ∘ doubledGap =
    (2:ℝ) • gap axes (scale moving (reference (R := ℝ)) 14) := by
  have h : scale moving (reference (R := ℝ)) 14 = (![1/2,1/2,1/2,14,14,14] : Fin 6 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [reference,scale,moving,Matrix.cons_val_succ',Matrix.cons_val_zero'] <;> decide +kernel
  rw [h,gap_formula]
  funext i
  fin_cases i <;> norm_num [doubledGap,Matrix.cons_val_succ',Matrix.cons_val_zero']

private theorem map_hessian : integerHessian.map (Int.castRingHom ℝ) =
    clearedReal ((Int.castRingHom ℝ) ∘ doubledGap) := by
  let f := Int.castRingHom ℝ
  have ho : f ∘ (ones : Fin 14 → ℤ) = (ones : Fin 14 → ℝ) := by funext i; simp [f,ones]
  have hc : f cubicValue = cubic (f ∘ doubledGap) := by
    rw [← invariants.1]
    exact SpectralEliminant.map_polar _ _ _ _
  have hq : f quadraticValue = quadratic (f ∘ doubledGap) := by
    rw [← invariants.2,quadratic,SpectralEliminant.map_polar,ho]
    rfl
  rw [integerHessian,SpectralEliminant.map_hessian,clearedReal]
  congr 1
  funext i
  change f (cubicValue*1-3*quadraticValue*doubledGap i) = cubic (f ∘ doubledGap)*1-
    3*quadratic (f ∘ doubledGap)*f (doubledGap i)
  simp only [map_sub,map_mul,map_one,map_ofNat,hc,hq]

private theorem cleared_double (g : Fin 14 → ℝ) : clearedReal ((2:ℝ) • g) = (8:ℝ) • clearedReal g := by
  have hC : cubic ((2:ℝ) • g) = 8*cubic g := by
    simp only [cubic,polar,hessian_smul,smul_mulVec,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  have hK : quadratic ((2:ℝ) • g) = 4*quadratic g := by
    simp only [quadratic,polar,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  rw [clearedReal,clearedReal,← hessian_smul]
  congr 1
  funext i
  simp only [hC,hK,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,ones]
  ring

theorem reference_index : sigNeg (along (reference (R := ℝ)) 14).toQuadraticForm' = 5 := by
  have hc := HessianDiagonalCertificate.sigNeg_of_int_congruence _ _ _ diagonal_check congruence_check
  rw [map_hessian,doubled_gap_real,cleared_double,HessianDiagonalCertificate.sigNeg_pos_smul _ (by norm_num : 0 < (8:ℝ))] at hc
  have hi : (Finset.univ.filter (fun i => signedDiagonal i < 0)).card = 5 := by decide +kernel
  exact hc.trans hi

theorem origin_index : sigNeg (along (fun _ => 0) 0).toQuadraticForm' = 7 := by
  have h : gap axes (scale moving (fun _ => 0) (0:ℝ)) =
      PureSixCycleData.gap (fun _ => (PureSixCycleSeed.scale 0 : ℝ)) := by
    funext i
    simp [gap,scale,PureSixCycleData.gap,PureSixCycleSeed.scale]
  have he := PureSixCycleSeed.index 0
  change sigNeg (along (fun _ => 0) 0).toQuadraticForm' = _
  rw [along,h,clearedReal]
  exact he

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem coefficients_rat (j : Fin 6) :
    value (reference (R := ℚ)) (slice moving terms j.val) = referenceCoefficients j := by
  fin_cases j <;> decide +kernel

private theorem coefficients_real (j : Fin 6) :
    (radial (reference (R := ℝ))).coeff j.val = (referenceCoefficients j : ℝ) := by
  rw [coeff_radial]
  have hx : Rat.castHom ℝ ∘ reference (R := ℚ) = reference (R := ℝ) := by
    funext i
    fin_cases i <;> norm_num [reference,Matrix.cons_val_succ',Matrix.cons_val_zero']
  have h := SectionFactorization.map_value (Rat.castHom ℝ) (reference (R := ℚ)) (slice moving terms j.val)
  rw [coefficients_rat,hx] at h
  exact h.symm

private theorem coefficient_signs :
    (∀ i : Fin 5, 0 < (radial (reference (R := ℝ))).coeff i.val) ∧
      (radial (reference (R := ℝ))).coeff 5 < 0 := by
  constructor
  · intro i
    rw [show i.val = (i.castSucc : Fin 6).val from rfl,coefficients_real]
    have h : ∀ i : Fin 5, 0 < referenceCoefficients i.castSucc := by decide +kernel
    exact_mod_cast h i
  · rw [show (5:ℕ) = (5:Fin 6).val from rfl,coefficients_real]
    exact_mod_cast (show referenceCoefficients 5 < 0 by decide +kernel)

private theorem shape : SignedRadialRoot.Shape (radial (reference (R := ℝ))) 5 := by
  have hn : (radial (reference (R := ℝ))).natDegree = 5 := by
    apply le_antisymm (SixRow96Radial.natDegree_le _)
    exact le_natDegree_of_ne_zero coefficient_signs.2.ne
  refine ⟨coefficient_signs.1 0,by rw [hn]; norm_num,?_,?_,?_⟩
  · rw [Polynomial.leadingCoeff,hn]
    exact coefficient_signs.2
  · intro i hi
    exact (coefficient_signs.1 ⟨i,hi⟩).le
  · intro i hi
    rw [coeff_eq_zero_of_natDegree_lt (hn ▸ hi)]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem value_fourteen_negative : (radial (reference (R := ℝ))).eval 14 < 0 := by
  rw [eval_radial]
  let w : Fin 6 → ℚ := ![1/2,1/2,1/2,14,14,14]
  have h : Rat.castHom ℝ ∘ w = scale moving (reference (R := ℝ)) 14 := by
    funext i
    fin_cases i <;> norm_num [w,reference,scale,moving,Matrix.cons_val_succ',Matrix.cons_val_zero'] <;> decide +kernel
  have hn : value w terms < 0 := by decide +kernel
  rw [← h,← SectionFactorization.map_value]
  change ((value w terms : ℚ) : ℝ) < 0
  exact_mod_cast hn

/-- The reference ray has negative matching polynomial at and after its scale-14 sample. -/
theorem reference_tail {t : ℝ} (ht : 14 ≤ t) : (radial (reference (R := ℝ))).eval t < 0 := by
  have h₀ := (SignedRadialRoot.eval_neg_iff shape (by decide) (by norm_num : (0:ℝ)<14)).mp value_fourteen_negative
  exact (SignedRadialRoot.eval_neg_iff shape (by decide) ((by norm_num : (0:ℝ)<14).trans_le ht)).mpr (h₀.trans_le ht)

end OMA.MDO4.SixRow96Seed
