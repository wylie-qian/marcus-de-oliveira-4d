import MDO4.SixRow96Radial
import MDO4.SixKroneckerBatch93
import MDO4.SixKroneckerSquare

/-! The exact height and Hessian along the crossing ray of section 96. -/
namespace OMA.MDO4.SixRow96Spectrum

open scoped BigOperators Matrix Polynomial
open Matrix Polynomial SpectralCubic
open SixRow96Radial (axes terms moving radial eval_radial)
open CrossedScalePolynomial (scale)
open HessianRadialFamily (gap clearedReal)
open SpectralMatching (basisIndex hessian sum14)
open SpectralRootOrder (clearedHessian)
open BlockGapCoordinates (exceptionalInt ordinaryInt)

theorem section_square : SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes) =
    -(432 : MvPolynomial (Fin 6) ℤ) * (SectionPolynomial.polynomial terms)^2 :=
  SixKroneckerSquare.square_of_checked 96 (fun i => SixKroneckerBatch93.checked 3 i)

private def basisRows : Matrix (Fin 7) (Fin 14) ℤ :=
  ![![2,1,1,1,0,1,0,0,0,0,1,0,0,0],
    ![1,1,1,1,1,0,0,0,0,0,0,0,0,0],
    ![1,1,0,0,0,0,0,0,0,0,0,0,0,0],
    ![1,0,0,0,0,1,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    ![0,1,0,1,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,1,0,0,0,0,1,0,0,0,0,0]]

private theorem basis_rows : ∀ i : Fin 14, exceptionalInt (basisIndex i) = basisRows 0 i ∧
    ∀ j : Fin 6, ordinaryInt (axes j) (basisIndex i) = basisRows j.succ i := by decide +kernel

theorem gap_formula (a b c d e f : ℝ) : gap axes ![a,b,c,d,e,f] =
    ![2+a+b+c,1+a+b+e,1+a,1+a+e+f,a,1+c,0,0,f,d,1,0,0,0] := by
  funext i
  obtain ⟨h₀,h⟩ := basis_rows i
  simp only [gap,h₀,h,Fin.sum_univ_succ,Fin.sum_univ_zero,basisRows,
    Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
  fin_cases i <;> norm_num only [Matrix.cons_val_zero',Matrix.cons_val_succ',Int.cast_zero,Int.cast_one,
    Int.cast_ofNat,mul_one,mul_zero,zero_add,add_zero] <;> ring

set_option maxHeartbeats 4500000 in
theorem quadratic_formula (x : Fin 6 → ℝ) : quadratic (gap axes x) =
    2*(1+x 3+x 4+x 5+x 3*x 4+x 3*x 5+x 4*x 5) := by
  have hx : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by
    funext i
    fin_cases i <;> rfl
  rw [show gap axes x = gap axes ![x 0,x 1,x 2,x 3,x 4,x 5] from congrArg (gap axes) hx.symm, gap_formula]
  simp [quadratic,polar,hessian,ones,Matrix.mulVec,dotProduct,sum14]
  ring

theorem quadratic_pos (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 < quadratic (gap axes x) := by
  have hd := hx 3
  have he := hx 4
  have hf := hx 5
  rw [quadratic_formula]
  positivity

noncomputable def line (x : Fin 6 → ℝ) : Fin 6 → ℝ[X] := scale moving (C ∘ x) (C 1+X)

noncomputable def curve (x : Fin 6 → ℝ) : Fin 14 → ℝ[X] := gap axes (line x)

noncomputable def shifted (x : Fin 6 → ℝ) : ℝ[X] := C 4 * SignedRadialRoot.shifted (radial x) 1

theorem eval_curve (x : Fin 6 → ℝ) (t : ℝ) : evalRingHom t ∘ curve x = gap axes (scale moving x (1+t)) := by
  have hc : evalRingHom t ∘ (C ∘ x) = x := by funext i; simp [Function.comp_apply]
  rw [curve,HessianRadialFamily.map_gap,line,CrossedScalePolynomial.map_scale,hc]
  change gap axes (scale moving x ((C (1:ℝ)+X).eval t)) = _
  simp

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
private theorem shifted_eq (x : Fin 6 → ℝ) : shifted x = 4 * SectionPolynomial.value (line x) terms := by
  let F := Polynomial.compRingHom (C (1:ℝ)+X)
  have h : F ∘ (C ∘ x) = C ∘ x := by funext i; exact C_comp
  change C 4 * ((radial x).comp (C 1+X)) = _
  change C 4 * F (SectionPolynomial.value (scale moving (C ∘ x) X) terms) = _
  rw [SectionFactorization.map_value,CrossedScalePolynomial.map_scale,h]
  rw [show F X = C 1+X from X_comp]
  change C 4 * SectionPolynomial.value (line x) terms = _
  rw [C_ofNat]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem curve_determinant (x : Fin 6 → ℝ) : (clearedHessian (curve x)).det =
    (shifted x)^2 * (-(3 : ℝ[X])^14 * quadratic (curve x)^12) := by
  apply SpectralTangent.cleared_det_of_eliminant_square
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom ℝ[X]) (line x)) section_square
  rw [SpectralEliminant.map_eliminant,HessianRadialFamily.eval_section_gap,map_mul,map_neg,map_ofNat,map_pow,
    SectionPolynomial.eval₂_polynomial] at h
  change SpectralEliminant.eliminant (curve x) = _ at h
  rw [h,shifted_eq]
  ring

noncomputable def along (x : Fin 6 → ℝ) (t : ℝ) : Matrix (Fin 14) (Fin 14) ℝ :=
  clearedReal (gap axes (scale moving x t))

theorem eval_hessian (x : Fin 6 → ℝ) (t : ℝ) :
    (clearedHessian (curve x)).map (evalRingHom t) = along x (1+t) := by
  rw [HessianMatchingFamily.eval_cleared,eval_curve]
  rfl

theorem along_symm (x : Fin 6 → ℝ) (t : ℝ) : (along x t).IsSymm := hessian_transpose _

theorem det_ne_zero (x : Fin 6 → ℝ) {t : ℝ} (ht : 0 ≤ t) (hx : ∀ i, 0 ≤ x i)
    (hq : (radial x).eval t ≠ 0) : (along x t).det ≠ 0 := by
  have hk := (quadratic_pos (scale moving x t) (fun i => by
    unfold scale
    split <;> first | exact mul_nonneg ht (hx i) | exact hx i)).ne'
  have h := congrArg (evalRingHom (t-1)) (curve_determinant x)
  rw [RingHom.map_det] at h
  change ((clearedHessian (curve x)).map (evalRingHom (t-1))).det = _ at h
  rw [eval_hessian,show 1+(t-1)=t by ring] at h
  simp only [map_mul,map_pow,map_neg,map_ofNat,quadratic,SpectralEliminant.map_polar] at h
  have ho : evalRingHom (t-1) ∘ (ones : Fin 14 → ℝ[X]) = ones := by funext i; simp [ones]
  rw [ho,eval_curve,show 1+(t-1)=t by ring] at h
  have he : evalRingHom (t-1) (shifted x) = 4*(radial x).eval t := by
    change (C 4*SignedRadialRoot.shifted (radial x) 1).eval (t-1) = _
    rw [eval_mul,eval_C,SignedRadialRoot.eval_shifted,show 1+(t-1)=t by ring]
  rw [he] at h
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) hq)) (mul_ne_zero (by norm_num) (pow_ne_zero _ hk))

private theorem continuous_hessian : Continuous (hessian : (Fin 14 → ℝ) → Matrix (Fin 14) (Fin 14) ℝ) :=
  (show Continuous (⟨⟨hessian,hessian_add⟩,hessian_smul⟩ :
    (Fin 14 → ℝ) →ₗ[ℝ] Matrix (Fin 14) (Fin 14) ℝ) from LinearMap.continuous_of_finiteDimensional _)

private theorem continuous_polar : Continuous (fun z : (Fin 14 → ℝ) × (Fin 14 → ℝ) × (Fin 14 → ℝ) =>
    polar z.1 z.2.1 z.2.2) := by
  have he : Continuous (fun z : (Fin 14 → ℝ) × (Fin 14 → ℝ) × (Fin 14 → ℝ) => hessian z.2.1) :=
    continuous_hessian.comp (continuous_fst.comp continuous_snd)
  simp only [polar,Matrix.mulVec,dotProduct]
  fun_prop

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem continuous_along : Continuous (fun z : (Fin 6 → ℝ) × ℝ => along z.1 z.2) := by
  let G (z : (Fin 6 → ℝ) × ℝ) := gap axes (scale moving z.1 z.2)
  have hg : Continuous G := by
    apply continuous_pi
    intro i
    apply continuous_const.add
    apply continuous_finsetSum
    intro j _
    apply Continuous.mul_const
    by_cases hj : j ∈ moving <;> simp only [scale,hj,if_true,if_false]
    · exact continuous_snd.mul ((continuous_apply j).comp continuous_fst)
    · exact (continuous_apply j).comp continuous_fst
  have hc : Continuous (fun z => cubic (G z)) := continuous_polar.comp (hg.prodMk (hg.prodMk hg))
  have hk : Continuous (fun z => quadratic (G z)) := continuous_polar.comp (hg.prodMk (continuous_const.prodMk hg))
  exact continuous_hessian.comp ((hc.smul continuous_const).sub ((continuous_const.mul hk).smul hg))

end OMA.MDO4.SixRow96Spectrum
