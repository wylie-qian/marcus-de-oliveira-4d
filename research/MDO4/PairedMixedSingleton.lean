import MDO4.PairedMixedSingletonSigns
import MDO4.PairedMatchingReference
import MDO4.MixedSingletonValues
import MDO4.SixKroneckerSquare
import MDO4.SectionBudget

/-! A fixed paired discriminant excludes the one-singleton, five-cycle section. -/
namespace OMA.MDO4.PairedMixedSingleton

open Matrix SpectralCubic
open PairedMixedSingletonSigns (K P₀ A₀ A₁ aProduct bProduct cProduct)
open PairedMatchingDiscriminant (discriminant)
open PairedMatchingReference (rectangleValue scoreDiscriminant)
open MixedSingletonPolynomial (axes terms)
open BlockGapCoordinates (ordinary exceptional ordinaryInt exceptionalInt)
open BlockGapRelabel (Mat rankTwoGap)
open BudgetSymmetry (BudgetOn)
open SevenContactTarget (positiveSupport)
open scoped BigOperators Matrix

private def gap (x : Fin 6 → ℝ) (p : Fin 24) : ℝ := exceptional p + ∑ i, x i * ordinary (axes i) p
private def score (m : ℝ) (x : Fin 6 → ℝ) (p : Fin 24) : ℝ := m - gap x p

private theorem axes_eq : (axes : Fin 6 → Fin 13) = ![3,7,8,9,10,11] := by decide +kernel

private theorem gap_vector (a b c d e f : ℝ) :
    gap ![a,b,c,d,e,f] = ![a+2,a+d+1,a+b+1,a+b+d+f+1,a,a+f+1,e+1,0,0,f,c,c+e+f+1,
      b+e+1,b,1,0,0,e,0,0,c+d+1,c+1,d,0] := by
  funext p
  fin_cases p <;>
    simp only [gap,axes_eq,ordinary,ordinaryInt,exceptional,exceptionalInt,Fin.sum_univ_six,
      Matrix.cons_val_succ',Matrix.cons_val_zero',Matrix.cons_val] <;> norm_num <;> ring

set_option maxHeartbeats 58000000 in
set_option maxRecDepth 16000 in
private theorem cubic_value (a b c d e f : ℝ) : cubic (MixedSingletonPolynomial.gap ![a,b,c,d,e,f]) =
    6*(P₀ b c d e f+a*(1+c)*(1+e)) := by
  simp [MixedSingletonPolynomial.gap_formula,cubic,polar,K,P₀,SpectralMatching.hessian,
    Matrix.mulVec,dotProduct,SpectralMatching.sum14]
  ring

private theorem height (A : Mat) (hA : A.rank ≤ 2) (m a b c d e f : ℝ)
    (h : ∀ p, (products A p).re = score m ![a,b,c,d,e,f] p) :
    m*K b c d e f = P₀ b c d e f+a*(1+c)*(1+e) := by
  have hs : (fun i => (coordinates A i).re) = m • (ones : Fin 14 → ℝ) -
      MixedSingletonPolynomial.gap ![a,b,c,d,e,f] := by
    funext i
    simpa only [coordinates,ones,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_one,score,gap,
      MixedSingletonPolynomial.gap,ordinary,exceptional] using h (SpectralMatching.basisIndex i)
  have hC := (real_constraints_of_rank_le_two A hA).1
  rw [hs,cubic_negShift,MixedSingletonPolynomial.quadratic_gap,cubic_value] at hC
  unfold K
  nlinarith only [hC]

private def rects (m a b c d e f : ℝ) : Fin 6 → ℝ :=
  let k := K b c d e f
  let L := b*(e+f)+e*f+f
  let R := c*(d+f)+d*f
  ![-k, -(k-b*d-c*e+b*c+d*e+a*(1+c+e)-m*(1+b+c+d+e)),
    -L, -(L+1+b+e+(1+e)*a), R+c+c*a, R+d]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem rects_eq (m a b c d e f : ℝ) (i : Fin 6) :
    rectangleValue (score m ![a,b,c,d,e,f]) i = rects m a b c d e f i := by
  fin_cases i <;>
    simp only [rects,K,PairedMatchingReference.rectangleValue,PairedMatchingReference.cellValue,
      PairedMatchingReference.expansion,gap_vector,score,Matrix.cons_val_succ',Matrix.cons_val_zero',
      Matrix.cons_val,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> norm_num <;> ring

private theorem score_delta (m a b c d e f : ℝ)
    (h : m*K b c d e f = P₀ b c d e f+a*(1+c)*(1+e)) :
    scoreDiscriminant (score m ![a,b,c,d,e,f]) =
      discriminant (aProduct 1 a b c d e f) (bProduct 1 a b e f) (cProduct 1 a c d f) := by
  simp only [scoreDiscriminant,rects_eq,rects,Matrix.cons_val]
  congr 1
  · unfold aProduct A₀ A₁
    linear_combination -(1+b+c+d+e)*h
  · unfold bProduct
    ring
  · unfold cProduct
    ring

private theorem section_square : SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes) =
    -(432 : MvPolynomial (Fin 6) ℤ) * (SectionPolynomial.polynomial terms)^2 :=
  SixKroneckerSquare.square_of_checked 101 MixedSingletonValues.checked

/-- The ordinary support with one singleton and five four-cycles. -/
def support : Finset (Fin 13) := {3,7,8,9,10,11}

private theorem support_eq : support = Finset.univ.map axes := by decide +kernel

/-- The one-singleton pairing excludes a signed zero on the entire closed section. -/
theorem no_matching_of_zero (B : Mat) (hB : B.rank ≤ 2) (m : ℝ) (y : Fin 6 → ℝ)
    (hy : ∀ i, 0 ≤ y i)
    (h : ∀ p, (products B p).re = m-(exceptional p+∑ i, y i*ordinary (axes i) p))
    (hz : SectionPolynomial.value y terms = 0) : False := by
  have hv : (![y 0,y 1,y 2,y 3,y 4,y 5] : Fin 6 → ℝ) = y := by funext i; fin_cases i <;> rfl
  have hs (p : Fin 24) : (products B p).re = score m ![y 0,y 1,y 2,y 3,y 4,y 5] p := by
    simpa only [score,gap,hv] using h p
  have hp := PairedMatchingReference.nonneg_of_rank_two B hB
  rw [funext hs,score_delta _ _ _ _ _ _ _ (height B hB _ _ _ _ _ _ _ hs)] at hp
  have hpos := PairedMixedSingletonSigns.factor_pos (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
    (by simpa only [hv] using hy) hp
  rw [hv] at hpos
  exact hpos.ne' hz

/-- The fixed paired sign rules out every matching root on this six-axis support. -/
theorem budgetOn : BudgetOn support := by
  intro U A M μ x hr hμ hx hgap hs hEx
  let y : Fin 6 → ℝ := x ∘ axes
  have hy (i : Fin 6) : 0 < y i := by
    have hm : axes i ∈ positiveSupport x := by
      rw [hs,support_eq]
      exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    change 0 < x (axes i)
    simpa [positiveSupport] using hm
  have hsum (v : Fin 13 → ℝ) : (∑ i, x i * v i) = ∑ i : Fin 6, y i * v (axes i) := by
    have h : (∑ i, x i * v i) = ∑ i ∈ support, x i * v i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hn : ¬ 0 < x i := fun hp => hi (hs ▸ (by simpa [positiveSupport] using hp : i ∈ positiveSupport x))
      rw [le_antisymm (le_of_not_gt hn) (hx i),zero_mul]
    rw [h,support_eq,Finset.sum_map]
    rfl
  have hh (p : Fin 24) : M - (products A p).re = μ*gap y p := by
    change rankTwoGap A M p = _
    rw [hgap,hsum (fun i => ordinary i p)]
    rfl
  let g := SectionBudget.evaluate y ∘ SpectralCoefficientBound.sectionGap axes
  have hg (i : Fin 14) : M - (coordinates A i).re = μ*g i := by
    simpa only [coordinates,g,Function.comp_apply,SectionBudget.evaluate_sectionGap,gap] using
      hh (SpectralMatching.basisIndex i)
  have hzero := SectionBudget.eliminant_zero_of_scaled_gap A M μ g hr hμ hg
  have he := SpectralEliminant.map_eliminant (SectionBudget.evaluate y) (SpectralCoefficientBound.sectionGap axes)
  change SectionBudget.evaluate y (SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes)) =
    SpectralEliminant.eliminant g at he
  rw [section_square,hzero,map_mul,map_neg,map_ofNat,map_pow] at he
  have hz : SectionPolynomial.value y terms = 0 := by
    have hv := (mul_eq_zero.mp he).resolve_left (by norm_num : -(432:ℝ) ≠ 0)
    rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial] at hv
    by_contra hn
    exact pow_ne_zero 2 hn hv
  have huVec : (![y 0,y 1,y 2,y 3,y 4,y 5] : Fin 6 → ℝ) = y := by funext i; fin_cases i <;> rfl
  let B : Mat := Matrix.diagonal (fun i : Fin 4 => if i = 0 then (↑(μ⁻¹) : ℂ) else 1) * A
  have hB : B.rank ≤ 2 := (Matrix.rank_mul_le_right _ _).trans hr
  have hscore (p : Fin 24) : (products B p).re = score (M/μ) ![y 0,y 1,y 2,y 3,y 4,y 5] p := by
    have hscale : products B p = (↑(μ⁻¹) : ℂ) * products A p := by
      simp [B,products,Matrix.diagonal_mul,Fin.prod_univ_four,mul_assoc]
    simp only [hscale,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,score,huVec]
    field_simp [hμ.ne']
    linarith only [hh p,mul_comm μ (gap y p)]
  exact False.elim (no_matching_of_zero B hB (M/μ) y (fun i => (hy i).le)
    (by simpa only [score,gap,huVec] using hscore) hz)

end OMA.MDO4.PairedMixedSingleton
