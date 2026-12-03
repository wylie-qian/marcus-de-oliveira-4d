import MDO4.MixedCycleThirdPolynomial
import MDO4.PairedMatchingReference
import MDO4.SectionBudget

/-! A fixed pairing for the principal section with ordinary axes `(0,7,8,9,11,12)`. -/
namespace OMA.MDO4.PairedPrincipalCrossCycles

open Matrix SpectralCubic
open BlockGapCoordinates (exceptional exceptionalInt ordinary ordinaryInt)
open BlockGapRelabel (Mat rankTwoGap)
open BudgetSymmetry (BudgetOn)
open MixedCycleThirdValues (axes heightPart cubicPart signedPart factor)
open MixedCycleThirdPolynomial (axisEmbedding map_factor)
open PairedMatchingReference (rectangleValue scoreDiscriminant)
open RelaxedOrders (permutation)
open SectionBudget (evaluate evaluate_sectionGap)
open SevenContactTarget (positiveSupport)
open scoped BigOperators Matrix

private def gap (x : Fin 6 → ℝ) (p : Fin 24) : ℝ := exceptional p + ∑ i, x i * ordinary (axes i) p
private def score (m : ℝ) (x : Fin 6 → ℝ) (p : Fin 24) : ℝ := m - gap x p
private def K (a b c d e f : ℝ) : ℝ := (1+b+c)*(1+d+e+f)+d*(e+f-a)

private theorem gap_vector (a b c d e f : ℝ) :
    gap ![a,b,c,d,e,f] = ![a+2,a+d+1,b+1,b+d+e+1,0,e+1,a+1,a,0,e,c,c+e+1,
      b+f+1,b,f+1,0,0,0,f,0,c+d+f+1,c+1,d,0] := by
  funext p
  fin_cases p <;>
    simp only [gap,axes,ordinary,ordinaryInt,exceptional,exceptionalInt,Fin.sum_univ_six,
      Matrix.cons_val_succ',Matrix.cons_val_zero',Matrix.cons_val] <;> norm_num <;> ring

private theorem coefficient_vector (a b c d e f : ℝ) : gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex =
    ![a+2,a+d+1,b+1,b+d+e+1,0,a+1,a,0,e,c,b+f+1,b,0,f] := by
  rw [gap_vector]
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 22000000 in
private theorem height_polynomials (a b c d e f : ℝ) :
    quadratic (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) = 2*K a b c d e f ∧
    cubic (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) = 6*cubicPart b c d e f := by
  rw [coefficient_vector]
  constructor <;> simp [quadratic,cubic,polar,ones,K,cubicPart,heightPart,
    SpectralMatching.hessian,Matrix.mulVec,dotProduct,SpectralMatching.sum14] <;> ring

private theorem height (A : Mat) (hA : A.rank ≤ 2) (m a b c d e f : ℝ)
    (h : ∀ p, (products A p).re = score m ![a,b,c,d,e,f] p) : m*K a b c d e f = cubicPart b c d e f := by
  have hs : (fun i => (coordinates A i).re) = m • (ones : Fin 14 → ℝ)-
      gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex := by
    funext i
    simpa only [coordinates,ones,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_one,Function.comp_apply,score]
      using h (SpectralMatching.basisIndex i)
  have hC := (real_constraints_of_rank_le_two A hA).1
  obtain ⟨hK,hP⟩ := height_polynomials a b c d e f
  rw [hs,cubic_negShift,hK,hP] at hC
  linarith only [hC]

private def row : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
private def col : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
private def index : Fin 24 → Fin 24 := ![15,13,14,16,12,17,21,19,20,22,18,23,0,5,1,3,4,2,6,11,7,9,10,8]

private theorem index_correct : ∀ j, permutation (index j) =
    BlockGapRelabel.relabelPerm row col (permutation j) := by decide +kernel

private def rectangles (m a b c d e f : ℝ) : Fin 6 → ℝ :=
  ![-K a b c d e f,-m*d,-b*e,-c*f,(1+c)*(1+d+e)+d*e,(1+b)*(1+d+f)+d*f]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem rectangles_eq (m a b c d e f : ℝ) (i : Fin 6) :
    rectangleValue (score m ![a,b,c,d,e,f] ∘ index) i = rectangles m a b c d e f i := by
  fin_cases i <;>
    simp only [rectangles,PairedMatchingReference.rectangleValue,PairedMatchingReference.cellValue,
      PairedMatchingReference.expansion,gap_vector,score,Matrix.cons_val_succ',Matrix.cons_val_zero',
      Matrix.cons_val,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,index,Function.comp_apply,K] <;>
    norm_num <;> ring

set_option maxHeartbeats 12000000 in
private theorem discriminant_eq (m a b c d e f : ℝ) (h : m*K a b c d e f = cubicPart b c d e f) :
    scoreDiscriminant (score m ![a,b,c,d,e,f] ∘ index) = cubicPart b c d e f *
      (cubicPart b c d e f-4*b*c*d*e*f) := by
  simp only [scoreDiscriminant,rectangles_eq,rectangles,Matrix.cons_val]
  have h' : (-K a b c d e f)*(-m*d) = d*cubicPart b c d e f := by linear_combination d*h
  rw [h']
  unfold PairedMatchingDiscriminant.discriminant cubicPart heightPart
  ring

/-- The paired test forces the original signed section factor to be strictly positive. -/
theorem factor_pos_of_matching (A : Mat) (hA : A.rank ≤ 2) (m a b c d e f : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h : ∀ p, (products A p).re = m - gap ![a,b,c,d,e,f] p) :
    0 < factor (![a,b,c,d,e,f] : Fin 6 → ℝ) := by
  let B := A.submatrix row col
  have hB : B.rank ≤ 2 := (Matrix.rank_submatrix A row col).le.trans hA
  have he' (j : Fin 24) : (products B j).re = (score m ![a,b,c,d,e,f] ∘ index) j := by
    change (∏ i, B i (permutation j i)).re = score m ![a,b,c,d,e,f] (index j)
    rw [BlockGapRelabel.prod_submatrix, ← index_correct j]
    exact h (index j)
  have hp : 0 < cubicPart b c d e f := by unfold cubicPart heightPart; positivity
  have hN := PairedMatchingReference.nonneg_of_rank_two B hB
  rw [funext he',discriminant_eq _ _ _ _ _ _ _ (height A hA m a b c d e f h)] at hN
  have hD := nonneg_of_mul_nonneg_right hN hp
  simp only [factor,signedPart,Matrix.cons_val]
  exact mul_pos hp (add_pos_of_nonneg_of_pos (by positivity) (by unfold heightPart; positivity))

/-- The original ordinary support for this section. -/
def support : Finset (Fin 13) := {0,7,8,9,11,12}

private theorem support_eq : support = Finset.univ.map axisEmbedding := by decide +kernel

/-- The paired sign and the exact section square imply the canonical budget. -/
theorem budgetOn_of_square (hSquare : SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes) =
    -(432 : MvPolynomial (Fin 6) ℤ) * (factor MvPolynomial.X)^2) : BudgetOn support := by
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
  let g := evaluate y ∘ SpectralCoefficientBound.sectionGap axes
  have hg (i : Fin 14) : M - (coordinates A i).re = μ*g i := by
    simpa only [coordinates,g,Function.comp_apply,evaluate_sectionGap,gap] using hh (SpectralMatching.basisIndex i)
  have hzero := SectionBudget.eliminant_zero_of_scaled_gap A M μ g hr hμ hg
  have he := SpectralEliminant.map_eliminant (evaluate y) (SpectralCoefficientBound.sectionGap axes)
  change evaluate y (SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes)) =
    SpectralEliminant.eliminant g at he
  rw [hSquare,hzero,map_mul,map_neg,map_ofNat,map_pow,map_factor] at he
  have hEvalX : evaluate y ∘ MvPolynomial.X = y := by
    funext i
    exact MvPolynomial.eval₂Hom_X' _ _ _
  rw [hEvalX] at he
  let B : Mat := Matrix.diagonal (fun i : Fin 4 => if i = 0 then (↑(μ⁻¹) : ℂ) else 1) * A
  have hB : B.rank ≤ 2 := (Matrix.rank_mul_le_right _ _).trans hr
  have hvec : (![y 0,y 1,y 2,y 3,y 4,y 5] : Fin 6 → ℝ) = y := by funext i; fin_cases i <;> rfl
  have hscore (p : Fin 24) : (products B p).re = M/μ-gap ![y 0,y 1,y 2,y 3,y 4,y 5] p := by
    have hscale : products B p = (↑(μ⁻¹) : ℂ) * products A p := by
      simp [B,products,Matrix.diagonal_mul,Fin.prod_univ_four,mul_assoc]
    simp only [hscale,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hvec]
    field_simp [hμ.ne']
    linarith only [hh p,mul_comm μ (gap y p)]
  have hf := factor_pos_of_matching B hB (M/μ) (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
    (hy 0) (hy 1).le (hy 2).le (hy 3) (hy 4).le (hy 5).le hscore
  rw [hvec] at hf
  exact False.elim ((mul_ne_zero (by norm_num) (pow_ne_zero _ hf.ne')) he)

end OMA.MDO4.PairedPrincipalCrossCycles
