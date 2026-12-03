import MDO4.Principal87Signs
import MDO4.PairedMatchingReference
import MDO4.SixKroneckerBatch87
import MDO4.SixKroneckerSquare
import MDO4.SectionBudget

/-! The principal and five-cycle section is excluded by two fixed pairings. -/
namespace OMA.MDO4.PairedPrincipalCycle

open Matrix SpectralCubic
open Principal87Forms (lowProducts highProducts aLow bLow cLow)
open Principal87Signs (P₀_formula low_neg high_neg)
open PairedMatchingReference (rectangleValue scoreDiscriminant)
open MixedPrincipalData (axes terms k₀ crossSum q)
open MixedSingletonPolynomial (P₀)
open BlockGapCoordinates (ordinary exceptional ordinaryInt exceptionalInt)
open BlockGapRelabel (Mat rankTwoGap)
open BudgetSymmetry (BudgetOn)
open SevenContactTarget (positiveSupport)
open RelaxedOrders (permutation)
open scoped BigOperators Matrix

private def gap (x : Fin 6 → ℝ) (p : Fin 24) : ℝ := exceptional p + ∑ i, x i * ordinary (axes i) p
private def score (m : ℝ) (x : Fin 6 → ℝ) (p : Fin 24) : ℝ := m - gap x p
private def charge (u : Fin 5 → ℝ) (a : ℝ) : ℝ := k₀ u-a*crossSum u
private def mass (u : Fin 5 → ℝ) (a : ℝ) : ℝ := P₀ u-a*u 2*u 3

private theorem axes_eq : (axes : Fin 6 → Fin 13) = ![0,7,8,9,10,11] := by decide +kernel

private theorem gap_vector (a b c d e f : ℝ) :
    gap ![a,b,c,d,e,f] = ![a+2,a+d+1,b+1,b+d+f+1,0,f+1,a+e+1,a,0,f,c,c+e+f+1,
      b+e+1,b,1,0,0,e,0,0,c+d+1,c+1,d,0] := by
  funext p
  fin_cases p <;>
    simp only [gap,axes_eq,ordinary,ordinaryInt,exceptional,exceptionalInt,Fin.sum_univ_six,
      Matrix.cons_val_succ',Matrix.cons_val_zero',Matrix.cons_val] <;> norm_num <;> ring

private theorem coefficient_vector (a b c d e f : ℝ) : gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex =
    ![a+2,a+d+1,b+1,b+d+f+1,0,a+e+1,a,0,f,c,b+e+1,b,0,0] := by
  rw [gap_vector]
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 16000 in
private theorem height_polynomials (a b c d e f : ℝ) :
    quadratic (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) = 2*charge ![b,c,d,e,f] a ∧
    cubic (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) = 6*mass ![b,c,d,e,f] a := by
  rw [coefficient_vector]
  constructor <;> simp [quadratic,cubic,polar,ones,charge,mass,k₀,crossSum,P₀_formula,
    SpectralMatching.hessian,Matrix.mulVec,dotProduct,SpectralMatching.sum14,Matrix.cons_val] <;> ring

private theorem height_relation (A : Mat) (hA : A.rank ≤ 2) (m : ℝ) (x : Fin 6 → ℝ)
    (h : ∀ p, (products A p).re = score m x p) : m*charge (x ∘ Fin.succ) (x 0) = mass (x ∘ Fin.succ) (x 0) := by
  have hs : (fun i => (coordinates A i).re) = m • (ones : Fin 14 → ℝ)-gap x ∘ SpectralMatching.basisIndex := by
    funext i
    simpa only [coordinates,ones,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_one,Function.comp_apply,score]
      using h (SpectralMatching.basisIndex i)
  have hC := (real_constraints_of_rank_le_two A hA).1
  rw [hs,cubic_negShift] at hC
  have hv : (![x 0,x 1,x 2,x 3,x 4,x 5] : Fin 6 → ℝ) = x := by funext i; fin_cases i <;> rfl
  have hu : (![x 1,x 2,x 3,x 4,x 5] : Fin 5 → ℝ) = x ∘ Fin.succ := by funext i; fin_cases i <;> rfl
  obtain ⟨hK,hP⟩ := height_polynomials (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  rw [hv,hu] at hK hP
  rw [hK,hP] at hC
  linarith only [hC]

private def row (high : Bool) : Equiv.Perm (Fin 4) :=
  if high then Equiv.swap 1 2 * Equiv.swap 2 3 else Equiv.swap 0 1 * Equiv.swap 2 3
private def col (high : Bool) : Equiv.Perm (Fin 4) :=
  if high then 1 else Equiv.swap 0 2 * Equiv.swap 1 3
private def index (high : Bool) : Fin 24 → Fin 24 :=
  if high then ![4,2,5,0,3,1,10,8,11,6,9,7,16,14,17,12,15,13,22,20,23,18,21,19]
  else ![23,22,2,3,8,9,17,16,4,5,10,11,12,13,18,19,7,6,14,15,20,21,1,0]

private theorem index_correct (b : Bool) : ∀ j, permutation (index b j) =
    BlockGapRelabel.relabelPerm (row b) (col b) (permutation j) := by
  cases b <;> decide +kernel

private def rectangles (hi : Bool) (m a b c d e f : ℝ) : Fin 6 → ℝ :=
  let k := charge ![b,c,d,e,f] a
  if hi then ![-k,-m*(d+e)+a*(d+e)+(1+d)*(1+e), a*d-b*d-b,
    a*d-c*d-c*f-c-d*f, -a*e+c*e, -a*e+b*e+b*f+e*f+f]
  else ![-k,m*(1+b+c+d+e)-(k₀ ![b,c,d,e,f]-b*d-c*e+b*c+d*e),
    -(b*(e+f)+e*f+e), -(b*(1+e+f)+e*f-a*e), (1+c)*(1+d+f)+d*f, c*(d+f)+d*f+f-a*d]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16000 in
private theorem rectangles_eq (hi : Bool) (m a b c d e f : ℝ) (i : Fin 6) :
    rectangleValue (score m ![a,b,c,d,e,f] ∘ index hi) i = rectangles hi m a b c d e f i := by
  cases hi <;> fin_cases i <;>
    simp only [rectangles,PairedMatchingReference.rectangleValue,PairedMatchingReference.cellValue,
      PairedMatchingReference.expansion,gap_vector,score,Matrix.cons_val_succ',Matrix.cons_val_zero',
      Matrix.cons_val,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,index,Function.comp_apply,
      charge,k₀,crossSum,Bool.false_eq_true,↓reduceIte] <;> norm_num <;> ring

set_option maxHeartbeats 14000000 in
private theorem discriminant_eq (hi : Bool) (m a b c d e f : ℝ)
    (h : m*charge ![b,c,d,e,f] a = mass ![b,c,d,e,f] a) :
    scoreDiscriminant (score m ![a,b,c,d,e,f] ∘ index hi) =
      Principal87Forms.discriminant
        (if hi then highProducts ![b,c,d,e,f] a else lowProducts ![b,c,d,e,f] a) := by
  let v := if hi then highProducts ![b,c,d,e,f] a else lowProducts ![b,c,d,e,f] a
  let r := rectangleValue (score m ![a,b,c,d,e,f] ∘ index hi)
  have hp (j : Fin 3) : r (![0,2,4] j) * r (![1,3,5] j) = v j := by
    cases hi <;> fin_cases j <;>
      simp only [r,v,rectangles_eq,rectangles,highProducts,lowProducts,aLow,bLow,cLow,
        Matrix.cons_val_succ',Matrix.cons_val_zero',Matrix.cons_val,charge,mass,k₀,crossSum,
        Bool.false_eq_true,↓reduceIte] at h ⊢ <;> norm_num
    all_goals first
      | exact Or.inl trivial
      | exact Or.inr trivial
      | linear_combination -(1+b+c+d+e)*h
      | linear_combination (d+e)*h
      | ring_nf <;> simp
  change PairedMatchingDiscriminant.discriminant (r 0*r 1) (r 2*r 3) (r 4*r 5) = _
  rw [show r 0*r 1 = v 0 from hp 0, show r 2*r 3 = v 1 from hp 1, show r 4*r 5 = v 2 from hp 2]
  unfold PairedMatchingDiscriminant.discriminant Principal87Forms.discriminant
  ring

private theorem no_matching (A : Mat) (hA : A.rank ≤ 2) (m : ℝ) (x : Fin 6 → ℝ)
    (hx : ∀ i, 0 < x i) (hq : q (x ∘ Fin.succ) (x 0) = 0)
    (h : ∀ p, (products A p).re = score m x p) : False := by
  have hM := height_relation A hA m x h
  have hv : (![x 0,x 1,x 2,x 3,x 4,x 5] : Fin 6 → ℝ) = x := by funext i; fin_cases i <;> rfl
  have hu : (![x 1,x 2,x 3,x 4,x 5] : Fin 5 → ℝ) = x ∘ Fin.succ := by funext i; fin_cases i <;> rfl
  have hn (hi : Bool) : 0 ≤ Principal87Forms.discriminant
      (if hi then highProducts (x ∘ Fin.succ) (x 0) else lowProducts (x ∘ Fin.succ) (x 0)) := by
    let B := A.submatrix (row hi) (col hi)
    have hB : B.rank ≤ 2 := (Matrix.rank_submatrix A (row hi) (col hi)).le.trans hA
    have he (j : Fin 24) : (products B j).re = (score m x ∘ index hi) j := by
      change (∏ i, B i (permutation j i)).re = score m x (index hi j)
      rw [BlockGapRelabel.prod_submatrix, ← index_correct hi j]
      exact h (index hi j)
    have hn := PairedMatchingReference.nonneg_of_rank_two B hB
    have hD := discriminant_eq hi m (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (hu.symm ▸ hM)
    rw [hv,hu] at hD
    rwa [funext he,hD] at hn
  by_cases h₁ : x 0 = 1
  · rw [h₁] at hq
    exact (MixedPrincipalData.q_at_one_pos _ (fun i => hx i.succ)).ne' hq
  · rcases lt_or_gt_of_ne h₁ with hlt|hgt
    · exact (not_lt_of_ge (hn false)) (low_neg _ (fun i => hx i.succ) (hx 0).le hlt hq)
    · exact (not_lt_of_ge (hn true)) (high_neg _ (fun i => hx i.succ) hgt hq)

/-- This normalized matching gap cannot realize a zero of the signed section factor. -/
theorem no_matching_of_zero (A : Mat) (hA : A.rank ≤ 2) (m : ℝ) (x : Fin 6 → ℝ)
    (hx : ∀ i, 0 < x i)
    (hgap : ∀ p, (products A p).re = m-(exceptional p+∑ i, x i*ordinary (axes i) p))
    (hq : SectionPolynomial.value x terms = 0) : False := by
  have hu : Fin.cases (x 0) (x ∘ Fin.succ) = x := by funext i; exact Fin.cases rfl (fun _ => rfl) i
  rw [← hu,MixedPrincipalData.value_eq] at hq
  exact no_matching A hA m x hx hq hgap

private theorem section_square : SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes) =
    -(432 : MvPolynomial (Fin 6) ℤ) * (SectionPolynomial.polynomial terms)^2 :=
  SixKroneckerSquare.square_of_checked 87 SixKroneckerBatch87.checked

/-- The ordinary support with one principal minor and five four-cycles. -/
def support : Finset (Fin 13) := {0,7,8,9,10,11}

private theorem support_eq : support = Finset.univ.map axes := by decide +kernel

/-- The principal and five-cycle support passes the canonical budget. -/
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
  let B : Mat := Matrix.diagonal (fun i : Fin 4 => if i = 0 then (↑(μ⁻¹) : ℂ) else 1) * A
  have hB : B.rank ≤ 2 := (Matrix.rank_mul_le_right _ _).trans hr
  have hscore (p : Fin 24) : (products B p).re = score (M/μ) y p := by
    have hscale : products B p = (↑(μ⁻¹) : ℂ) * products A p := by
      simp [B,products,Matrix.diagonal_mul,Fin.prod_univ_four,mul_assoc]
    simp only [hscale,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,score]
    field_simp [hμ.ne']
    linarith only [hh p,mul_comm μ (gap y p)]
  exact False.elim (no_matching_of_zero B hB (M/μ) y hy hscore hz)

end OMA.MDO4.PairedPrincipalCycle
