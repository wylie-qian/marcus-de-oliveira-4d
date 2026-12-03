import MDO4.PairedMatchingReference
import MDO4.PairedSingletonQuadratic
import MDO4.SectionBudget

/-! A paired rectangle gives the required sign on the two-singleton rank-two scores. -/

namespace OMA.MDO4.PairedSingletonSpectral

open Matrix SpectralCubic
open PairedMatchingDiscriminant (discriminant)
open PairedMatchingReference (scoreDiscriminant)
open PairedSingletonQuadratic (pairedFactor)
open SixChamberTriangleFactors (axes)
open BlockGapCoordinates (ordinary exceptional ordinaryInt exceptionalInt)
open BlockGapRelabel (Mat)
open RelaxedOrders (permutation)
open scoped BigOperators Matrix

def gap (x : Fin 6 → ℝ) (p : Fin 24) : ℝ := exceptional p + ∑ i, x i * ordinary (axes i) p

def score (m : ℝ) (x : Fin 6 → ℝ) (p : Fin 24) : ℝ := m - gap x p

private def K (a d e f : ℝ) : ℝ := (d+1)*(f+1)+(d+f+1-a)*e
private def P (b c d e f : ℝ) : ℝ := (d+1+b)*(f+1+c)+(d+f+1)*e

private theorem axes_eq : (axes : Fin 6 → Fin 13) = ![0,3,4,7,9,12] := by decide +kernel

private theorem gap_vector (a b c d e f : ℝ) :
    gap ![a,b,c,d,e,f] = ![a+b+c+2,a+b+c+e+1,b+d+1,b+d+e+1,b,b+1,a+1,a,
      0,0,0,1,d+f+1,d,c+f+1,c,0,0,f,0,c+e+f+1,c+1,e,0] := by
  funext p
  fin_cases p <;>
    simp only [gap,axes_eq,ordinary,ordinaryInt,exceptional,exceptionalInt,Fin.sum_univ_six,
      Matrix.cons_val_succ',Matrix.cons_val_zero',Matrix.cons_val] <;> norm_num <;> ring

private theorem basis_vector (a b c d e f : ℝ) :
    gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex =
      ![a+b+c+2,a+b+c+e+1,b+d+1,b+d+e+1,b,a+1,a,0,0,0,d+f+1,d,0,f] := by
  rw [gap_vector]
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 95000000 in
set_option maxRecDepth 16000 in
private theorem invariants (a b c d e f : ℝ) :
    quadratic (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) = 2*K a d e f ∧
    cubic (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) = 6*P b c d e f := by
  rw [basis_vector]
  constructor <;> simp [quadratic,cubic,polar,K,P,ones,SpectralMatching.hessian,Matrix.mulVec,dotProduct,
    SpectralMatching.sum14,Matrix.cons_val] <;> ring

private theorem height (A : Mat) (hA : A.rank ≤ 2) (m a b c d e f : ℝ)
    (h : ∀ p, (products A p).re = score m ![a,b,c,d,e,f] p) : m*K a d e f = P b c d e f := by
  have hscore : (fun i => (coordinates A i).re) = m • (ones : Fin 14 → ℝ) -
      (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) := by
    funext i
    simpa only [coordinates,ones,Pi.sub_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul,mul_one,score] using
      h (SpectralMatching.basisIndex i)
  have hC := (real_constraints_of_rank_le_two A hA).1
  rw [hscore,cubic_negShift,(invariants a b c d e f).1,(invariants a b c d e f).2] at hC
  nlinarith only [hC]

private def matrixRow : Equiv.Perm (Fin 4) := Equiv.swap 2 3
private def matrixCol : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2

private def scoreIndex : Fin 24 → Fin 24 := ![9,8,7,6,10,11,15,14,13,12,16,17,1,0,3,2,5,4,20,21,22,23,19,18]

private theorem scoreIndex_correct : ∀ p, permutation (scoreIndex p) =
    BlockGapRelabel.relabelPerm matrixRow matrixCol (permutation p) := by decide +kernel

private def pairProduct (h : Fin 24 → ℝ) (j : Fin 3) : ℝ :=
  PairedMatchingReference.rectangleValue h (![0,2,4] j) *
    PairedMatchingReference.rectangleValue h (![1,3,5] j)

private def pairFormula (m a b c d e f : ℝ) : Fin 3 → ℝ :=
  ![-((m*(d+f+1-a)-(d+f+1))*K a d e f),-(b*(f-b)*(f+1)),-(c*(b+d+1)^2)]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem pair_formula (m a b c d e f : ℝ) (i : Fin 3) :
    pairProduct (score m ![a,b,c,d,e,f] ∘ scoreIndex) i = pairFormula m a b c d e f i := by
  fin_cases i <;>
    simp only [pairProduct,pairFormula,PairedMatchingReference.rectangleValue,
      PairedMatchingReference.cellValue,PairedMatchingReference.expansion,gap_vector,score,scoreIndex,
      Function.comp_apply,K,Matrix.cons_val_succ',Matrix.cons_val_zero',Matrix.cons_val,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> norm_num <;> ring

private theorem neg_discriminant (a b c : ℝ) : discriminant (-a) (-b) (-c) = discriminant a b c := by
  unfold discriminant
  ring

private theorem score_factor (m a b c d e f : ℝ) (h : m*K a d e f = P b c d e f) :
    scoreDiscriminant (score m ![a,b,c,d,e,f] ∘ scoreIndex) = (d+1+b)^2*pairedFactor a b c (f+1) := by
  change discriminant (pairProduct _ 0) (pairProduct _ 1) (pairProduct _ 2) = _
  rw [pair_formula _ _ _ _ _ _ _ 0,pair_formula _ _ _ _ _ _ _ 1,pair_formula _ _ _ _ _ _ _ 2]
  simp only [pairFormula,Matrix.cons_val]
  rw [neg_discriminant]
  rw [show (m*(d+f+1-a)-(d+f+1))*K a d e f = (d+f+1-a)*P b c d e f-(d+f+1)*K a d e f by
    linear_combination (d+f+1-a)*h]
  unfold discriminant pairedFactor P K
  ring

/-- A rank-two realization forces a nonnegative central-axis factor on the full section. -/
theorem paired_nonneg (A : Mat) (hA : A.rank ≤ 2) (m a b c d e f : ℝ)
    (hpos : 0 < d+1+b) (h : ∀ p, (products A p).re = score m ![a,b,c,d,e,f] p) :
    0 ≤ pairedFactor a b c (f+1) := by
  let B := A.submatrix matrixRow matrixCol
  have hB : B.rank ≤ 2 := (Matrix.rank_submatrix A matrixRow matrixCol).le.trans hA
  have he (j : Fin 24) : (products B j).re = (score m ![a,b,c,d,e,f] ∘ scoreIndex) j := by
    change (∏ i, (A.submatrix matrixRow matrixCol) i (permutation j i)).re = score m ![a,b,c,d,e,f] (scoreIndex j)
    rw [BlockGapRelabel.prod_submatrix, ← scoreIndex_correct j]
    exact h (scoreIndex j)
  have ht := PairedMatchingReference.nonneg_of_rank_two B hB
  rw [funext he,score_factor _ _ _ _ _ _ _ (height A hA m a b c d e f h)] at ht
  exact nonneg_of_mul_nonneg_right ht (sq_pos_of_pos hpos)

end OMA.MDO4.PairedSingletonSpectral
