import MDO4.PairedMatchingReference
import MDO4.SixRow96Radial

/-! The same paired matching comparison on all four CCF regions. -/
namespace OMA.MDO4.Paired96Matching

open Matrix SpectralCubic
open BlockGapCoordinates (exceptional exceptionalInt ordinary ordinaryInt)
open BlockGapRelabel (Mat)
open PairedMatchingReference (rectangleValue scoreDiscriminant)
open RelaxedOrders (permutation)
open SixRow96Radial (axes)
open scoped Matrix BigOperators

def K {R : Type*} [CommRing R] (d e f : R) : R := 1+d+e+f+d*e+d*f+e*f
def P {R : Type*} [CommRing R] (a b c d e f : R) : R :=
  K d e f+(1+a)*(1+b)*(1+c)-1+a*d+b*f+c*e

/-- The discriminant for the labelled pairs `(1,3)` and `(4,7)`. -/
def delta {R : Type*} [CommRing R] (a b c d e f : R) : R :=
  let A := K d e f*(K d e f+a*b+a+b+a*d+b*f)-P a b c d e f*(1+d+f)
  let B := (a*d+d*e+d*f+d+e*f)*(b*f+d*e+d*f+e*f+f)
  let C := ((1+a)*(1+b)+e)*(e-c)
  (A-B-C)^2-4*B*C

private def gap (x : Fin 6 → ℝ) (p : Fin 24) : ℝ := exceptional p + ∑ i, x i * ordinary (axes i) p
private def score (m : ℝ) (x : Fin 6 → ℝ) (p : Fin 24) : ℝ := m-gap x p

private theorem axes_eq : (axes : Fin 6 → Fin 13) = ![3,4,5,8,9,11] := by decide +kernel

private theorem gaps (a b c d e f : ℝ) : gap ![a,b,c,d,e,f] =
    ![a+b+c+2,a+b+e+1,a+1,a+e+f+1,a,a+c+f+1,c+1,0,0,f,d,c+d+f+1,1,0,b+1,b,0,0,0,c,b+d+e+1,b+c+d+1,e,0] := by
  funext p
  fin_cases p <;>
    simp only [gap,axes_eq,ordinary,ordinaryInt,exceptional,exceptionalInt,Fin.sum_univ_six,
      Matrix.cons_val_succ',Matrix.cons_val_zero',Matrix.cons_val] <;> norm_num <;> ring

private theorem basis (a b c d e f : ℝ) : gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex =
    ![a+b+c+2,a+b+e+1,a+1,a+e+f+1,a,c+1,0,0,f,d,1,0,0,0] := by
  rw [gaps]
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 23000000 in
private theorem invariants (a b c d e f : ℝ) :
    quadratic (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) = 2*K d e f ∧
    cubic (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) = 6*P a b c d e f := by
  rw [basis]
  constructor <;> simp [quadratic,cubic,polar,ones,K,P,SpectralMatching.hessian,
    Matrix.mulVec,dotProduct,SpectralMatching.sum14] <;> ring

private theorem height (A : Mat) (hA : A.rank ≤ 2) (m a b c d e f : ℝ)
    (h : ∀ p, (products A p).re = score m ![a,b,c,d,e,f] p) : m*K d e f = P a b c d e f := by
  have hs : (fun i => (coordinates A i).re) = m • (ones : Fin 14 → ℝ)-
      gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex := by
    funext i
    simpa only [coordinates,ones,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_one,Function.comp_apply,score]
      using h (SpectralMatching.basisIndex i)
  have hC := (real_constraints_of_rank_le_two A hA).1
  obtain ⟨hK,hP⟩ := invariants a b c d e f
  rw [hs,cubic_negShift,hK,hP] at hC
  linarith only [hC]

private def row : Equiv.Perm (Fin 4) := Equiv.swap 0 1
private def col : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
private def index : Fin 24 → Fin 24 := ![14,15,0,1,21,20,8,9,2,3,23,22,6,7,12,13,18,19,11,10,17,16,4,5]

private theorem index_correct : ∀ j, permutation (index j) =
    BlockGapRelabel.relabelPerm row col (permutation j) := by decide +kernel

private def rectangles (m a b c d e f : ℝ) : Fin 6 → ℝ :=
  ![K d e f,K d e f+a*b+a+b+a*d+b*f-m*(1+d+f), (a*d+d*e+d*f+d+e*f),
    b*f+d*e+d*f+e*f+f, -((1+a)*(1+b)+e), c-e]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 17000 in
private theorem rectangles_eq (m a b c d e f : ℝ) (i : Fin 6) :
    rectangleValue (score m ![a,b,c,d,e,f] ∘ index) i = rectangles m a b c d e f i := by
  fin_cases i <;>
    simp only [rectangles,PairedMatchingReference.rectangleValue,PairedMatchingReference.cellValue,
      PairedMatchingReference.expansion,gaps,score,Matrix.cons_val_succ',Matrix.cons_val_zero',
      Matrix.cons_val,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,index,Function.comp_apply,K] <;>
    norm_num <;> ring

private theorem disc_eq (m a b c d e f : ℝ) (h : m*K d e f = P a b c d e f) :
    scoreDiscriminant (score m ![a,b,c,d,e,f] ∘ index) = delta a b c d e f := by
  simp only [scoreDiscriminant,rectangles_eq,rectangles,Matrix.cons_val]
  have h' : K d e f*(K d e f+a*b+a+b+a*d+b*f-m*(1+d+f)) =
      K d e f*(K d e f+a*b+a+b+a*d+b*f)-P a b c d e f*(1+d+f) := by
    linear_combination -(1+d+f)*h
  rw [h']
  unfold PairedMatchingDiscriminant.discriminant delta
  ring

/-- The paired polynomial is nonnegative on an actual normalized rank-two matching score. -/
theorem nonneg_of_matching (A : Mat) (hA : A.rank ≤ 2) (m : ℝ) (x : Fin 6 → ℝ)
    (h : ∀ p, (products A p).re = m-(exceptional p+∑ i, x i*ordinary (axes i) p)) :
    0 ≤ delta (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  have hx : (![x 0,x 1,x 2,x 3,x 4,x 5] : Fin 6 → ℝ) = x := by funext i; fin_cases i <;> rfl
  have hs (p : Fin 24) : (products A p).re = score m ![x 0,x 1,x 2,x 3,x 4,x 5] p := by
    rw [hx]
    exact h p
  let B := A.submatrix row col
  have hB : B.rank ≤ 2 := (Matrix.rank_submatrix A row col).le.trans hA
  have he (p : Fin 24) : (products B p).re = (score m ![x 0,x 1,x 2,x 3,x 4,x 5] ∘ index) p := by
    change (∏ i, B i (permutation p i)).re = score m ![x 0,x 1,x 2,x 3,x 4,x 5] (index p)
    rw [BlockGapRelabel.prod_submatrix, ← index_correct p]
    exact hs (index p)
  have hn := PairedMatchingReference.nonneg_of_rank_two B hB
  rwa [funext he,disc_eq _ _ _ _ _ _ _ (height A hA _ _ _ _ _ _ _ hs)] at hn

end OMA.MDO4.Paired96Matching
