import MDO4.GaleTwoPrincipalBudget
import MDO4.GaleNumeratorBudget
import MDO4.GaleNumeratorSectionSixVerified
import MDO4.PairedMatchingReference
import MDO4.PairedTriangle38Signs
import MDO4.CompactTriangleDCFSigns

/-! Two complementary Plücker tests exclude roots of the two-principal triangle section. -/
namespace OMA.MDO4.PairedTriangle38

open Matrix SpectralCubic PairedTriangle38Signs
open PairedMatchingReference (rectangleValue scoreDiscriminant)
open BlockGapCoordinates (ordinary ordinaryInt ordinaryCost exceptional exceptionalInt expectation)
open BlockGapRelabel (Mat)
open BudgetSymmetry (BudgetOn)
open ContactOrbitData (axis vertex)
open RelaxedOrders (permutation)
open SectionPolynomial (value)
open SpectralOrbit (Unitary4)
open scoped BigOperators Matrix

private abbrev axes : Fin 6 ↪ Fin 13 := SixSectionData.axes 38
private abbrev terms := SixSectionData.terms 38

private theorem axes_vector : (axes : Fin 6 → Fin 13) = ![0,1,3,8,9,11] := by decide +kernel

def support : Finset (Fin 13) := {0,1,3,8,9,11}

private theorem support_eq : support = Finset.univ.map axes := by decide +kernel

private abbrev gap := GaleTwoPrincipalBudget.gap axes
private abbrev score := GaleTwoPrincipalBudget.score axes

private def K (a b d e f : ℝ) : ℝ := a*b-a*e-b*f+(d+1)*(1+e+f)+e*f
private def P (c d e f : ℝ) : ℝ := (d+1)*(1+c+e+f)+e*f

private theorem gap_vector (a b c d e f : ℝ) :
    gap ![a,b,c,d,e,f] = ![a+b+c+2,a+c+e+1,c+1,c+e+f+1,c,b+c+f+1,a+1,a,0,f,d,
      d+f+1,1,0,b+1,0,b,0,0,0,d+e+1,d+1,e,0] := by
  funext p
  fin_cases p <;>
    simp only [gap,GaleTwoPrincipalBudget.gap,Fin.sum_univ_six,axes_vector,ordinary,ordinaryInt,exceptional,exceptionalInt,
      Matrix.cons_val_succ',Matrix.cons_val_zero',Matrix.cons_val] <;> norm_num <;> ring

private theorem basis_vector (a b c d e f : ℝ) :
    gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex =
      ![a+b+c+2,a+c+e+1,c+1,c+e+f+1,c,a+1,a,0,f,d,1,0,b,0] := by
  rw [gap_vector]
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 58000000 in
set_option maxRecDepth 16000 in
private theorem invariants (a b c d e f : ℝ) :
    quadratic (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) = 2*K a b d e f ∧
    cubic (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) = 6*P c d e f := by
  rw [basis_vector]
  constructor <;> simp [quadratic,cubic,polar,K,P,ones,SpectralMatching.hessian,Matrix.mulVec,dotProduct,
    SpectralMatching.sum14,Matrix.cons_val] <;> ring

private theorem height (A : Mat) (hA : A.rank ≤ 2) (m a b c d e f : ℝ)
    (h : ∀ p, (products A p).re = score m ![a,b,c,d,e,f] p) : m*K a b d e f = P c d e f := by
  have hs : (fun i => (coordinates A i).re) = m • (ones : Fin 14 → ℝ) -
      (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) := by
    funext i
    simpa only [coordinates,ones,Pi.sub_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul,mul_one,score,
      GaleTwoPrincipalBudget.score] using h (SpectralMatching.basisIndex i)
  have hC := (real_constraints_of_rank_le_two A hA).1
  rw [hs,cubic_negShift,(invariants a b c d e f).1,(invariants a b c d e f).2] at hC
  nlinarith only [hC]

private def row : Equiv.Perm (Fin 4) := Equiv.swap 1 3
private def col : Equiv.Perm (Fin 4) := Equiv.swap 1 2
private def index : Fin 24 → Fin 24 := ![4,1,5,3,0,2,17,15,16,13,14,12,11,9,10,7,8,6,21,23,20,18,22,19]

private theorem index_correct : ∀ p, permutation (index p) =
    BlockGapRelabel.relabelPerm row col (permutation p) := by decide +kernel

private def rectangles (m a b c d e f : ℝ) : Fin 6 → ℝ :=
  ![-K a b d e f,m*(1+e+f)-c-e-f-1,-f,b*f,c+e+1,a*(b-e)]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem rectangles_eq (m a b c d e f : ℝ) (i : Fin 6) :
    rectangleValue (score m ![a,b,c,d,e,f] ∘ index) i = rectangles m a b c d e f i := by
  fin_cases i <;>
    simp only [rectangles,PairedMatchingReference.rectangleValue,PairedMatchingReference.cellValue,
      PairedMatchingReference.expansion,gap_vector,score,GaleTwoPrincipalBudget.score,Matrix.cons_val_succ',
      Matrix.cons_val_zero',Matrix.cons_val,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,index,
      Function.comp_apply,K] <;> norm_num <;> ring

private theorem discriminant_eq (m a b c d e f : ℝ) (h : m*K a b d e f = P c d e f) :
    scoreDiscriminant (score m ![a,b,c,d,e,f] ∘ index) = f^2*phi a b c e := by
  simp only [scoreDiscriminant,rectangles_eq,rectangles,Matrix.cons_val]
  have hh : -K a b d e f*(m*(1+e+f)-c-e-f-1) =
      K a b d e f*(c+e+f+1)-P c d e f*(1+e+f) := by linear_combination -(1+e+f)*h
  rw [hh]
  unfold PairedMatchingDiscriminant.discriminant phi K P
  ring

private theorem first_pair (A : Mat) (hA : A.rank ≤ 2) (m a b c d e f : ℝ) (hf : 0 < f)
    (h : ∀ p, (products A p).re = score m ![a,b,c,d,e,f] p) : 0 ≤ phi a b c e := by
  let B := A.submatrix row col
  have hB : B.rank ≤ 2 := (Matrix.rank_submatrix A row col).le.trans hA
  have hs (j : Fin 24) : (products B j).re = (score m ![a,b,c,d,e,f] ∘ index) j := by
    change (∏ i, B i (permutation j i)).re = score m ![a,b,c,d,e,f] (index j)
    rw [BlockGapRelabel.prod_submatrix, ← index_correct j]
    exact h (index j)
  have hN := PairedMatchingReference.nonneg_of_rank_two B hB
  rw [funext hs,discriminant_eq _ _ _ _ _ _ _ (height A hA m a b c d e f h)] at hN
  exact nonneg_of_mul_nonneg_right hN (pow_pos hf _)

private theorem flip_principal (a b c d e f : ℝ) (p : Fin 24) :
    gap ![a,b,c,d,e,f] (vertex 2 p) = gap ![b,a,c,d,f,e] p := by
  fin_cases p <;> simp [gap_vector,vertex,ContactOrbitData.vertexTable,Matrix.cons_val] <;> ring

/-- The two projected discriminants are nonnegative for genuine rank-two score data. -/
theorem paired_nonneg (A : Mat) (hA : A.rank ≤ 2) (m a b c d e f : ℝ) (he : 0 < e) (hf : 0 < f)
    (h : ∀ p, (products A p).re = score m ![a,b,c,d,e,f] p) : 0 ≤ phi a b c e ∧ 0 ≤ phi b a c f := by
  refine ⟨first_pair A hA m a b c d e f hf h,?_⟩
  let B := BudgetSymmetry.stabilizerMatrix 2 A
  have hB : B.rank ≤ 2 := (BudgetSymmetry.rank_stabilizerMatrix 2 A).trans_le hA
  apply first_pair B hB m b a c d f e he
  intro p
  have hg := BudgetSymmetry.gap_stabilizer 2 A m p
  change m-(products B p).re = m-(products A (vertex 2 p)).re at hg
  rw [h] at hg
  change m-(products B p).re = m-(m-gap ![a,b,c,d,e,f] (vertex 2 p)) at hg
  rw [flip_principal] at hg
  change (products B p).re = m-gap ![b,a,c,d,f,e] p
  linarith only [hg]

private theorem tuple (y : Fin 6 → ℝ) : ![y 0,y 1,y 2,y 3,y 4,y 5] = y := by
  funext i
  fin_cases i <;> rfl

private theorem ordered (U : Unitary4) (A : Mat) (m : ℝ) (y : Fin 6 → ℝ) (hA : A.rank ≤ 2)
    (hy : ∀ i, 0 < y i) (ho : y 1 ≤ y 0)
    (hc : (∑ i, y i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional)
    (h : ∀ p, (products A p).re = score m y p) : value y terms ≠ 0 := by
  intro hz
  have caps := TwoPrincipalTriangleBudget.caps U y hy hc
  have htriangle := CompactTriangleDCFSigns.discriminant_neg y hy ho caps hz
  obtain ⟨z,hz'⟩ := TwoPrincipalTriangleParameters.present y hy ho (sub_pos.mp caps.slack_pos) htriangle
  have hpl := paired_nonneg A hA m _ _ _ _ _ _ (hy 4) (hy 5) (by rwa [tuple])
  have hD (p c e : ℝ) (hp : p < TwoPrincipalTriangleBudget.slack y/c + TwoPrincipalTriangleBudget.slack y/e)
      (hc' : 0 < c) (he : 0 < e) : 0 < TwoPrincipalTriangleBudget.slack y*(c+e)-p*c*e := by
    have hh := mul_lt_mul_of_pos_right hp (mul_pos hc' he)
    have hEq : (TwoPrincipalTriangleBudget.slack y/c+TwoPrincipalTriangleBudget.slack y/e)*(c*e) =
        TwoPrincipalTriangleBudget.slack y*(c+e) := by
      field_simp [hc'.ne',he.ne']
      ring
    rw [hEq] at hh
    linarith only [hh,mul_assoc p c e]
  have hE : 0 ≤ dcf (y 0) (y 1) (y 2) (y 4) := (hD _ _ _ caps.first (hy 2) (hy 4)).le
  have hF : 0 ≤ dcf (y 1) (y 0) (y 2) (y 5) := by
    simpa only [dcf,TwoPrincipalTriangleBudget.slack,mul_comm (y 1) (y 0)] using
      (hD _ _ _ caps.second (hy 2) (hy 5)).le
  exact (PairedTriangle38Signs.value_pos z y hz' hpl.1 hpl.2 hE hF).ne' hz

private def exchange : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 4 5

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
private theorem factor_exchange (y : Fin 6 → ℝ) : value (y ∘ exchange) terms = value y terms := by
  rw [GaleTwoPrincipalBudget.value_permuted]
  exact SectionExpression.value_eq_of_check 3 (.table (GaleTwoPrincipalBudget.permutedTerms exchange terms))
    (.table terms) (by decide +kernel) y

/-- Exclude a signed zero in the actual unitary budget using the paired triangle comparisons. -/
theorem no_matching_of_zero (U : Unitary4) (A : Mat) (m : ℝ) (y : Fin 6 → ℝ)
    (hA : A.rank ≤ 2) (hy : ∀ i, 0 < y i)
    (hc : (∑ i, y i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional)
    (h : ∀ p, (products A p).re = score m y p) (hz : value y terms = 0) : False :=
  GaleTwoPrincipalBudget.either_order axes exchange (by decide +kernel) (by decide +kernel)
    (by decide +kernel) factor_exchange ordered U A m y hA hy hc h hz

/-- The triangle budget from the checked sign decomposition and its signed matching identity. -/
theorem budgetOn_of_identity (hid : GaleNumeratorBudget.SectionIdentity axes (fun y => value y terms)) :
    BudgetOn support := by
  apply GaleNumeratorBudget.budgetOn_of_excluded axes support_eq.le hid
  intro U A m y hA _ hy hc h hz
  exact no_matching_of_zero U A m y hA
    (fun i => hy i (support_eq.symm ▸ Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)) hc h hz

/-- The canonical six-axis triangle budget. -/
theorem budgetOn : BudgetOn ({0,1,3,8,9,11} : Finset (Fin 13)) :=
  budgetOn_of_identity (GaleNumeratorSection.Six.Peeling.verified_identity 38)

end OMA.MDO4.PairedTriangle38
