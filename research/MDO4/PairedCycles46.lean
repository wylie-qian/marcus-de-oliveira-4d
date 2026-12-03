import MDO4.GaleTwoPrincipalBudget
import MDO4.GaleNumeratorBudget
import MDO4.GaleNumeratorSectionSixVerified
import MDO4.PairedMatchingReference
import MDO4.PairedCycles46Box
import MDO4.PrincipalSectionPositivity
import MDO4.TwoPrincipalCycleCharts

/-! The two-principal cycle budget follows from a complementary Plücker box. -/
namespace OMA.MDO4.PairedCycles46

open Matrix SpectralCubic
open PairedMatchingReference (rectangleValue scoreDiscriminant)
open BlockGapCoordinates (ordinary ordinaryInt ordinaryCost exceptional exceptionalInt expectation)
open BlockGapRelabel (Mat)
open BudgetSymmetry (BudgetOn)
open ContactOrbitData (axis vertex)
open RelaxedOrders (permutation)
open SectionPolynomial (value)
open SpectralOrbit (Unitary4)
open scoped BigOperators Matrix

private abbrev axes : Fin 6 ↪ Fin 13 := SixSectionData.axes 46
private abbrev terms := SixSectionData.terms 46

private theorem axes_vector : (axes : Fin 6 → Fin 13) = ![0,1,9,10,11,12] := by decide +kernel

def support : Finset (Fin 13) := {0,1,9,10,11,12}

private theorem support_eq : support = Finset.univ.map axes := by decide +kernel

private abbrev gap := GaleTwoPrincipalBudget.gap axes
private abbrev score := GaleTwoPrincipalBudget.score axes

private def fixed (e f : ℝ) : ℝ := 1+e+f
private def product (e f : ℝ) : ℝ := (1+e)*(1+f)

private def K (a b c d e f : ℝ) : ℝ :=
  fixed e f+b*(1+a-fixed e f)-(a-fixed e f)*(c+d)

private def P (a b c d e f : ℝ) : ℝ :=
  product e f*(c+d+1)-b*e*f-(a-fixed e f)*c*d

private theorem gap_vector (a b c d e f : ℝ) :
    gap ![a,b,c,d,e,f] = ![a+b+2,a+c+1,1,c+e+1,0,b+e+1,a+d+1,a,0,e,0,
      d+e+1,d+f+1,0,b+f+1,0,b,d,f,0,c+f+1,1,c,0] := by
  funext p
  fin_cases p <;>
    simp only [gap,GaleTwoPrincipalBudget.gap,Fin.sum_univ_six,axes_vector,ordinary,ordinaryInt,exceptional,exceptionalInt,
      Matrix.cons_val_succ',Matrix.cons_val_zero',Matrix.cons_val] <;> norm_num <;> ring

private theorem basis_vector (a b c d e f : ℝ) :
    gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex =
      ![a+b+2,a+c+1,1,c+e+1,0,a+d+1,a,0,e,0,d+f+1,0,b,f] := by
  rw [gap_vector]
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 58000000 in
set_option maxRecDepth 16000 in
private theorem invariants (a b c d e f : ℝ) :
    quadratic (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) = 2*K a b c d e f ∧
    cubic (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) = 6*P a b c d e f := by
  rw [basis_vector]
  constructor <;> simp [quadratic,cubic,polar,K,P,fixed,product,ones,SpectralMatching.hessian,
    Matrix.mulVec,dotProduct,SpectralMatching.sum14,Matrix.cons_val] <;> ring

private theorem height (A : Mat) (hA : A.rank ≤ 2) (m a b c d e f : ℝ)
    (h : ∀ p, (products A p).re = score m ![a,b,c,d,e,f] p) : m*K a b c d e f = P a b c d e f := by
  have hs : (fun i => (coordinates A i).re) = m • (ones : Fin 14 → ℝ) -
      (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) := by
    funext i
    simpa only [coordinates,ones,Pi.sub_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul,mul_one,score,
      GaleTwoPrincipalBudget.score] using
      h (SpectralMatching.basisIndex i)
  have hC := (real_constraints_of_rank_le_two A hA).1
  rw [hs,cubic_negShift,(invariants a b c d e f).1,(invariants a b c d e f).2] at hC
  nlinarith only [hC]

private def row : Equiv.Perm (Fin 4) := Equiv.swap 1 3
private def col : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
private def index : Fin 24 → Fin 24 := ![14,12,15,17,13,16,20,18,21,23,19,22,1,4,0,2,5,3,7,10,6,8,11,9]

private theorem index_correct : ∀ p, permutation (index p) =
    BlockGapRelabel.relabelPerm row col (permutation p) := by decide +kernel

private def rectangles (m a b c d e f : ℝ) : Fin 6 → ℝ :=
  ![K a b c d e f,m*(c+d-b)-c*d,(c+1)*(f+1),(c+1)*(e+1),b*f-d*f-d,b*e-d*e-d]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem rectangles_eq (m a b c d e f : ℝ) (i : Fin 6) :
    rectangleValue (score m ![a,b,c,d,e,f] ∘ index) i = rectangles m a b c d e f i := by
  fin_cases i <;>
    simp only [rectangles,PairedMatchingReference.rectangleValue,PairedMatchingReference.cellValue,
      PairedMatchingReference.expansion,gap_vector,score,GaleTwoPrincipalBudget.score,Matrix.cons_val_succ',Matrix.cons_val_zero',
      Matrix.cons_val,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,index,Function.comp_apply,K,fixed] <;>
    norm_num <;> ring

private def difference (b c d e f : ℝ) : ℝ :=
  (c+1)*((d-b)*(fixed e f+2*e*f-b)-product e f-b^2)-e*f*(d-b)

private def metric (b d e f : ℝ) : ℝ := ((1+e)*(d-b)+b)*((1+f)*(d-b)+b)

private theorem discriminant_eq (m a b c d e f : ℝ) (h : m*K a b c d e f = P a b c d e f) :
    scoreDiscriminant (score m ![a,b,c,d,e,f] ∘ index) =
      difference b c d e f ^ 2 - 4*(c+1)^2*product e f*metric b d e f := by
  simp only [scoreDiscriminant,rectangles_eq,rectangles,Matrix.cons_val]
  have h' : K a b c d e f * (m*(c+d-b)-c*d) =
      P a b c d e f * (c+d-b)-K a b c d e f*c*d := by linear_combination (c+d-b)*h
  rw [h']
  unfold PairedMatchingDiscriminant.discriminant difference metric P K fixed product
  ring

private theorem discriminant_neg (b c d e f : ℝ) (hb : 0 < b) (hb' : b < 1)
    (hc : 0 ≤ c) (he : 0 ≤ e) (hf : 0 ≤ f) (hd : b+1/3 ≤ d) :
    difference b c d e f ^ 2 - 4*(c+1)^2*product e f*metric b d e f < 0 := by
  let u := d-b
  let V := product e f
  let D := difference b c d e f
  let W := 2*(c+1)*(V*u+b)
  have hV : 1 ≤ V := by dsimp [V,product]; nlinarith only [he,hf,mul_nonneg he hf]
  have hu : 1/3 ≤ u := by dsimp [u]; linarith only [hd]
  have hu0 : 0 ≤ u := (by norm_num : (0:ℝ) ≤ 1/3).trans hu
  have hw : 0 ≤ e*f := mul_nonneg he hf
  have hF : 0 < fixed e f := by unfold fixed; positivity
  have h₁ : 0 < W-D := by
    have hEq : W-D = (c+1)*((fixed e f+b)*u+V+b^2+2*b)+e*f*u := by
      dsimp [W,D,u,V,difference,fixed,product]
      ring
    rw [hEq]
    positivity
  have h₀ : 0 < (3*V-b)*u-V-b^2+2*b := by
    have hpos := mul_pos hb (show 0 < (5/3:ℝ)-b by linarith only [hb'])
    have hcoeff : 0 ≤ 3*V-b := by linarith only [hV,hb']
    nlinarith only [hpos,mul_nonneg hcoeff (sub_nonneg.mpr hu)]
  have h₂ : 0 < W+D := by
    have hEq : W+D = (c+1)*((3*V-b)*u-V-b^2+2*b)+c*(e*f)*u := by
      dsimp [W,D,u,V,difference,fixed,product]
      ring
    rw [hEq]
    exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) h₀) (mul_nonneg (mul_nonneg hc hw) hu0)
  have hW : D^2 < W^2 := by nlinarith only [mul_pos h₁ h₂]
  have hmetricEq : V*metric b d e f-(V*u+b)^2 = b*V*(e+f)*u+b^2*(V-1) := by
    dsimp [V,u,metric,product]
    ring
  have hmetric : (V*u+b)^2 ≤ V*metric b d e f := by
    apply sub_nonneg.mp
    rw [hmetricEq]
    positivity
  have hW' : W^2 ≤ 4*(c+1)^2*V*metric b d e f := by
    have hmul := mul_le_mul_of_nonneg_left hmetric (show 0 ≤ 4*(c+1)^2 by positivity)
    dsimp [W]
    nlinarith only [hmul]
  exact sub_neg.mpr (hW.trans_le hW')

private theorem right_cap (A : Mat) (hA : A.rank ≤ 2) (m a b c d e f : ℝ)
    (hb : 0 < b) (hb' : b < 1) (hc : 0 ≤ c) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h : ∀ p, (products A p).re = score m ![a,b,c,d,e,f] p) : d < b+1/3 := by
  let B := A.submatrix row col
  have hB : B.rank ≤ 2 := (Matrix.rank_submatrix A row col).le.trans hA
  have hs (j : Fin 24) : (products B j).re = (score m ![a,b,c,d,e,f] ∘ index) j := by
    change (∏ i, B i (permutation j i)).re = score m ![a,b,c,d,e,f] (index j)
    rw [BlockGapRelabel.prod_submatrix, ← index_correct j]
    exact h (index j)
  have hN := PairedMatchingReference.nonneg_of_rank_two B hB
  rw [funext hs,discriminant_eq _ _ _ _ _ _ _ (height A hA m a b c d e f h)] at hN
  by_contra! hd
  exact (discriminant_neg b c d e f hb hb' hc he hf hd).not_ge hN

private theorem flip_crossed (a b c d e f : ℝ) (p : Fin 24) :
    gap ![a,b,c,d,e,f] (vertex 16 p) = gap ![a,b,d,c,e,f] p := by
  fin_cases p <;> simp [gap_vector,vertex,ContactOrbitData.vertexTable,Matrix.cons_val]

/-- Real rank-two matching scores impose both crossed bounds, independently of the unitary budget. -/
theorem crossed_caps (A : Mat) (hA : A.rank ≤ 2) (m a b c d e f : ℝ)
    (hb : 0 < b) (hb' : b < 1) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h : ∀ p, (products A p).re = score m ![a,b,c,d,e,f] p) : c < b+1/3 ∧ d < b+1/3 := by
  refine ⟨?_,right_cap A hA m a b c d e f hb hb' hc he hf h⟩
  let B := BudgetSymmetry.stabilizerMatrix 16 A
  have hB : B.rank ≤ 2 := (BudgetSymmetry.rank_stabilizerMatrix 16 A).trans_le hA
  apply right_cap B hB m a b d c e f hb hb' hd he hf
  intro p
  have hg := BudgetSymmetry.gap_stabilizer 16 A m p
  change m-(products B p).re = m-(products A (vertex 16 p)).re at hg
  rw [h] at hg
  change m-(products B p).re = m-(m-gap ![a,b,c,d,e,f] (vertex 16 p)) at hg
  rw [flip_crossed] at hg
  change (products B p).re = m-gap ![a,b,d,c,e,f] p
  linarith only [hg]

private theorem principal_product (U : Unitary4) (y : Fin 6 → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hc : (∑ i, y i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    y 0*y 1 < 1 := by
  have h := PrincipalSectionPositivity.unitary_slack_pos U axes 0 {1}
    (by decide +kernel) (by decide +kernel) (by decide) y hy hc
  simpa only [Finset.sum_singleton] using sub_pos.mp h

private theorem tuple (y : Fin 6 → ℝ) : ![y 0,y 1,y 2,y 3,y 4,y 5] = y := by
  funext i
  fin_cases i <;> rfl

private theorem factor_pos (U : Unitary4) (B : Mat) (hB : B.rank ≤ 2) (m : ℝ) (y : Fin 6 → ℝ)
    (hy : ∀ i, 0 < y i) (ho : y 1 ≤ y 0)
    (hc : (∑ i, y i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional)
    (h : ∀ p, (products B p).re = score m y p) : 0 < value y terms := by
  have hy' (i : Fin 6) : 0 ≤ y i := (hy i).le
  have hab := principal_product U y hy' hc
  rcases lt_or_ge (y 0) 1 with hlt | hone
  · exact TwoPrincipalCycleCharts.small_pos y hy' hlt (ho.trans_lt hlt)
  rcases le_or_gt (y 0) (1+y 4+y 5) with hband | hlarge
  · exact TwoPrincipalCycleCharts.band_pos y hy' hone hab hband
  have hb : y 1 < 1 := by nlinarith only [hab,mul_nonneg (sub_nonneg.mpr hone) (hy' 1)]
  have caps := crossed_caps B hB m _ _ _ _ _ _ (hy 1) hb (hy' 2) (hy' 3) (hy' 4) (hy' 5) (by rwa [tuple])
  rw [← tuple y]
  exact PairedCycles46Box.value_pos _ _ _ _ _ _ hlarge (hy' 1) (hy' 2) (hy' 3) (hy' 4) (hy' 5) hab
    (by linarith only [caps.1]) (by linarith only [caps.2])


private theorem ordered (U : Unitary4) (A : Mat) (m : ℝ) (y : Fin 6 → ℝ)
    (hA : A.rank ≤ 2) (hy : ∀ i, 0 < y i) (ho : y 1 ≤ y 0)
    (hc : (∑ i, y i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional)
    (h : ∀ p, (products A p).re = score m y p) (hz : value y terms = 0) : False :=
  (factor_pos U A hA m y hy ho hc h).ne' hz

private def exchange : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 2 4 * Equiv.swap 3 5

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
private theorem factor_exchange (y : Fin 6 → ℝ) : value (y ∘ exchange) terms = value y terms := by
  rw [GaleTwoPrincipalBudget.value_permuted]
  exact SectionExpression.value_eq_of_check 2 (.table (GaleTwoPrincipalBudget.permutedTerms exchange terms))
    (.table terms) (by decide +kernel) y

/-- Exclude a signed zero in the actual unitary budget using the six complementary rectangles. -/
theorem no_matching_of_zero (U : Unitary4) (A : Mat) (m : ℝ) (y : Fin 6 → ℝ)
    (hA : A.rank ≤ 2) (hy : ∀ i, 0 < y i)
    (hc : (∑ i, y i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional)
    (h : ∀ p, (products A p).re = score m y p) (hz : value y terms = 0) : False :=
  GaleTwoPrincipalBudget.either_order axes exchange (by decide +kernel) (by decide +kernel)
    (by decide +kernel) factor_exchange ordered U A m y hA hy hc h hz

/-- The cycle budget from its signed matching identity and the two paired caps. -/
theorem budgetOn_of_identity (hidentity : GaleNumeratorBudget.SectionIdentity axes (fun y => value y terms)) :
    BudgetOn support := by
  apply GaleNumeratorBudget.budgetOn_of_excluded axes support_eq.le hidentity
  intro U A m y hA _ hy hc h hz
  exact no_matching_of_zero U A m y hA
    (fun i => hy i (support_eq.symm ▸ Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)) hc h hz

/-- The canonical six-axis cycle chamber, with a checked signed matching identity. -/
theorem budgetOn : BudgetOn ({0,1,9,10,11,12} : Finset (Fin 13)) :=
  budgetOn_of_identity (GaleNumeratorSection.Six.Peeling.verified_identity 46)

end OMA.MDO4.PairedCycles46
