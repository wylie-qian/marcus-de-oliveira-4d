import MDO4.CompactTriangleDCFCharts
import MDO4.TwoPrincipalTriangleRadial

/-! A three-chart certificate for the two-principal triangle's budget restriction. -/
namespace OMA.MDO4.CompactTriangleDCFSigns

open Matrix Polynomial
open CompactTriangleDCFCharts (Coordinates Parameters Domain chart denominators unitPoint)
open TwoPrincipalTriangleCertificate (lower terms part)
open SectionPolynomial (value Term)
open SectionExpression (Expr)
open LaurentSection (Represents scalarProduct)
open FiveChamberCoordinates (power power_value)
open scoped BigOperators Polynomial

private def slice (i : Fin 3) := CrossedScalePolynomial.slice {3} lower i.val

private def width (j i : Fin 3) : Fin 14 → ℕ :=
  ![fun _ => ![0,3,0,0,0,4,6,0,0,3,0,0,0,0],
    fun i => ![0,if i = 0 then 6 else 5,0,0,0,4,6,0,0,3,2,0,2,0],
    fun i => ![0,if i = 0 then 6 else 5,2,0,0,4,6,0,0,0,0,2,2,2]] j i

private structure Square where
  coefficient : ℕ
  common : Fin 5 → ℕ
  left : Fin 5 → ℕ
  right : Fin 5 → ℕ

private def repairs (j i : Fin 3) : List Square :=
  ![![[], [⟨1,![3,2,0,2,1],![1,1,0,0,0],0⟩],
     [⟨2,![3,3,0,0,0],![0,0,0,1,0],![0,0,0,0,1]⟩,
      ⟨1,![2,1,0,1,1],![1,1,0,0,0],0⟩]],
    ![[], [⟨1,![4,1,4,2,1],![1,1,0,0,0],0⟩,
            ⟨1,![2,1,5,2,1],![1,1,0,0,0],0⟩],
     [⟨2,![4,2,4,2,1],![1,1,0,0,0],0⟩,
      ⟨2,![4,2,4,1,1],![1,1,0,0,0],0⟩,
      ⟨2,![6,1,3,2,1],![1,1,0,0,0],0⟩,
      ⟨2,![8,1,2,2,1],![1,1,0,0,0],0⟩,
      ⟨1,![7,2,3,0,1],![0,0,0,1,0],0⟩,
      ⟨1,![4,1,4,2,1],![1,1,0,0,0],0⟩,
      ⟨1,![4,1,4,1,1],![1,1,0,0,0],0⟩,
      ⟨1,![10,1,1,2,1],![0,1,0,0,0],0⟩,
      ⟨1,![11,0,0,2,1],![0,2,1,0,0],0⟩]],
    ![[],[],[]]] j i

private def monomial (coef : ℤ) (p : Fin 5 → ℕ) : Expr 5 := .table [⟨coef,p⟩]

private def Square.expr (s : Square) : Expr 5 :=
  .mul (monomial s.coefficient s.common)
    (power (.add (monomial 1 s.left) (.neg (monomial 1 s.right))) 2)

private def anchor (j i : Fin 3) : Expr 5 :=
  if i = 0 then monomial 1 (if j = 0 then 0 else ![0,0,0,2,2]) else monomial 0 0

private def remainder (j i : Fin 3) : Expr 5 :=
  .add (LaurentSection.cleared (chart j) (width j i) (slice i))
    (.neg ((repairs j i).foldr (fun u r => .add u.expr r) (anchor j i)))

private theorem Square.expr_nonneg (s : Square) (z : Parameters) (hz : ∀ i, 0 ≤ z i) :
    0 ≤ s.expr.value z := by
  rw [Square.expr, Expr.value, power_value]
  exact mul_nonneg (by
    simp only [monomial,Expr.value,value,add_zero,Int.cast_natCast]
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hz i) _)) (sq_nonneg _)

private theorem repair_nonneg (l : List Square) (a : Expr 5) {z : Parameters} (hz : ∀ i, 0 ≤ z i) :
    a.value z ≤ (l.foldr (fun u r => .add u.expr r) a).value z := by
  induction l with
  | nil => exact le_refl _
  | cons u l ih =>
    simp only [List.foldr_cons,Expr.value]
    exact ih.trans (le_add_of_nonneg_left (u.expr_nonneg z hz))

private theorem anchor_nonneg {j : Fin 3} {z : Parameters} (hz : Domain j z) (i : Fin 3) :
    0 ≤ (anchor j i).value z := by
  have hd := hz.crossed_pos
  have hg := hz.other_crossed_pos
  fin_cases j <;> fin_cases i <;>
    norm_num [anchor,monomial,Expr.value,value,Fin.prod_univ_succ] <;> positivity

private theorem anchor_pos {j : Fin 3} {z : Parameters} (hz : Domain j z) :
    0 < (anchor j 0).value z := by
  have hd := hz.crossed_pos
  have hg := hz.other_crossed_pos
  fin_cases j <;>
    norm_num [anchor,monomial,Expr.value,value,Fin.prod_univ_succ] <;> positivity

set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
private theorem bounded (j i : Fin 3) : ∀ t ∈ slice i, LaurentSection.termBound (chart j) (width j i) t := by
  have h : (slice i).all (fun t => decide (LaurentSection.termBound (chart j) (width j i) t)) = true := by
    fin_cases j <;> fin_cases i <;> decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using h

private theorem width_used (j i : Fin 3) : ∀ a, width j i a ≠ 0 → ∃ k, a ∈ denominators j k := by
  revert j i
  decide +kernel

set_option maxRecDepth 95000 in
set_option maxHeartbeats 260000000 in
set_option Elab.async false in
private theorem signs (j i : Fin 3) : SectionExpression.checkNonnegative 34 (remainder j i) = true := by
  fin_cases j <;> fin_cases i
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem bound_of_representation (x : Coordinates) {j : Fin 3} {z : Parameters}
    (hz : Domain j z) (hrep : Represents (chart j) (unitPoint x) z) (i : Fin 3) :
    (anchor j i).value z ≤ scalarProduct (chart j) z (width j i) * value (unitPoint x) (slice i) := by
  have hn := SectionExpression.nonneg_of_checkNonnegative 34 _ (signs j i) z hz.nonneg
  simp only [remainder,Expr.value,LaurentSection.cleared_value _ _ _ _ _ hrep (bounded j i)] at hn
  exact (repair_nonneg (repairs j i) (anchor j i) hz.nonneg).trans (by linarith only [hn])

private theorem scale_unit (x : Coordinates) : CrossedScalePolynomial.scale {3} (unitPoint x) (x 3) = x := by
  funext i
  by_cases hi : i = 3
  · subst i
    simp [CrossedScalePolynomial.scale,unitPoint]
  · simp [CrossedScalePolynomial.scale,unitPoint,hi]

set_option maxRecDepth 65000 in
private theorem slice_degree : ∀ t ∈ lower, CrossedScalePolynomial.degree {3} t ≤ 2 := by
  have h : lower.all (fun t => decide (CrossedScalePolynomial.degree {3} t ≤ 2)) = true := by decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using h

/-- The terms below radial degree five have a strictly positive sum under the two budget caps. -/
theorem lower_pos (x : Coordinates) (hx : ∀ i, 0 < x i) (ho : x 1 ≤ x 0)
    (h : TwoPrincipalTriangleBudget.Caps x) : 0 < value x lower := by
  obtain ⟨j,z,hz,hrep⟩ := CompactTriangleDCFCharts.covers x hx ho h
  let p := CrossedScalePolynomial.polynomial {3} lower (unitPoint x)
  have hdeg : p.natDegree < 3 := (CrossedScalePolynomial.natDegree_le _ _ _ _ slice_degree).trans_lt (by decide)
  have hev : p.eval (x 3) = value x lower := by rw [CrossedScalePolynomial.eval_polynomial,scale_unit]
  have hi (i : Fin 3) : (anchor j i).value z ≤ scalarProduct (chart j) z (width j i) * p.coeff i.val := by
    rw [CrossedScalePolynomial.coeff_polynomial]
    exact bound_of_representation x hz hrep i
  have hS (i : Fin 3) := CompactTriangleDCFCharts.scale_pos hz (width j i) (width_used j i)
  have hp₀ : 0 < p.coeff 0 := pos_of_mul_pos_right ((anchor_pos hz).trans_le (hi 0)) (hS 0).le
  have hp (i : ℕ) (h : i < 3) : 0 ≤ p.coeff i := by
    let k : Fin 3 := ⟨i,h⟩
    exact nonneg_of_mul_nonneg_right ((anchor_nonneg hz k).trans (hi k)) (hS k)
  rw [← hev,Polynomial.eval_eq_sum_range' hdeg]
  refine Finset.sum_pos' (fun i h => mul_nonneg (hp i (Finset.mem_range.mp h)) (pow_nonneg (hx 3).le _))
    ⟨0,by decide,?_⟩
  simpa only [pow_zero,mul_one] using hp₀

/-- Every zero in the ordered strict-budget region has a nondegenerate triangle of square roots. -/
theorem discriminant_neg (x : Coordinates) (hx : ∀ i, 0 < x i) (ho : x 1 ≤ x 0)
    (h : TwoPrincipalTriangleBudget.Caps x) (hzero : value x terms = 0) :
    TwoPrincipalTriangleParameters.gapDiscriminant x < 0 := by
  have hl := lower_pos x hx ho h
  have hp : value x (part 5) < 0 := by
    linarith only [hzero,TwoPrincipalTriangleRadial.value_split x,hl]
  rw [TwoPrincipalTriangleRadial.leading] at hp
  have h₃ := hx 3
  have h₄ := hx 4
  have h₅ := hx 5
  exact neg_of_mul_neg_right hp (by positivity)

end OMA.MDO4.CompactTriangleDCFSigns
