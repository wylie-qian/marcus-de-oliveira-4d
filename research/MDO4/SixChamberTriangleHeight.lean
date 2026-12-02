import MDO4.SixChamberTriangleDomain
import MDO4.HessianRadialFamily
import MDO4.SixSectionData
import MDO4.LaurentFastValue

/-! The height denominator stays nonzero at every matching root of section 63. -/
namespace OMA.MDO4.SixChamberTriangleHeight

open scoped Matrix BigOperators
open Matrix SpectralCubic
open BlockGapCoordinates (exceptionalInt ordinaryInt)
open SpectralMatching (basisIndex hessian sum14)
open HessianRadialFamily (gap)
open SixChamberTriangleDomain (merged)
open SectionExpression (Expr)
open SectionPolynomial (Term value)
open LaurentSection (Chart Represents scalarProduct cleared)
open FiveChamberCertificate (coordinate constant)

private abbrev axes := SixSectionData.axes 63
private abbrev terms := SixSectionData.terms 63

set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

private def basisRows : Matrix (Fin 7) (Fin 14) ℤ :=
  ![![2,1,1,1,0,1,0,0,0,0,1,0,0,0],
    ![1,1,0,0,0,1,1,0,0,0,0,0,0,0],
    ![1,1,1,1,1,0,0,0,0,0,0,0,0,0],
    ![1,1,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,1,1,0,0,0,0,0,0,1,1,0,0],
    ![0,1,0,1,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,1,0,0,1]]

private theorem basis_rows : ∀ i : Fin 14,
    exceptionalInt (basisIndex i) = basisRows 0 i ∧
      ∀ j : Fin 6, ordinaryInt (axes j) (basisIndex i) = basisRows j.succ i := by
  decide +kernel

private theorem gap_formula (a b c d e f : ℝ) :
    gap axes ![a,b,c,d,e,f] =
      ![2+a+b+c,1+a+b+c+e,1+b+d,1+b+d+e,b,1+a,a,0,0,0,1+d+f,d,0,f] := by
  funext i
  obtain ⟨he,ho⟩ := basis_rows i
  simp only [gap,he,ho,Fin.sum_univ_succ,Fin.sum_univ_zero,basisRows,
    Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
  fin_cases i <;> norm_num only [Matrix.cons_val_zero',Matrix.cons_val_succ',
    Int.cast_zero,Int.cast_one,Int.cast_ofNat,mul_one,mul_zero,zero_add,add_zero] <;> ring

private theorem quadratic_exact (a b c d e f : ℝ) :
    quadratic (gap axes ![a,b,c,d,e,f]) = 2*((1+d)*(1+f)+e*(1+d+f-a)) := by
  rw [gap_formula]
  simp [quadratic,polar,hessian,ones,Matrix.mulVec,dotProduct,sum14]
  ring

/-- The quadratic invariant in original section order. -/
theorem quadratic_formula (x : Fin 6 → ℝ) :
    quadratic (gap axes x) = 2*((1+x 3)*(1+x 5)+x 4*(1+x 3+x 5-x 0)) := by
  have h : (![x 0,x 1,x 2,x 3,x 4,x 5] : Fin 6 → ℝ) = x := by
    funext i
    fin_cases i <;> rfl
  simpa only [h] using quadratic_exact (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

local instance : Add (Expr 5) := ⟨Expr.add⟩
local instance : Mul (Expr 5) := ⟨Expr.mul⟩

@[simp] private theorem add_value {R : Type*} [CommRing R] (a b : Expr 5) (z : Fin 5 → R) :
    (a+b).value z = a.value z+b.value z := rfl

@[simp] private theorem mul_value {R : Type*} [CommRing R] (a b : Expr 5) (z : Fin 5 → R) :
    (a*b).value z = a.value z*b.value z := rfl

private def numeratorIndex (i : Fin 6) : Fin 8 := ⟨i.val, i.isLt.trans (by decide)⟩

private def denominatorIndex (i : Fin 6) : Option (Fin 8) :=
  if i = 0 then some 4 else if i = 1 then some 6 else if i = 2 then some 7 else none

private def chart : Chart 6 5 8 :=
  let b : Expr 5 := coordinate 0
  let c : Expr 5 := coordinate 1
  let d : Expr 5 := coordinate 2
  let e : Expr 5 := coordinate 3
  let f : Expr 5 := coordinate 4
  let one : Expr 5 := constant 1
  let h := (one+d)*(one+f)+e*(one+d+f)
  ⟨![h,b,c,d,e,f,one+b,one+c],
    fun i j => if j = numeratorIndex i then 1 else 0,
    fun i j => if some j = denominatorIndex i then 1 else 0⟩

private theorem factor_at (z : Fin 5 → ℝ) (k : Fin 8) :
    scalarProduct chart z (fun j => if j = k then 1 else 0) = (chart.factor k).value z := by
  unfold scalarProduct
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  rw [Finset.prod_eq_one]
  · simp
  · intro j hj
    simp [(Finset.mem_erase.mp hj).1]

private theorem numerator_at (z : Fin 5 → ℝ) (i : Fin 6) :
    scalarProduct chart z (chart.numerator i) = ((chart.factor (numeratorIndex i)).value z) :=
  factor_at z (numeratorIndex i)

private theorem denominator_at (z : Fin 5 → ℝ) (i : Fin 6) :
    scalarProduct chart z (chart.denominator i) =
      match denominatorIndex i with
      | some j => ((chart.factor j).value z)
      | none => 1 := by
  change scalarProduct chart z (fun j => if some j = denominatorIndex i then 1 else 0) = _
  cases denominatorIndex i with
  | none => simp [scalarProduct]
  | some k => simpa only [Option.some.injEq] using factor_at z k

private theorem chart_values (z : Fin 5 → ℝ) :
    (∀ i, scalarProduct chart z (chart.numerator i) =
      (![((1+z 2)*(1+z 4)+z 3*(1+z 2+z 4)),z 0,z 1,z 2,z 3,z 4] : Fin 6 → ℝ) i) ∧
    (∀ i, scalarProduct chart z (chart.denominator i) =
      (![z 3,1+z 0,1+z 1,1,1,1] : Fin 6 → ℝ) i) := by
  constructor
  · intro i
    rw [numerator_at]
    fin_cases i
    · change (((constant 1+coordinate 2)*(constant 1+coordinate 4)+
        coordinate 3*(constant 1+coordinate 2+coordinate 4) : Expr 5)).value z = _
      simp
    · exact FiveChamberCertificate.coordinate_value z 0
    · exact FiveChamberCertificate.coordinate_value z 1
    · exact FiveChamberCertificate.coordinate_value z 2
    · exact FiveChamberCertificate.coordinate_value z 3
    · exact FiveChamberCertificate.coordinate_value z 4
  · intro i
    rw [denominator_at]
    fin_cases i
    · exact FiveChamberCertificate.coordinate_value z 3
    · change (constant 1+coordinate 0 : Expr 5).value z = 1+z 0
      simp
    · change (constant 1+coordinate 1 : Expr 5).value z = 1+z 1
      simp
    · rfl
    · rfl
    · rfl

private def clearing : Fin 8 → ℕ := ![0,0,0,0,2,0,4,4]

private theorem cleared_terms (t : Term 6) (ht : t ∈ terms) :
    LaurentSection.termBound chart clearing t := by
  have h : terms.all (fun u => decide (LaurentSection.termBound chart clearing u)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h t ht)

private def residual : Expr 5 := .add (cleared chart clearing terms) (.neg (coordinate 3))

private def residualValue (z : Fin 5 → ℤ) : ℤ :=
  LaurentFastValue.evaluateWithCaps chart clearing terms ![2,4,4,2,5,2,4,4] z-z 3

private theorem residualValue_eq (z : Fin 5 → ℤ) : residualValue z = residual.value z := by
  simp [residualValue, residual, Expr.value, LaurentFastValue.evaluateWithCaps_eq, sub_eq_add_neg]

private theorem residual_checked : SectionExpression.checkNonnegativeAtWith (fun _ : Fin 5 => 4) 22
    residual residualValue = true := by
  decide +kernel

private theorem low_singletons_at_zero (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i)
    (hJ : 0 ≤ merged (x 0) (x 1) (x 2) (x 4))
    (hz : quadratic (gap axes x) = 0) : x 1+x 2 < 1 := by
  rw [quadratic_formula] at hz
  have hA : x 4 < x 0*x 4-1 := by
    nlinarith only [hz,hx 3,hx 5,mul_pos (hx 3) (hx 5),mul_pos (hx 4) (hx 3),mul_pos (hx 4) (hx 5)]
  by_contra! h
  have hu : 0 ≤ x 0*x 4-1 := (lt_trans (hx 4) hA).le
  have hle := mul_le_mul_of_nonneg_right h hu
  unfold merged at hJ
  nlinarith only [hle,hA,hJ]

/-- A zero-height point within the merged DCF bound makes the section strictly positive. -/
private theorem value_pos_at_quadratic_zero (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i)
    (hJ : 0 ≤ merged (x 0) (x 1) (x 2) (x 4)) (hk : quadratic (gap axes x) = 0) :
    0 < value x terms := by
  have hSum := low_singletons_at_zero x hx hJ hk
  have hb : x 1 < 1 := by linarith only [hSum,hx 2]
  have hc : x 2 < 1 := by linarith only [hSum,hx 1]
  let B := x 1/(1-x 1)
  let C := x 2/(1-x 2)
  let z : Fin 5 → ℝ := ![B,C,x 3,x 4,x 5]
  have hB : 0 < B := div_pos (hx 1) (sub_pos.mpr hb)
  have hC : 0 < C := div_pos (hx 2) (sub_pos.mpr hc)
  have he : 0 < x 4 := hx 4
  have hzP (i : Fin 5) : 0 < z i := by
    fin_cases i
    · exact hB
    · exact hC
    · exact hx 3
    · exact hx 4
    · exact hx 5
  have hAb : x 1*(1+B) = B := by
    dsimp only [B]
    field_simp [(sub_pos.mpr hb).ne']
    ring
  have hAc : x 2*(1+C) = C := by
    dsimp only [C]
    field_simp [(sub_pos.mpr hc).ne']
    ring
  have ha : x 0*x 4 = (1+x 3)*(1+x 5)+x 4*(1+x 3+x 5) := by
    rw [quadratic_formula] at hk
    linarith only [hk]
  obtain ⟨hn,hd⟩ := chart_values z
  have hRep : Represents chart x z := by
    constructor
    · intro i
      rw [hd]
      fin_cases i
      · exact he
      · exact add_pos zero_lt_one hB
      · exact add_pos zero_lt_one hC
      · exact zero_lt_one
      · exact zero_lt_one
      · exact zero_lt_one
    · intro i
      rw [hd,hn]
      fin_cases i
      · exact ha
      · exact hAb
      · exact hAc
      · exact mul_one _
      · exact mul_one _
      · exact mul_one _
  have h := SectionExpression.nonneg_of_checkNonnegativeAtWith _ _ _ _ residualValue_eq residual_checked z
    (fun i => (hzP i).le)
  simp only [residual,Expr.value,FiveChamberCertificate.coordinate_value] at h
  rw [LaurentSection.cleared_value chart clearing terms x z hRep cleared_terms,← sub_eq_add_neg,
    sub_nonneg] at h
  have hp : 0 < scalarProduct chart z clearing := by
    norm_num [chart, scalarProduct, clearing, Fin.prod_univ_succ, Matrix.cons_val_succ',
      Matrix.cons_val_zero', z]
    positivity
  exact pos_of_mul_pos_right ((hzP 3).trans_le h) hp.le

/-- Every real root with nonnegative merged constraint has nonzero height denominator. -/
theorem quadratic_ne_of_root (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i)
    (hJ : 0 ≤ merged (x 0) (x 1) (x 2) (x 4)) (hq : value x terms = 0) :
    SpectralCubic.quadratic (HessianRadialFamily.gap axes x) ≠ 0 := by
  intro hz
  exact (value_pos_at_quadratic_zero x hx hJ hz).ne' hq

end OMA.MDO4.SixChamberTriangleHeight
