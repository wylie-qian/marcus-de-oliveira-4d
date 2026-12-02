import MDO4.HessianRadialFamily
import MDO4.LaurentSection
import MDO4.SixSectionData

/-! The radial matching polynomial and its extrapolation coefficients for section 96. -/
namespace OMA.MDO4.SixRow96Radial

open scoped BigOperators Matrix Polynomial
open Polynomial
open CrossedScalePolynomial (degree scale slice)
open SectionPolynomial (Term value)
open SectionExpression (Expr)
open FiveChamberCertificate (constant coordinate sub)
open FiveChamberCoordinates (power)

abbrev axes : Fin 6 ↪ Fin 13 := SixSectionData.axes 96
abbrev terms : List (Term 6) := SixSectionData.terms 96

def moving : Finset (Fin 6) := {3,4,5}

def coefficients (k j : Fin 5) : ℤ :=
  (Nat.choose 5 (k.val+1) : ℤ) - (Nat.choose j.val (k.val+1) : ℤ)

def weight (k : Fin 5) (j : ℕ) : ℤ := if h : j < 5 then coefficients k ⟨j,h⟩ else 0

/-- The four-degree part of the difference between extrapolation and pure fifth power scaling. -/
def weighted (k : Fin 5) (l : List (Term 6)) : List (Term 6) :=
  l.map fun t => ⟨weight k (degree moving t)*t.coefficient,t.powers⟩

abbrev wTable (k : Fin 5) := weighted k terms

noncomputable def radial (x : Fin 6 → ℝ) : ℝ[X] := CrossedScalePolynomial.polynomial moving terms x

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem degree_bound : ∀ t ∈ terms, degree moving t ≤ 5 := by decide +kernel

theorem natDegree_le (x : Fin 6 → ℝ) : (radial x).natDegree ≤ 5 :=
  CrossedScalePolynomial.natDegree_le _ _ _ _ degree_bound

theorem eval_radial (x : Fin 6 → ℝ) (t : ℝ) : (radial x).eval t = value (scale moving x t) terms :=
  CrossedScalePolynomial.eval_polynomial _ _ _ _

theorem coeff_radial (x : Fin 6 → ℝ) (j : ℕ) : (radial x).coeff j = value x (slice moving terms j) :=
  CrossedScalePolynomial.coeff_polynomial _ _ _ _

private theorem value_weighted (x : Fin 6 → ℝ) (k : Fin 5) (l : List (Term 6)) :
    value x (weighted k l) = ∑ j : Fin 5, (coefficients k j : ℝ)*value x (slice moving l j.val) := by
  induction l with
  | nil => simp [weighted,value,slice]
  | cons t l ih =>
    let d := degree moving t
    let y := (t.coefficient : ℝ)*∏ i, x i^t.powers i
    have hs (j : Fin 5) : value x (slice moving (t::l) j.val) =
        (if d = j.val then y else 0)+value x (slice moving l j.val) := by
      by_cases h : d = j.val <;> simp [slice,← show d = degree moving t from rfl,h,y,value]
    simp_rw [hs,mul_add,Finset.sum_add_distrib,← ih]
    have he : (∑ j : Fin 5, (coefficients k j : ℝ)*(if d = j.val then y else 0)) = (weight k d : ℝ)*y := by
      by_cases hd : d < 5
      · let j₀ : Fin 5 := ⟨d,hd⟩
        rw [Finset.sum_eq_single j₀]
        · simp [weight,hd,j₀]
        · intro j _ hj
          have hn : d ≠ j.val := fun he => hj (Fin.ext he.symm)
          simp [hn]
        · simp
      · rw [Finset.sum_eq_zero]
        · simp [weight,hd]
        · intro j _
          have hn : d ≠ j.val := fun he => hd (he ▸ j.isLt)
          simp [hn]
    rw [he]
    simp [weighted,value,d,y,Int.cast_mul,mul_assoc]

theorem value_wTable (x : Fin 6 → ℝ) (k : Fin 5) :
    value x (wTable k) = ∑ j : Fin 5, (coefficients k j : ℝ)*(radial x).coeff j.val := by
  simp_rw [coeff_radial]
  exact value_weighted x k terms

private theorem eval_formula (x : Fin 6 → ℝ) (t : ℝ) :
    (radial x).eval t = (radial x).coeff 0+(radial x).coeff 1*t+(radial x).coeff 2*t^2+
      (radial x).coeff 3*t^3+(radial x).coeff 4*t^4+(radial x).coeff 5*t^5 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le x))]
  norm_num [Finset.sum_range_succ]

theorem derivative_one (x : Fin 6 → ℝ) :
    (radial x).derivative.eval 1 = 5*(radial x).eval 1-value x (wTable 0) := by
  rw [value_wTable,eval_formula]
  conv_lhs => rw [(radial x).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (natDegree_le x))]
  norm_num [Finset.sum_range_succ,Fin.sum_univ_five,coefficients,Nat.choose,derivative_add]
  ring

theorem leading_at_root (x : Fin 6 → ℝ) (hz : (radial x).eval 1 = 0) :
    (radial x).coeff 5 = -value x (wTable 4) := by
  rw [eval_formula] at hz
  rw [value_wTable]
  norm_num [Fin.sum_univ_five,coefficients,Nat.choose] at hz ⊢
  linarith only [hz]

/-- Exact extrapolation from scale one along the same crossing ray. -/
theorem extrapolate (x : Fin 6 → ℝ) (u : ℝ) :
    (1+u)^5*(radial x).eval 1-(radial x).eval (1+u) =
      ∑ k : Fin 5, u^(k.val+1)*value x (wTable k) := by
  simp_rw [value_wTable,eval_formula]
  norm_num [Fin.sum_univ_five,coefficients,Nat.choose]
  ring

theorem scale_iterated {R : Type*} [CommRing R] (x : Fin 6 → R) (t u : R) :
    scale moving (scale moving x t) u = scale moving x (u*t) := by
  funext i
  by_cases hi : i ∈ moving <;> simp [scale,hi,mul_assoc]

private theorem extrapolate_pos (x : Fin 6 → ℝ) (h : ∀ k, 0 < value x (wTable k)) {u : ℝ} (hu : 0 < u) :
    0 < (1+u)^5*(radial x).eval 1-(radial x).eval (1+u) := by
  rw [extrapolate]
  exact Finset.sum_pos (fun k _ => mul_pos (pow_pos hu _) (h k)) Finset.univ_nonempty

/-- At an admissible zero the derivative is negative and the root separates the two ray signs. -/
theorem simple_unique (x : Fin 6 → ℝ) (hz : (radial x).eval 1 = 0)
    (hs : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ k, 0 < value (scale moving x t) (wTable k)) :
    (radial x).derivative.eval 1 < 0 ∧
    (∀ t : ℝ, 0 < t → t < 1 → 0 < (radial x).eval t) ∧
    (∀ t : ℝ, 1 < t → (radial x).eval t < 0) := by
  have h₁ : ∀ k, 0 < value x (wTable k) := by simpa [CrossedScalePolynomial.scale_one] using hs 1 zero_lt_one le_rfl
  refine ⟨?_,?_,?_⟩
  · rw [derivative_one,hz]
    linarith only [h₁ 0]
  · intro t ht ht₁
    have hst : 0 < 1/t-1 := sub_pos.mpr ((one_lt_div ht).2 ht₁)
    have h := extrapolate_pos _ (hs t ht ht₁.le) hst
    have he (u : ℝ) : (radial (scale moving x t)).eval u = (radial x).eval (u*t) := by
      rw [eval_radial,eval_radial,scale_iterated]
    rw [show 1+(1/t-1) = 1/t by ring, he 1, he (1/t), one_mul, one_div_mul_cancel ht.ne', hz, sub_zero] at h
    exact (mul_pos_iff_of_pos_left (pow_pos (one_div_pos.mpr ht) _)).mp h
  · intro t ht
    have h := extrapolate_pos x h₁ (sub_pos.mpr ht)
    rw [show 1+(t-1) = t by ring,hz,mul_zero,zero_sub] at h
    exact neg_pos.mp h

def chi (x : Fin 6 → ℝ) : ℝ := x 0^2+x 1^2+x 2^2-2*(x 0*x 1+x 0*x 2+x 1*x 2)

def crossedMass (x : Fin 6 → ℝ) : ℝ := x 3*x 4*x 5*(x 3*x 4+x 3*x 5+x 4*x 5)

private def chiExpr : Expr 6 :=
  let a := coordinate 0
  let b := coordinate 1
  let c := coordinate 2
  sub (.add (.add (power a 2) (power b 2)) (power c 2))
    (.mul (constant 2) (.add (.add (.mul a b) (.mul a c)) (.mul b c)))

private def massExpr : Expr 6 :=
  let d := coordinate 3
  let e := coordinate 4
  let f := coordinate 5
  .mul (.mul (.mul d e) f) (.add (.add (.mul d e) (.mul d f)) (.mul e f))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem coeff_five (x : Fin 6 → ℝ) : (radial x).coeff 5 = crossedMass x*chi x := by
  rw [coeff_radial]
  have h := SectionExpression.value_eq_of_checkMixedSlices ![2,2,2,2,2,2] 12
    (.table (slice moving terms 5)) (.mul massExpr chiExpr) (by decide +kernel) x
  simpa [massExpr,chiExpr,Expr.value,crossedMass,chi,FiveChamberCoordinates.power_value] using h

private def constantExpr : Expr 6 := power (.mul (.mul (.add (constant 1) (coordinate 0))
  (.add (constant 1) (coordinate 1))) (.add (constant 1) (coordinate 2))) 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem coeff_zero (x : Fin 6 → ℝ) : (radial x).coeff 0 = ((1+x 0)*(1+x 1)*(1+x 2))^3 := by
  rw [coeff_radial]
  have h := SectionExpression.value_eq_of_checkMixedSlices ![3,3,3,0,0,0] 14
    (.table (slice moving terms 0)) constantExpr (by decide +kernel) x
  simpa [constantExpr,Expr.value,FiveChamberCoordinates.power_value] using h

end OMA.MDO4.SixRow96Radial
