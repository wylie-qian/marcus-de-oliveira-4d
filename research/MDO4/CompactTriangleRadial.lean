import MDO4.TwoPrincipalTriangleRadial

/-! The fourth radial coefficient has two explicit nonnegative square corrections. -/
namespace OMA.MDO4.CompactTriangleRadial

open Matrix Polynomial
open LaurentSection (scalarProduct termBound)
open SectionExpression (Expr)
open SectionPolynomial (value)
open FiveChamberCertificate (constant coordinate constant_value coordinate_value)
open FiveChamberCoordinates (power power_value)
open TwoPrincipalTriangleCertificate (triangle terms moving part degree_bound)
open TwoPrincipalTriangleParameters (Parameters Coordinates input input_pos nonneg replaceV_zero triangle_rep
  triangle_scale_pos input_discriminant_neg)
open scoped BigOperators Polynomial

private def squares : Expr 6 :=
  let s := coordinate 0
  let y := coordinate 1
  let v := coordinate 2
  let f := coordinate 3
  let d := coordinate 4
  let g := coordinate 5
  let r := Expr.add (constant 1) s
  let multiplier := Expr.mul (power y 4) (.mul (power v 2) (power f 2))
  let first := Expr.mul v (.mul r (.mul (power (.add (constant 2) s) 2)
    (power (.add d (.neg (.mul r g))) 2)))
  let weight := Expr.add (constant 20) (.add (.mul (constant 60) s)
    (.add (.mul (constant 55) (power s 2)) (.mul (constant 10) (power s 3))))
  .mul multiplier (.add first (.mul weight (power (.add d (.neg g)) 2)))

private theorem squares_nonneg (z : Parameters) : 0 ≤ squares.value z.val := by
  have hs := nonneg z 0
  have hy := nonneg z 1
  have hv := nonneg z 2
  have hf := nonneg z 3
  norm_num [squares,Expr.value,constant_value,coordinate_value,power_value]
  positivity

private def exponents (j : Fin 5) : ℕ × ℕ × ℕ :=
  if j = 4 then (3,4,3) else if j = 3 then (4,5,3) else (4,6,3)

private def widths (j : Fin 5) : Fin 8 → ℕ :=
  ![(exponents j).1,0,(exponents j).2.1,(exponents j).2.2,0,0,0,0]

private def anchor (j : Fin 5) : Expr 6 := constant (if j = 0 then 1 else 0)

private def correction (j : Fin 5) : Expr 6 := if j = 4 then squares else constant 0

private def remainder (j : Fin 5) : Expr 6 :=
  .add (LaurentSection.cleared (triangle 0) (widths j) (part j.val))
    (.neg (.add (anchor j) (correction j)))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 40000000 in
private theorem bounded (j : Fin 5) : ∀ t ∈ part j.val, termBound (triangle 0) (widths j) t := by
  have h : (part j.val).all (fun t => decide (termBound (triangle 0) (widths j) t)) = true := by
    revert j
    decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using h

set_option maxRecDepth 95000 in
set_option maxHeartbeats 200000000 in
set_option Elab.async false in
private theorem signs (j : Fin 5) : SectionExpression.checkNonnegative 27 (remainder j) = true := by
  fin_cases j
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem coefficient_bound (z : Parameters) (j : Fin 5) :
    (anchor j).value z.val ≤ scalarProduct (triangle 0) z.val (widths j) * value (input z.val) (part j.val) := by
  have hrep := triangle_rep 0 z.val (nonneg z)
  rw [replaceV_zero] at hrep
  have hn := SectionExpression.nonneg_of_checkNonnegative 27 _ (signs j) z.val (nonneg z)
  simp only [remainder,Expr.value,LaurentSection.cleared_value _ _ _ _ _ hrep (bounded j)] at hn
  have hc : 0 ≤ (correction j).value z.val := by
    unfold correction
    split
    · exact squares_nonneg z
    · norm_num [constant_value]
  linarith only [hn,hc]

private theorem width_pos (z : Parameters) (j : Fin 5) :
    0 < scalarProduct (triangle 0) z.val (widths j) :=
  triangle_scale_pos 0 z.val (nonneg z) _ _ _

set_option maxRecDepth 16000 in
/-- The positive triangle branch has one simple positive radial root. -/
theorem shape (z : Parameters) : SignedRadialRoot.Shape (CrossedScalePolynomial.polynomial moving terms (input z.val)) 5 := by
  let p := CrossedScalePolynomial.polynomial moving terms (input z.val)
  have h₀ : 0 < p.coeff 0 := by
    dsimp only [p]
    rw [CrossedScalePolynomial.coeff_polynomial]
    have h := coefficient_bound z 0
    rw [show (anchor (0 : Fin 5)).value z.val = (1 : ℝ) by norm_num [anchor]] at h
    exact pos_of_mul_pos_right (zero_lt_one.trans_le h) (width_pos z 0).le
  have hlow (j : ℕ) (hj : j < 5) : 0 ≤ p.coeff j := by
    dsimp only [p]
    rw [CrossedScalePolynomial.coeff_polynomial]
    let k : Fin 5 := ⟨j,hj⟩
    have he : 0 ≤ (anchor k).value z.val := by by_cases hk : k=0 <;> simp [anchor,hk]
    exact nonneg_of_mul_nonneg_right (he.trans (coefficient_bound z k)) (width_pos z k)
  have h₅ : p.coeff 5 < 0 := by
    dsimp only [p]
    rw [CrossedScalePolynomial.coeff_polynomial,TwoPrincipalTriangleRadial.leading]
    have h3 := input_pos z 3
    have h4 := input_pos z 4
    have h5 := input_pos z 5
    exact mul_neg_of_pos_of_neg (by positivity) (input_discriminant_neg z)
  have hd : p.natDegree = 5 := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (CrossedScalePolynomial.natDegree_le moving terms _ 5 degree_bound) h₅.ne
  change SignedRadialRoot.Shape p 5
  refine ⟨h₀,by rw [hd]; decide,by rw [leadingCoeff,hd]; exact h₅,hlow,?_⟩
  intro j hj
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [hd])]

end OMA.MDO4.CompactTriangleRadial
