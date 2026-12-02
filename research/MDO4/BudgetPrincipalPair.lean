import MDO4.OrdinaryPairBudget
import MDO4.CanonicalMatrixBudget
import MDO4.MatchingDetCertificate

/-! The actual unitary budget test for supports on two principal blocks. -/

namespace OMA.MDO4.BudgetPrincipalPair

open scoped BigOperators Matrix
open Matrix SpectralMatching SpectralCubic
open BlockGapCoordinates (exceptional ordinaryInt ordinaryCost expectation ordinaryCost_nonneg)
open MatchingDetCertificate (map_hessian referenceGap)
open SevenContactTarget (positiveSupport)
open BudgetSymmetry (BudgetOn budgetOn_map_iff)

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private abbrev IntMat := Matrix (Fin 14) (Fin 14) ℤ
private abbrev RealMat := Matrix (Fin 14) (Fin 14) ℝ
private abbrev SmallMat := Matrix (Fin 7) (Fin 7) ℝ

private def principalBasis {R : Type*} [Ring R] (j : Fin 13) (i : Fin 14) : R :=
  ordinaryInt j (basisIndex i)

/-- The two-principal gap in the fourteen matching coordinates. -/
def gap (x y : ℝ) : Fin 14 → ℝ :=
  referenceGap + x • principalBasis 0 + y • principalBasis 1

private theorem gap_entries (x y : ℝ) :
    gap x y = ![2+x+y, 1+x, 1, 1, 0, 1+x, x, 0, 0, 0, 1, 0, y, 0] := by
  have tables : ∀ i : Fin 14,
      BlockGapCoordinates.exceptionalInt (basisIndex i) =
        (![2,1,1,1,0,1,0,0,0,0,1,0,0,0] : Fin 14 → ℤ) i ∧
      ordinaryInt 0 (basisIndex i) = (![1,1,0,0,0,1,1,0,0,0,0,0,0,0] : Fin 14 → ℤ) i ∧
      ordinaryInt 1 (basisIndex i) = (![1,0,0,0,0,0,0,0,0,0,0,0,1,0] : Fin 14 → ℤ) i := by
    decide +kernel
  funext i
  obtain ⟨h₀, h₁, h₂⟩ := tables i
  simp only [gap, referenceGap, principalBasis, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h₀, h₁, h₂]
  fin_cases i <;> norm_num

/-- The quadratic invariant for the two-principal slice. -/
theorem quadratic_gap (x y : ℝ) : quadratic (gap x y) = 2 * (1 + x*y) := by
  simp [gap_entries, quadratic, polar, hessian, ones, mulVec, dotProduct, sum14]
  ring

/-- The cubic invariant is constant on this slice. -/
theorem cubic_gap (x y : ℝ) : cubic (gap x y) = 6 := by
  simp [gap_entries, cubic, polar, hessian, mulVec, dotProduct, sum14]
  ring

/-- The height-eliminated Hessian after multiplication by the nonzero quadratic factor. -/
def cleared (x y : ℝ) : RealMat :=
  hessian ones - (1+x*y) • hessian (gap x y)

private def leftInt : IntMat := !![0, 0, 0, 0, 0, -2, 0, 0, 0, 0, -2, 0, 0, 0;
    0, 0, 0, 1, -1, 0, 0, 1, 1, -1, -1, 1, 0, -1;
    0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, -2, 0, -2, -1, 0, -1, 1, -1, -1, 0, -1, -1, -1;
    0, 0, 0, -1, 1, 0, 0, 1, -1, 1, -1, -1, 0, -1;
    1, 2, 0, 0, 3, 0, 1, -1, -1, 1, 0, 1, 1, 1;
    0, 0, 0, 1, 1, 0, 0, -1, -1, 1, 1, 1, 2, 1;
    1, 2, 0, 1, 0, 2, 1, 0, 0, 0, 1, 0, 1, 0;
    0, 0, 0, 1, -1, 0, 0, -1, 1, -1, 1, -1, 0, 1;
    -2, -2, 0, 0, -2, -2, -2, -2, 0, -2, 0, -2, -2, 0;
    1, 0, 0, -1, 0, 0, 1, 0, 0, 0, -1, 0, -1, 0;
    0, 0, 0, -2, 0, 0, 0, 0, 0, -2, -2, -2, -4, 0;
    0, 0, -2, -2, 0, 0, 0, 0, -2, 0, -2, 0, 0, -2;
    1, 0, 0, -1, 0, 0, -1, 0, -2, 0, -1, 0, 1, -2]

private def rightInt : IntMat := !![1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]

private def shiftInt : IntMat := !![0, 0, 0, 0, 0, 0, 0, -2, 2, -2, 0, 0, -2, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0;
    0, 0, 0, 0, 0, 0, 0, -2, 2, -2, 0, 0, -2, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 4, -2, 2, 2, 0, 2, -2;
    0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 3, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0;
    0, 0, 0, 0, 0, 0, 0, -2, 2, -2, 0, 0, -2, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -2, 0;
    0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 2, 0, -2, 0]

private def firstInt : IntMat := !![0, 0, 0, 0, 0, 2, -2, -2, 2, 0, -2, 0, 0, 2;
    0, 0, 0, 0, 0, 2, -2, 0, 0, 1, 0, -1, 0, 0;
    0, 0, 0, 0, 0, -2, 2, -2, 2, -2, -2, 2, 0, 2;
    0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -2, 2, -1, -2, 1, 0, 0;
    0, 0, 0, 0, 0, -2, 2, -1, 2, -2, -1, 2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 3, -2, 1, 3, -1, 0, -2;
    0, 0, 0, 0, 0, 0, 0, 2, -2, 1, 2, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 2, -4, 2, 2, -2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -3, 2, -1, -3, 1, 0, 2;
    0, 0, 0, 0, 0, 0, 0, 0, -4, 2, 0, -2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -4, 4, -2, -4, 2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -1, 2, -1, -1, 1, 0, 0]

private def secondInt : IntMat := !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, -2, 1, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 1, 0, 0;
    0, 0, 0, 0, 0, 0, -2, -1, 2, -1, -2, 0, 0, 1;
    0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 1, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 2, -4, 2, 4, -2, 0, -2;
    0, 0, 0, 0, 0, 0, 0, -1, 2, -1, -2, 1, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, -2, 1, 0, 1, 0, -1]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem coefficient_products :
    leftInt * hessian ((ones : Fin 14 → ℤ) - referenceGap) * rightInt = diagonal (fun _ => 2) ∧
    leftInt * hessian (ones : Fin 14 → ℤ) * rightInt = shiftInt ∧
    leftInt * hessian (principalBasis 0 : Fin 14 → ℤ) * rightInt = firstInt ∧
    leftInt * hessian (principalBasis 1 : Fin 14 → ℤ) * rightInt = secondInt := by
  decide +kernel

private def realMatrix (D : IntMat) : RealMat :=
  D.map (Int.castRingHom ℝ)

private theorem real_product (g : Fin 14 → ℤ) (D : IntMat)
    (h : leftInt * hessian g * rightInt = D) :
    realMatrix leftInt * hessian (fun i => (g i : ℝ)) * realMatrix rightInt = realMatrix D := by
  change realMatrix leftInt * hessian ((Int.castRingHom ℝ) ∘ g) * realMatrix rightInt = realMatrix D
  simpa only [realMatrix, Matrix.map_mul, map_hessian]
    using congrArg realMatrix h

private theorem hessian_sub (u v : Fin 14 → ℝ) : hessian (u-v) = hessian u - hessian v := by
  rw [sub_eq_add_neg, hessian_add, ← neg_one_smul ℝ v, hessian_smul, neg_one_smul, sub_eq_add_neg]

private def transformed (x y : ℝ) : RealMat :=
  let k := 1 + x*y
  (2*k) • (1 : RealMat) + (1-k) • realMatrix shiftInt -
    (k*x) • realMatrix firstInt - (k*y) • realMatrix secondInt

private theorem transform_identity (x y : ℝ) :
    realMatrix leftInt * cleared x y * realMatrix rightInt = transformed x y := by
  obtain ⟨hbase, hshift, hfirst, hsecond⟩ := coefficient_products
  have h0 :
      realMatrix leftInt * hessian ((ones : Fin 14 → ℝ) - referenceGap) * realMatrix rightInt =
        (2 : ℝ) • 1 := by
    let e : Fin 14 → ℤ := ones - referenceGap
    have h := real_product e _ hbase
    have he : (fun i => (e i : ℝ)) = (ones : Fin 14 → ℝ) - referenceGap := by
      funext i
      simp [e, ones, referenceGap, Pi.sub_apply]
    rw [he] at h
    simpa [realMatrix, Matrix.smul_one_eq_diagonal] using h
  have hJ : realMatrix leftInt * hessian (ones : Fin 14 → ℝ) * realMatrix rightInt =
      realMatrix shiftInt := by
    change realMatrix leftInt * hessian (fun _ : Fin 14 => (1 : ℝ)) * realMatrix rightInt = _
    simpa [ones] using real_product _ _ hshift
  have hT0 : realMatrix leftInt * hessian (principalBasis 0 : Fin 14 → ℝ) * realMatrix rightInt =
      realMatrix firstInt := by
    change realMatrix leftInt * hessian (fun i => (ordinaryInt 0 (basisIndex i) : ℝ)) * realMatrix rightInt = _
    simpa [principalBasis] using real_product _ _ hfirst
  have hT1 : realMatrix leftInt * hessian (principalBasis 1 : Fin 14 → ℝ) * realMatrix rightInt =
      realMatrix secondInt := by
    change realMatrix leftInt * hessian (fun i => (ordinaryInt 1 (basisIndex i) : ℝ)) * realMatrix rightInt = _
    simpa [principalBasis] using real_product _ _ hsecond
  let k := 1 + x*y
  have he : cleared x y = k • hessian ((ones : Fin 14 → ℝ) - referenceGap) +
    (1-k) • hessian ones - (k*x) • hessian (principalBasis 0) -
    (k*y) • hessian (principalBasis 1) := by
    change hessian ones - k • hessian (gap x y) = _
    rw [gap, hessian_add, hessian_add, hessian_smul, hessian_smul, hessian_sub]
    module
  rw [he]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, h0, hJ, hT0, hT1, smul_smul, transformed]
  dsimp only [k]
  module

private def upper (x y : ℝ) : SmallMat :=
  let k := 1+x*y
  !![2*k, 0, 0, 0, 0, -2*x*k, 2*x*k;
    0, 2*k, 0, 0, 0, -2*x*k, 2*(x-y)*k;
    0, 0, 2*k, 0, 0, 2*x*k, -2*x*k;
    0, 0, 0, 2*k, 0, 0, 0;
    0, 0, 0, 0, 2*k, 0, 0;
    0, 0, 0, 0, 0, 2*(x+1)*k, -2*(x-y)*k;
    0, 0, 0, 0, 0, 0, 2*(y+1)*k]

private def core (x y : ℝ) : SmallMat := !![-3*x^2*y + x*y^2 - 2*x*y - 3*x + y + 2, 2*(x^2*y - x*y^2 + x*y + x - y), -x^2*y + x*y^2 - 2*x*y - x + y, -x*(3*x*y + 2*y + 3), (x - y)*(x*y + 1), -2*x*y, 2*x^2*y - x*y^2 + 2*x*y + 2*x - y;
    -2*x*(x*y + 1), 2*(x^2*y + x + 1), -x*(x*y + y + 1), -2*(x + y)*(x*y + 1), (x + y)*(x*y + 1), -3*x*y, 0;
    -2*(x + y)*(x*y + 1), 4*(x + y)*(x*y + 1), -2*(x^2*y + x*y^2 + x + y - 1), -2*(x + 2*y)*(x*y + 1), 2*(x + y)*(x*y + 1), -2*x*y, 2*y*(x*y + 1);
    3*x^2*y + x*y^2 + 2*x*y + 3*x + y, -2*(x^2*y + x*y^2 + x*y + x + y), x^2*y + x*y^2 + 2*x*y + x + y, (x*y + 1)*(3*x + 2*y + 2), -(x + y)*(x*y + 1), 2*x*y, -2*x^2*y - x*y^2 - 2*x*y - 2*x - y;
    0, 4*x*(x*y + 1), -2*x*(x*y - y + 1), 0, 2*(x + 1)*(x*y + 1), 2*x*y, 0;
    4*x*(x*y + 1), -4*x*(x*y + 1), 2*x*(x*y + y + 1), 4*(x + y)*(x*y + 1), -2*(x + y)*(x*y + 1), 2*(2*x*y + 1), 0;
    x^2*y - x*y^2 - 2*x*y + x - y, -2*(x^2*y - x*y^2 - x*y + x - y), (x - y)*(x*y + 1), x*(x*y - 2*y + 1), -(x + y)*(x*y + 1), 2*x*y, (y + 2)*(x*y + 1)]

private def inverseRow0 {R : Type*} [CommRing R] (x y : R) : Fin 7 → R :=
  ![
    (x*y + 1)*(x^5*y^3 + x^5*y^2 + 2*x^4*y^4 + 3*x^4*y^3 + 2*x^4*y^2 + x^4*y + x^3*y^5 + 3*x^3*y^4 +
      4*x^3*y^3 + 2*x^3*y^2 - x^3*y + x^2*y^5 + 2*x^2*y^4 + 4*x^2*y^3 - 5*x^2*y - 3*x^2 + x*y^4 +
      x*y^3 + x*y^2 - 4*x*y - 5*x + y^2 - y - 2),
    -2*(x*y + 1)*(x^4*y^4 + x^4*y^3 + x^3*y^5 + 2*x^3*y^4 + 2*x^3*y^3 + x^3*y^2 - x^3*y + x^2*y^5 +
      2*x^2*y^4 + 3*x^2*y^3 + 2*x^2*y^2 - x^2 + x*y^4 + x*y^3 + 3*x*y^2 + 2*x*y - x + y^2 + y),
    x^5*y^5 + x^5*y^4 + x^4*y^6 + 2*x^4*y^5 + 3*x^4*y^4 + 2*x^4*y^3 - 2*x^4*y^2 + x^3*y^6 +
      3*x^3*y^5 + 7*x^3*y^4 + 6*x^3*y^3 - 3*x^3*y + 2*x^2*y^5 + 4*x^2*y^4 + 9*x^2*y^3 + 4*x^2*y^2 -
      3*x^2*y - x^2 + x*y^4 + 3*x*y^3 + 4*x*y^2 + x*y - x + y^2 + y,
    x*(x*y + 1)*(x^4*y^3 + x^4*y^2 + x^3*y^4 + 2*x^3*y^3 + 2*x^3*y^2 + x^3*y + x^2*y^4 + 2*x^2*y^3 +
      x^2*y^2 - x^2*y + 3*x*y^3 + x*y^2 - 3*x*y - 3*x + 2*y^2 - y - 3),
    (x*y + 1)*(x^3*y - 2*x^2*y^3 - 2*x^2*y^2 + x^2 - x*y^3 - 4*x*y^2 - 2*x*y + x - y^2 - y),
    -x*y*(x^3*y^2 + x^3*y - x^2*y^3 + 3*x^2*y + x^2 - x*y^3 - x*y^2 + 3*x*y + 3*x - y^2 + y + 2),
    -(x*y + 1)*(x^4*y^4 + x^4*y^3 + x^3*y^5 + 2*x^3*y^4 + 2*x^3*y^3 - x^3*y^2 - 2*x^3*y + x^2*y^5 +
      2*x^2*y^4 + 3*x^2*y^3 + x^2*y^2 - 2*x^2*y - 2*x^2 + x*y^4 + x*y^3 + 3*x*y^2 + x*y - 2*x + y^2
      + y)]

private def inverseRow1 {R : Type*} [CommRing R] (x y : R) : Fin 7 → R :=
  ![
    -(x*y - 1)*(x*y + 1)*(2*x^2*y^2 - x^2*y - x^2 + x*y^2 + 2*x*y - 2*x + y^2),
    2*(x*y - 1)*(x*y + 1)*(3*x^2*y^2 + x^2*y + 2*x*y^2 + 5*x*y + y^2 + y + 1),
    -(x*y - 1)*(3*x^3*y^3 - x^3*y^2 + 3*x^2*y^2 - 3*x^2*y + x*y^3 - x*y^2 + x*y - x + y^2),
    -(x*y - 1)*(x*y + 1)*(x*y - x - y)*(2*x*y + x + 2),
    (x*y - 1)*(x*y + 1)*(2*x^2*y^2 + 2*x*y - x - y),
    x*y*(x*y - 1)*(x^2*y^2 + x^2*y + x*y^2 + 5*x*y + 2*x + 2*y + 3),
    y*(x*y - 1)*(x*y + 1)*(2*x^2*y + 2*x^2 + x*y + 3*x + y)]

private def inverseRow2 {R : Type*} [CommRing R] (x y : R) : Fin 7 → R :=
  ![
    -2*(x*y + 1)*(2*x^3*y^3 - x^3*y + 2*x^2*y^3 + 2*x^2*y^2 + x*y^3 + 2*x*y^2 + x + y),
    4*(x*y + 1)*(3*x^3*y^3 + 2*x^3*y^2 + 3*x^2*y^3 + 5*x^2*y^2 + 2*x^2*y + x*y^3 + 3*x*y^2 + x*y + x
      + y),
    -2*(3*x^4*y^4 + x^4*y^3 + 2*x^3*y^4 + 5*x^3*y^3 + 3*x^3*y^2 + x^2*y^4 + 5*x^2*y^3 + 6*x^2*y^2 +
      5*x^2*y + x*y^3 + 6*x*y^2 + 4*x*y + 2*x + 2*y + 1),
    -2*(x*y + 1)*(2*x^3*y^3 - x^3*y + x^2*y^2 + 2*x*y^2 + x + 2*y),
    2*(x*y + 1)*(2*x^3*y^3 + x^3*y^2 + x^2*y^3 + 2*x^2*y^2 + x^2*y + x*y^2 + x + y),
    2*x*y*(x^3*y^3 + x^3*y^2 + x^2*y^3 + 4*x^2*y^2 + 2*x^2*y + 2*x*y^2 + x*y - 1),
    2*y*(x*y + 1)*(2*x^3*y^2 + 2*x^3*y + 2*x^2*y^2 + 3*x^2*y + x*y^2 + 2*x*y + 1)]

private def inverseRow3 {R : Type*} [CommRing R] (x y : R) : Fin 7 → R :=
  ![
    -(x*y + 1)*(x^5*y^3 + x^5*y^2 + x^4*y^4 + 2*x^4*y^3 + 2*x^4*y^2 + x^4*y + x^3*y^4 + 2*x^3*y^3 +
      x^3*y^2 - x^3*y - 3*x^2*y - 3*x^2 - x*y^3 - x*y^2 - x*y - 3*x - y),
    2*(x*y + 1)*(x^4*y^4 + x^4*y^3 + x^3*y^4 + 2*x^3*y^3 + x^3*y^2 - x^3*y + x^2*y^2 - x^2 - x*y^3 -
      x*y^2 + x*y - x - y),
    -x^5*y^5 - x^5*y^4 - x^4*y^5 - 3*x^4*y^4 - 2*x^4*y^3 + 2*x^4*y^2 - x^3*y^4 - 4*x^3*y^3 + 3*x^3*y
      + x^2*y^4 + x^2*y^3 - x^2*y^2 + 3*x^2*y + x^2 + x*y^3 + 3*x*y^2 + x + y,
    -(x*y + 1)*(x^5*y^3 + x^5*y^2 + x^4*y^3 + 2*x^4*y^2 + x^4*y - x^3*y + x^2*y^2 - x^2*y - 3*x^2 +
      2*x*y - x + 2),
    -(x*y + 1)*(x^3*y - x^2*y^2 + x^2 - x*y + x + y),
    x*y*(x^3*y^2 + x^3*y + x^2*y^2 + 3*x^2*y + x^2 + 4*x*y + 3*x + y + 2),
    (x*y + 1)*(x^4*y^4 + x^4*y^3 + x^3*y^4 + 2*x^3*y^3 - x^3*y^2 - 2*x^3*y - x^2*y^2 - 2*x^2*y -
      2*x^2 - x*y^3 - x*y^2 - x*y - 2*x - y)]

private def inverseRow4 {R : Type*} [CommRing R] (x y : R) : Fin 7 → R :=
  ![
    -2*x*(x*y + 1)*(x^2*y^2 - x*y^3 + x*y^2 + 2*x*y - x - y^3 + y),
    4*x*(x*y + 1)*(x^2*y^2 - x*y^3 + x*y^2 + 3*x*y - y^3 + 2*y + 1),
    -2*x*(2*x^3*y^3 - x^2*y^4 + 2*x^2*y^3 + 5*x^2*y^2 - x*y^4 - x*y^3 + 2*x*y^2 + 3*x*y - y^3 - y^2
      + y + 1),
    -2*x^2*(x*y + 1)*(x*y^2 + y^2 + 2*y - 1),
    2*(x*y + 1)*(x^3*y^2 + x^2*y^2 + 2*x^2*y - y - 1),
    2*x*y*(x^2*y + 2*x*y + 2*x + y + 1),
    -2*x*y*(x*y + 1)*(x*y^2 - 2*x + y^2 - 1)]

private def inverseRow5 {R : Type*} [CommRing R] (x y : R) : Fin 7 → R :=
  ![
    -2*(x*y + 1)*(2*x^2*y^2 - x^2*y - x^2 + x*y^2 + 2*x*y - 2*x + y^2),
    -4*(x*y + 1)*(x^3*y^3 + x^3*y^2 + x^2*y^3 + x^2*y - 2*x*y + x - y^2),
    -2*(3*x^3*y^3 - x^3*y^2 + 3*x^2*y^2 - 3*x^2*y + x*y^3 - x*y^2 + x*y - x + y^2),
    -2*(x*y + 1)*(x*y - x - y)*(2*x*y + x + 2),
    2*(x*y + 1)*(2*x^2*y^2 + 2*x*y - x - y),
    -2*(x^4*y^4 + x^4*y^3 + x^3*y^4 + 3*x^3*y^3 + 2*x^3*y^2 + 2*x^2*y^3 + x^2*y^2 + x^2*y + x*y^2 +
      x*y + x + y + 1),
    2*y*(x*y + 1)*(2*x^2*y + 2*x^2 + x*y + 3*x + y)]

private def inverseRow6 {R : Type*} [CommRing R] (x y : R) : Fin 7 → R :=
  ![
    (x*y + 1)*(x^4*y^4 + x^4*y^3 + x^3*y^5 + 2*x^3*y^4 + 2*x^3*y^3 - x^3*y + x^2*y^5 + 2*x^2*y^4 +
      x^2*y^3 - 2*x^2*y^2 - x^2*y + x*y^4 + x*y^3 - 3*x*y^2 - 3*x*y + x - y^2 - y),
    -2*(x*y + 1)*(x^3*y^5 + x^3*y^4 + x^2*y^5 + 2*x^2*y^4 - 2*x^2*y^2 + x*y^4 + x*y^3 - 3*x*y^2 -
      3*x*y + x - y^2 - y),
    x^4*y^6 + x^4*y^5 + x^3*y^6 + 3*x^3*y^5 + x^3*y^4 - 3*x^3*y^3 + 2*x^2*y^5 + 4*x^2*y^4 -
      2*x^2*y^3 - 4*x^2*y^2 + 2*x^2*y + x*y^4 + x*y^3 - 2*x*y^2 - 2*x*y + x - y^2 - y,
    x*(x*y + 1)*(x^3*y^4 + x^3*y^3 + x^2*y^4 + 2*x^2*y^3 - x^2*y - x*y^3 - 3*x*y^2 - x*y - 2*y^2 -
      3*y + 1),
    (x*y + 1)*(x^2*y^2 - x*y^3 + x*y - x - y^2 - y),
    x*y*(x^2*y^3 + x^2*y^2 + x*y^3 + 3*x*y^2 + 4*x*y + x + y^2 + 3*y + 2),
    -(x*y + 1)*(x^3*y^5 + x^3*y^4 + x^2*y^5 + 2*x^2*y^4 - x^2*y^2 + x*y^4 + x*y^3 - x*y^2 + 2*x -
      y^2 + y + 2)]

private def numerator (x y : ℝ) : SmallMat :=
  Matrix.of ![inverseRow0 x y, inverseRow1 x y, inverseRow2 x y, inverseRow3 x y,
    inverseRow4 x y, inverseRow5 x y, inverseRow6 x y]

private def denominator (x y : ℝ) : ℝ :=
  4*(x+1)*(y+1)*(x*y-1)*(1+x*y)^3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
private theorem core_inverse (x y : ℝ) :
    core x y * numerator x y = denominator x y • (1 : SmallMat) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [core, numerator, denominator, inverseRow0, inverseRow1, inverseRow2, inverseRow3,
    inverseRow4, inverseRow5, inverseRow6] <;> ring

private abbrev split : Fin 7 ⊕ Fin 7 ≃ Fin 14 := finSumFinEquiv

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem transformed_blocks (x y : ℝ) :
    (transformed x y).submatrix split split =
      fromBlocks (upper x y)
        ((transformed x y).submatrix (fun i => split (.inl i)) (fun i => split (.inr i)))
        (0 : SmallMat) (core x y) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · change transformed x y (Fin.castAdd 7 i) (Fin.castAdd 7 j) = upper x y i j
    fin_cases i <;> fin_cases j <;>
      norm_num [transformed, realMatrix, shiftInt, firstInt, secondInt, upper, Matrix.one_apply,
        smul_eq_mul, Fin.castAdd, Fin.castLE] <;> ring
  · rfl
  · change transformed x y (Fin.natAdd 7 i) (Fin.castAdd 7 j) = 0
    fin_cases i <;> fin_cases j <;>
      norm_num [transformed, realMatrix, shiftInt, firstInt, secondInt, Matrix.one_apply,
        smul_eq_mul, Fin.castAdd, Fin.castLE, Fin.natAdd]
  · change transformed x y (Fin.natAdd 7 i) (Fin.natAdd 7 j) = core x y i j
    fin_cases i <;> fin_cases j <;>
      norm_num [transformed, realMatrix, shiftInt, firstInt, secondInt, core, Matrix.one_apply,
        smul_eq_mul, Fin.natAdd] <;> ring

/-- The transformed Hessian is invertible throughout the strict two-principal cost region. -/
theorem det_cleared_ne_zero (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x*y < 1) :
    (cleared x y).det ≠ 0 := by
  have hk : 0 < 1+x*y := by positivity
  have hden : denominator x y ≠ 0 := by
    unfold denominator
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by positivity))
      (by positivity)) (ne_of_lt (sub_neg.mpr hxy))) (by positivity)
  have hc : (core x y).det ≠ 0 := by
    have h := congrArg Matrix.det (core_inverse x y)
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h
    exact left_ne_zero_of_mul (h.trans_ne (pow_ne_zero _ hden))
  have htri : (upper x y).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [upper] at hij ⊢
  have hup : (upper x y).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular htri, Finset.prod_ne_zero_iff]
    intro i _
    apply ne_of_gt
    fin_cases i <;> first
    | change 0 < 2*(1+x*y)
      positivity
    | change 0 < 2*(x+1)*(1+x*y)
      positivity
    | change 0 < 2*(y+1)*(1+x*y)
      positivity
  have ht : (transformed x y).det ≠ 0 := by
    rw [← Matrix.det_submatrix_equiv_self split, transformed_blocks, Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero hup hc
  rw [← transform_identity, Matrix.det_mul, Matrix.det_mul] at ht
  exact right_ne_zero_of_mul (left_ne_zero_of_mul ht)

private theorem det_at_forced_height (x y m : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x*y < 1)
    (hc : 3*m*quadratic (gap x y) = cubic (gap x y)) :
    (hessian (m • ones - gap x y)).det ≠ 0 := by
  let k := 1+x*y
  have hmk : k*m = 1 := by
    rw [quadratic_gap, cubic_gap] at hc
    change (1+x*y)*m = 1
    nlinarith only [hc]
  have hscaled : k • hessian (m • ones - gap x y) = cleared x y := by
    rw [hessian_sub, hessian_smul, smul_sub, smul_smul, hmk, one_smul]
    rfl
  intro hd
  apply det_cleared_ne_zero x y hx hy hxy
  rw [← hscaled, Matrix.det_smul, hd, mul_zero]

private def axes : Finset (Fin 13) := {0,1}

private theorem sum_on_axes (f x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : positiveSupport x ⊆ axes) : (∑ i, x i * f i) = x 0 * f 0 + x 1 * f 1 := by
  have he : (∑ i, x i * f i) = ∑ i ∈ axes, x i * f i := by
    apply Eq.symm
    apply Finset.sum_subset (Finset.subset_univ axes)
    intro i _ hn
    have hn' : ¬ 0 < x i := fun hp => hn (hs (by simpa [positiveSupport] using hp))
    rw [le_antisymm (le_of_not_gt hn') (hx i), zero_mul]
  rw [he, axes, Finset.sum_pair (by decide : (0 : Fin 13) ≠ 1)]

private theorem product_lt_one (U : SpectralOrbit.Unitary4) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : expectation (weight U) exceptional < 0)
    (hstrict : x * ordinaryCost (weight U) 0 + y * ordinaryCost (weight U) 1 <
      -expectation (weight U) exceptional) : x*y < 1 := by
  let a := ordinaryCost (weight U) 0
  let b := ordinaryCost (weight U) 1
  let τ := CanonicalMatrixBudget.canonicalObstruction (weight U)
  have ha : 0 ≤ a := ordinaryCost_nonneg U 0
  have hb : 0 ≤ b := ordinaryCost_nonneg U 1
  have hτ : 0 < τ := by
    dsimp only [τ, CanonicalMatrixBudget.canonicalObstruction]
    linarith
  have hab : τ^2 ≤ a*b := CanonicalMatrixBudget.unitary_principal_product
    U 1 2 (by decide) (by decide) (by decide) hτ.le
  have hh : x*a+y*b < 2*τ := by
    change x*a+y*b < _ at hstrict
    dsimp only [τ, CanonicalMatrixBudget.canonicalObstruction]
    linarith
  have hsq : (x*a+y*b)^2 < (2*τ)^2 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mpr hh
  by_contra! hxy
  have hh' : a*b ≤ (x*y)*(a*b) := le_mul_of_one_le_left (mul_nonneg ha hb) hxy
  nlinarith only [hsq, hab, hh', sq_nonneg (x*a-y*b)]

/-- Any support contained in the first two principal blocks passes the actual unitary budget. -/
theorem budgetOn_of_subset {S : Finset (Fin 13)} (hs : S ⊆ ({0,1} : Finset (Fin 13))) :
    BudgetOn S := by
  intro U A M μ x hA hμ hx hgap hS he
  by_contra! hbad
  have hs' : positiveSupport x ⊆ axes := hS ▸ hs
  rw [sum_on_axes _ _ hx hs'] at hbad
  have hxy := product_lt_one U (x 0) (x 1) (hx 0) (hx 1) he hbad
  obtain ⟨hc, hd⟩ := OrdinaryPairBudget.pair_equations_of_support
    (by decide : (0 : Fin 13) ≠ 1) hs A M μ x hA hμ hx hgap hS
  exact det_at_forced_height (x 0) (x 1) (M/μ) (hx 0) (hx 1) hxy hc hd

/-- Physical stabilizer translates of the two-principal support pass the same test. -/
theorem budgetOn_of_mapped_subset (S : Finset (Fin 13)) (r : Fin 24)
    (hs : S.map (ContactOrbitData.axis r).toEmbedding ⊆ ({0,1} : Finset (Fin 13))) :
    BudgetOn S :=
  (budgetOn_map_iff r S).mp (budgetOn_of_subset hs)

private theorem principal_erase_maps (i : Fin 13) :
    i ∈ ({0,1,2} : Finset (Fin 13)) →
      ∃ r : Fin 24, (({0,1,2} : Finset (Fin 13)).erase i).map
        (ContactOrbitData.axis r).toEmbedding ⊆ ({0,1} : Finset (Fin 13)) := by
  revert i
  decide +kernel

/-- All supports of at most two principal blocks pass the actual budget. -/
theorem budgetOn_principal_support {S : Finset (Fin 13)}
    (hs : S ⊆ ({0,1,2} : Finset (Fin 13))) (hc : S.card ≤ 2) : BudgetOn S := by
  have hns : ¬ ({0,1,2} : Finset (Fin 13)) ⊆ S := by
    intro h
    have h' : (3 : ℕ) ≤ S.card := by
      apply (show ({0,1,2} : Finset (Fin 13)).card = 3 from by decide +kernel) ▸
        Finset.card_le_card h
    omega
  obtain ⟨i, hi, hnot⟩ := Finset.not_subset.mp hns
  obtain ⟨r, hr⟩ := principal_erase_maps i hi
  apply budgetOn_of_mapped_subset S r
  apply (Finset.map_subset_map.mpr ?_).trans hr
  intro j hj
  exact Finset.mem_erase.mpr ⟨fun h => hnot (by simpa [h] using hj), hs hj⟩

end OMA.MDO4.BudgetPrincipalPair
