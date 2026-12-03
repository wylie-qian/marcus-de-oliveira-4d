import MDO4.GaleHeightNumerator
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The common height numerator is an integral homogeneous polynomial of degree ten. -/
namespace OMA.MDO4.GaleHeightNumerator

open scoped BigOperators Matrix
open MvPolynomial

/-- The numerator as a polynomial in the fourteen original matching coordinates. -/
noncomputable def polynomial : MvPolynomial (Fin 14) ℤ := numerator X

/-- The factored integer evaluator computes the polynomial over every commutative ring. -/
theorem eval_polynomial {R : Type*} [CommRing R] (g : Fin 14 → R) :
    eval₂ (Int.castRingHom R) g polynomial = numerator g := by
  simpa only [polynomial, ← MvPolynomial.coe_eval₂Hom, Function.comp_def,
    MvPolynomial.eval₂Hom_X'] using numerator_map (eval₂Hom (Int.castRingHom R) g) X

private noncomputable def gradeByX {σ : Type*} : MvPolynomial σ ℤ →+* Polynomial (MvPolynomial σ ℤ) :=
  eval₂Hom (Polynomial.C.comp C) fun i => Polynomial.X * Polynomial.C (X i)

private theorem gradeByX_monomial {σ : Type*} (d : σ →₀ ℕ) (r : ℤ) :
    gradeByX (monomial d r) = Polynomial.C (monomial d r) * Polynomial.X^d.degree := by
  classical
  rw [gradeByX, eval₂Hom_monomial, MvPolynomial.monomial_eq]
  simp only [RingHom.comp_apply, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← map_pow, ← map_prod, Finsupp.degree_apply, map_mul]
  ring

private theorem gradeByX_coefficient {σ : Type*} (p : MvPolynomial σ ℤ) (d : ℕ) :
    (gradeByX p).coeff d = homogeneousComponent d p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
      rw [gradeByX_monomial, Polynomial.coeff_C_mul_X_pow,
        homogeneousComponent_of_mem (isHomogeneous_monomial r rfl)]
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]

private theorem gradeByX_polynomial :
    gradeByX polynomial = Polynomial.X^10 * Polynomial.C polynomial := by
  have he : gradeByX ∘ (X : Fin 14 → MvPolynomial (Fin 14) ℤ) =
      (Polynomial.X : Polynomial (MvPolynomial (Fin 14) ℤ)) • (Polynomial.C ∘ X) := by
    funext i
    simp [gradeByX, Function.comp_def, smul_eq_mul]
  calc
    _ = numerator (Polynomial.X • (Polynomial.C ∘ X)) := by
      rw [polynomial, numerator_map, he]
    _ = _ := by rw [numerator_smul, ← numerator_map, polynomial]

/-- All monomials of the numerator have total degree ten. -/
theorem polynomial_homogeneous : polynomial.IsHomogeneous 10 := by
  have h := gradeByX_coefficient polynomial 10
  rw [gradeByX_polynomial, mul_comm, Polynomial.coeff_C_mul_X_pow, if_pos rfl] at h
  rw [h]
  exact homogeneousComponent_isHomogeneous 10 polynomial

theorem polynomial_totalDegree : polynomial.totalDegree ≤ 10 := polynomial_homogeneous.totalDegree_le

private def witness : Fin 14 → ℤ := ![1,0,0,0,0,0,1,0,0,0,0,0,0,0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
private theorem witness_value : numerator witness = 5944066965504 := by
  decide +kernel

theorem polynomial_degree_eq : polynomial.totalDegree = 10 := by
  apply polynomial_homogeneous.totalDegree
  intro hzero
  have h := eval_polynomial witness
  rw [hzero, eval₂_zero, witness_value] at h
  norm_num at h

end OMA.MDO4.GaleHeightNumerator
