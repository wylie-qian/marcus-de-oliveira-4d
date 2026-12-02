import MDO4.SectionFactorization
import MDO4.SignedRadialRoot
import MDO4.MixedSingletonPolynomial

/-! Radial section polynomials are read directly from a sparse section table. -/

namespace OMA.MDO4.CrossedScalePolynomial

open scoped BigOperators Polynomial
open Polynomial
open SectionPolynomial (Term value)

variable {n : ℕ}

/-- The sum of exponents in the coordinates scaled together. -/
def degree (S : Finset (Fin n)) (t : Term n) : ℕ := ∑ i ∈ S, t.powers i

/-- Simultaneously scale the selected ordinary coordinates. -/
def scale {R : Type*} [CommRing R] (S : Finset (Fin n)) (x : Fin n → R) (a : R) (i : Fin n) : R :=
  if i ∈ S then a * x i else x i

theorem map_scale {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (S : Finset (Fin n))
    (x : Fin n → R) (a : R) : f ∘ scale S x a = scale S (f ∘ x) (f a) := by
  funext i
  by_cases h : i ∈ S <;> simp [scale, Function.comp_apply, h]

theorem scale_one {R : Type*} [CommRing R] (S : Finset (Fin n)) (x : Fin n → R) : scale S x 1 = x := by
  funext i
  simp [scale]

private theorem scale_term {R : Type*} [CommRing R] (S : Finset (Fin n)) (x : Fin n → R)
    (a : R) (t : Term n) : (∏ i, scale S x a i ^ t.powers i) = a^degree S t * ∏ i, x i^t.powers i := by
  have h (i : Fin n) : scale S x a i ^ t.powers i = (if i ∈ S then a^t.powers i else 1) * x i^t.powers i := by
    by_cases hi : i ∈ S <;> simp [scale, hi, mul_pow]
  simp_rw [h, Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_pow_eq_pow_sum]
  rfl

/-- Exactly the terms contributing to a given power of the radial parameter. -/
def slice (S : Finset (Fin n)) (l : List (Term n)) (j : ℕ) : List (Term n) :=
  l.filter (fun t => degree S t == j)

/-- The matching polynomial on the radial line, before translating its root to zero. -/
noncomputable def polynomial (S : Finset (Fin n)) (l : List (Term n)) (x : Fin n → ℝ) : ℝ[X] :=
  value (scale S (C ∘ x) X) l

theorem eval_polynomial (S : Finset (Fin n)) (l : List (Term n)) (x : Fin n → ℝ) (a : ℝ) :
    (polynomial S l x).eval a = value (scale S x a) l := by
  have h : (evalRingHom a) ∘ (C ∘ x) = x := by funext i; simp [Function.comp_apply]
  change evalRingHom a (value (scale S (C ∘ x) X) l) = _
  rw [SectionFactorization.map_value, map_scale, h]
  change value (scale S x (Polynomial.eval a X)) l = _
  rw [eval_X]

theorem coeff_polynomial (S : Finset (Fin n)) (l : List (Term n)) (x : Fin n → ℝ) (j : ℕ) :
    (polynomial S l x).coeff j = value x (slice S l j) := by
  induction l with
  | nil => simp [polynomial, value, slice]
  | cons t l ih =>
    have h : ((t.coefficient : ℝ[X]) * ∏ i, scale S (C ∘ x) X i ^ t.powers i) =
        C ((t.coefficient : ℝ) * ∏ i, x i^t.powers i) * X^degree S t := by
      rw [scale_term]
      simp only [map_mul, map_prod, map_pow, map_intCast, Function.comp_apply]
      ac_rfl
    change (((t.coefficient : ℝ[X]) * ∏ i, scale S (C ∘ x) X i ^ t.powers i) +
      polynomial S l x).coeff j = _
    rw [h, coeff_add, ih, coeff_C_mul, coeff_X_pow]
    by_cases h : degree S t = j
    · simp [slice, h, value]
    · simp [slice, h, Ne.symm h]

theorem natDegree_le (S : Finset (Fin n)) (l : List (Term n)) (x : Fin n → ℝ) (d : ℕ)
    (hd : ∀ t ∈ l, degree S t ≤ d) : (polynomial S l x).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_polynomial]
  have he : slice S l j = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t ht
    have hb := hd t ht
    simp [show degree S t ≠ j by omega]
  rw [he]
  rfl

theorem continuous_coeff {B : Type*} [TopologicalSpace B] (S : Finset (Fin n))
    (l : List (Term n)) (x : B → Fin n → ℝ) (hx : Continuous x) (j : ℕ) :
    Continuous (fun b => (polynomial S l (x b)).coeff j) := by
  simp_rw [coeff_polynomial]
  exact MixedSingletonPolynomial.continuous_value x hx _

end OMA.MDO4.CrossedScalePolynomial
