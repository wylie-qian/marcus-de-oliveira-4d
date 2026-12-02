import MDO4.KroneckerCertificate
import MDO4.SixSectionData
import MDO4.SpectralCubic
import MDO4.SpectralCoefficientBound

/-! Coefficients of the mixed singleton section viewed as a cubic in the singleton cost. -/

namespace OMA.MDO4.MixedSingletonPolynomial

open scoped BigOperators Matrix
open BlockGapCoordinates (exceptionalInt ordinaryInt)
open MvPolynomial PolynomialBounds SectionPolynomial SpectralMatching SpectralCubic

abbrev axes : Fin 6 ↪ Fin 13 := SixSectionData.axes 101
abbrev terms : List (Term 6) := SixSectionData.terms 101

private abbrev P := MvPolynomial (Fin 5) ℤ

set_option maxRecDepth 50000 in
theorem terms_degree : ∀ i, ∀ t ∈ terms, t.powers i ≤ 3 := by decide +kernel

set_option maxRecDepth 50000 in
theorem terms_mass : mass terms ≤ 2^100 := by decide +kernel

/-- Select one power of the singleton coordinate and remove it from the term. -/
private def selectPower (n : ℕ) : List (Term 6) → List (Term 5)
  | [] => []
  | t :: l =>
    if t.powers 0 = n then ⟨t.coefficient, t.powers ∘ Fin.succ⟩ :: selectPower n l
    else selectPower n l

/-- The coefficient of the indicated singleton power, evaluated at the five crossed costs. -/
def coeffAt {R : Type*} [CommRing R] (n : ℕ) (u : Fin 5 → R) : R :=
  value u (selectPower n terms)

private theorem split_aux {R : Type*} [CommRing R] (a : R) (u : Fin 5 → R)
    (l : List (Term 6)) (hd : ∀ t ∈ l, t.powers 0 ≤ 3) :
    value (Fin.cases a u) l = value u (selectPower 0 l) + a * value u (selectPower 1 l) +
      a^2 * value u (selectPower 2 l) + a^3 * value u (selectPower 3 l) := by
  induction l with
  | nil => simp [value, selectPower]
  | cons t l ih =>
    have hp := hd t (List.mem_cons_self)
    have hl (s : Term 6) (hs : s ∈ l) := hd s (List.mem_cons_of_mem _ hs)
    simp only [value, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ, ih hl]
    interval_cases h : t.powers 0 <;>
      simp [selectPower, h, value, Function.comp_apply, Fin.prod_univ_succ] <;> ring

theorem value_expansion {R : Type*} [CommRing R] (a : R) (u : Fin 5 → R) :
    value (Fin.cases a u) terms =
      coeffAt 0 u + a * coeffAt 1 u + a^2 * coeffAt 2 u + a^3 * coeffAt 3 u :=
  split_aux a u terms (terms_degree 0)

/-- The five-variable table for a selected power of the first coordinate. -/
def powerTerms (n : ℕ) (l : List (Term 6)) : List (Term 5) := selectPower n l

/-- Collect the powers of the first coordinate of a sparse table of degree at most three. -/
theorem split_value {R : Type*} [CommRing R] (a : R) (u : Fin 5 → R)
    (l : List (Term 6)) (hd : ∀ t ∈ l, t.powers 0 ≤ 3) :
    value (Fin.cases a u) l = value u (powerTerms 0 l) + a*value u (powerTerms 1 l) +
      a^2*value u (powerTerms 2 l) + a^3*value u (powerTerms 3 l) :=
  split_aux a u l hd

theorem coeffAt_eq_powerTerms {R : Type*} [CommRing R] (n : ℕ) (u : Fin 5 → R) :
    coeffAt n u = value u (powerTerms n terms) := rfl

set_option maxRecDepth 50000 in
private theorem positive_tables : ∀ j : Fin 3, ∀ t ∈ selectPower (j.val + 1) terms, 0 ≤ t.coefficient := by
  decide +kernel

private def firstTerm (j : Fin 3) : Term 5 :=
  (selectPower (j.val + 1) terms).headD ⟨0, fun _ => 0⟩

set_option maxRecDepth 50000 in
private theorem leading_constants : ∀ j : Fin 3,
    0 < (firstTerm j).coefficient ∧ ∀ i, (firstTerm j).powers i = 0 := by decide +kernel

set_option maxRecDepth 50000 in
theorem positive_coeff_at (j : Fin 3) (u : Fin 5 → ℝ) (hu : ∀ i, 0 ≤ u i) :
    0 < coeffAt (j.val + 1) u := by
  have h := leading_constants j
  unfold coeffAt
  cases he : selectPower (j.val + 1) terms with
  | nil => simp [firstTerm, he] at h
  | cons t l =>
    simp only [firstTerm, he, List.headD] at h
    exact value_pos_of_constant u hu t l h.1 h.2
      (fun s hs => positive_tables j s (he.symm ▸ List.mem_cons_of_mem t hs))

private def pTerms : List (Term 5) :=
  [⟨1, ![0,0,0,0,0]⟩, ⟨1, ![1,0,0,0,0]⟩, ⟨1, ![0,1,0,0,0]⟩,
   ⟨1, ![0,0,1,0,0]⟩, ⟨1, ![0,0,0,1,0]⟩, ⟨1, ![0,0,0,0,1]⟩,
   ⟨1, ![1,1,0,0,0]⟩, ⟨1, ![1,0,1,0,0]⟩, ⟨1, ![1,0,0,1,0]⟩,
   ⟨1, ![1,0,0,0,1]⟩, ⟨1, ![0,1,1,0,0]⟩, ⟨1, ![0,1,0,1,0]⟩,
   ⟨1, ![0,1,0,0,1]⟩, ⟨1, ![0,0,1,1,0]⟩, ⟨1, ![0,0,1,0,1]⟩,
   ⟨1, ![0,0,0,1,1]⟩, ⟨1, ![1,1,1,0,0]⟩, ⟨1, ![1,1,0,1,0]⟩,
   ⟨1, ![1,1,0,0,1]⟩, ⟨1, ![1,0,1,1,0]⟩, ⟨1, ![1,0,1,0,1]⟩,
   ⟨1, ![0,1,1,1,0]⟩, ⟨1, ![0,1,0,1,1]⟩, ⟨1, ![0,0,1,1,1]⟩]

private def eTerms : List (Term 5) := [⟨1, fun _ => 1⟩]

/-- Positive square-free factor of the constant term in the singleton coordinate. -/
def P₀ {R : Type*} [CommRing R] (u : Fin 5 → R) : R := value u pTerms

theorem P₀_pos (u : Fin 5 → ℝ) (hu : ∀ i, 0 ≤ u i) : 0 < P₀ u := by
  apply value_pos_of_constant u hu <;> decide +kernel

private theorem pDegrees : ∀ i, ∀ t ∈ pTerms, t.powers i ≤ 1 := by decide +kernel

private theorem pPositive : ∀ t ∈ pTerms, 0 ≤ t.coefficient := by decide +kernel

set_option maxRecDepth 50000 in
private theorem zero_degrees : ∀ i, ∀ t ∈ selectPower 0 terms, t.powers i ≤ 2 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem constant_polynomial :
    polynomial (selectPower 0 terms) = polynomial pTerms * (polynomial pTerms - 4*polynomial eTerms) := by
  let p : P := polynomial pTerms
  let e : P := polynomial eTerms
  have hpd (i : Fin 5) : p.degreeOf i ≤ 1 := degreeOf_polynomial_le pTerms i 1 (pDegrees i)
  have hed (i : Fin 5) : e.degreeOf i ≤ 1 := degreeOf_polynomial_le eTerms i 1 (by
    intro t h
    have ht : t = (⟨1, fun _ => 1⟩ : Term 5) := List.mem_singleton.mp h
    rw [ht])
  have hpMass : Majorized p 24 := mono (majorized_polynomial pTerms) (by decide +kernel)
  have heMass : Majorized e 1 := mono (majorized_polynomial eTerms) (by decide +kernel)
  have hqMass : Majorized (p*(p-4*e)) (24*(24+4)) :=
    PolynomialBounds.mul hpMass (PolynomialBounds.sub hpMass
      (PolynomialBounds.mul (by simpa using natConstant (ι := Fin 5) 4) heMass))
  have hzeroMass : Majorized (polynomial (selectPower 0 terms)) 2272 :=
    mono (majorized_polynomial (selectPower 0 terms)) (by decide +kernel)
  apply KroneckerCertificate.eq_of_kronecker_eval_eq 2 _ _ (b := (2 : ℤ)^14) (by decide +kernel)
  · exact fun i => degreeOf_polynomial_le _ i 2 (zero_degrees i)
  · intro i
    have hfour : (4 * e).degreeOf i ≤ 1 := by
      rw [show (4 : P) = C (4 : ℤ) from by norm_num]
      exact (degreeOf_C_mul_le _ _ _).trans (hed i)
    exact (degreeOf_mul_le i p (p-4*e)).trans
      (Nat.add_le_add (hpd i) ((degreeOf_sub_le i p (4*e)).trans (max_le (hpd i) hfour)))
  · intro m
    exact (abs_sub _ _).trans_lt ((add_le_add (abs_coeff_le hzeroMass m) (abs_coeff_le hqMass m)).trans_lt
      (by decide +kernel))
  · simp only [map_mul, map_sub, map_ofNat, eval_polynomial]
    decide +kernel

/-- The boundary with zero singleton cost is the pure five-cycle matching factor. -/
theorem coeff_zero (u : Fin 5 → ℝ) :
    coeffAt 0 u = P₀ u * (P₀ u - 4 * ∏ i, u i) := by
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) u) constant_polynomial
  rw [map_mul, map_sub, map_mul, map_ofNat, eval₂_polynomial, eval₂_polynomial, eval₂_polynomial] at h
  simpa only [coeffAt, P₀, eTerms, value, Int.cast_one, pow_one, one_mul, add_zero] using h

private theorem compare_products (u v : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) (huv : u ≤ v)
    (l : List (Term 5)) (hd : ∀ i, ∀ t ∈ l, t.powers i ≤ 1) (hp : ∀ t ∈ l, 0 ≤ t.coefficient) :
    (∏ i, u i) * value v l ≤ (∏ i, v i) * value u l := by
  have hv (i : Fin 5) : 0 < v i := (hu i).trans_le (huv i)
  induction l with
  | nil => simp [value]
  | cons t l ih =>
    simp only [value, mul_add]
    apply add_le_add ?_ (ih (fun i s hs => hd i s (List.mem_cons_of_mem _ hs))
      (fun s hs => hp s (List.mem_cons_of_mem _ hs)))
    calc
      _ = (t.coefficient : ℝ) * ∏ i, u i * v i ^ t.powers i := by
        rw [Finset.prod_mul_distrib]
        ring
      _ ≤ (t.coefficient : ℝ) * ∏ i, v i * u i ^ t.powers i := by
        apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hp t List.mem_cons_self)
        apply Finset.prod_le_prod (fun i _ => mul_nonneg (hu i).le (pow_nonneg (hv i).le _))
        intro i _
        have hin := hd i t List.mem_cons_self
        interval_cases h : t.powers i
        · simpa [h] using huv i
        · simp [mul_comm]
      _ = _ := by rw [Finset.prod_mul_distrib]; ring

/-- The boundary inequality persists when each crossed cost is increased. -/
theorem boundary_upward {u v : Fin 5 → ℝ} (hu : ∀ i, 0 < u i) (huv : u ≤ v)
    (h : P₀ u ≤ 4 * ∏ i, u i) : P₀ v ≤ 4 * ∏ i, v i := by
  have hv (i : Fin 5) : 0 < v i := (hu i).trans_le (huv i)
  apply (mul_le_mul_iff_of_pos_left (Finset.prod_pos fun i _ => hu i)).mp
  calc
    _ ≤ (∏ i, v i) * P₀ u := compare_products u v hu huv pTerms pDegrees pPositive
    _ ≤ (∏ i, v i) * (4 * ∏ i, u i) := mul_le_mul_of_nonneg_left h
      (Finset.prod_nonneg fun i _ => (hv i).le)
    _ = _ := by ring

/-- Ordinary coefficient evaluation is continuous. -/
theorem continuous_value {X : Type*} [TopologicalSpace X] {s : ℕ} (u : X → Fin s → ℝ)
    (hu : Continuous u) (l : List (Term s)) : Continuous (fun x => value (u x) l) := by
  induction l with
  | nil => exact continuous_const
  | cons t l ih =>
    exact (continuous_const.mul (continuous_finsetProd _ fun i _ =>
      ((continuous_apply i).comp hu).pow (t.powers i))).add ih

/-- Each coefficient of the singleton polynomial varies continuously with the crossed costs. -/
theorem continuous_coeffAt (j : ℕ) : Continuous (coeffAt j : (Fin 5 → ℝ) → ℝ) :=
  continuous_value id continuous_id (selectPower j terms)

private theorem map_value {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u : Fin 5 → R) (l : List (Term 5)) : φ (value u l) = value (φ ∘ u) l := by
  induction l with
  | nil => simp [value]
  | cons t l ih =>
    simp only [value, Function.comp_apply, map_add, map_mul, map_intCast, map_prod, map_pow, ih]

theorem map_coeffAt {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (u : Fin 5 → R) : φ (coeffAt n u) = coeffAt n (φ ∘ u) :=
  map_value φ u (selectPower n terms)

/-- The five crossed coordinates at the reference with zero singleton coefficient. -/
def reference {R : Type*} [Field R] : Fin 5 → R := ![2,2,2,2,5/3]

private theorem reference_cast :
    (Rat.castHom ℝ) ∘ (reference : Fin 5 → ℚ) = reference := by
  funext i
  fin_cases i <;> norm_num [reference, Function.comp_apply]

set_option maxRecDepth 72000 in
set_option maxHeartbeats 12000000 in
private theorem reference_coeffs_rat :
    coeffAt 0 (reference : Fin 5 → ℚ) = 0 ∧ coeffAt 1 (reference : Fin 5 → ℚ) = 328640/9 ∧
      coeffAt 2 (reference : Fin 5 → ℚ) = 11881 ∧ coeffAt 3 (reference : Fin 5 → ℚ) = 945 := by
  decide +kernel

theorem reference_coeffs :
    coeffAt 0 (reference : Fin 5 → ℝ) = 0 ∧ coeffAt 1 (reference : Fin 5 → ℝ) = 328640/9 ∧
      coeffAt 2 (reference : Fin 5 → ℝ) = 11881 ∧ coeffAt 3 (reference : Fin 5 → ℝ) = 945 := by
  have h (i : ℕ) (r : ℚ) (hr : coeffAt i (reference : Fin 5 → ℚ) = r) :
      coeffAt i (reference : Fin 5 → ℝ) = (r : ℝ) := by
    have he := congrArg (Rat.castHom ℝ) hr
    rw [map_coeffAt, reference_cast] at he
    exact he
  obtain ⟨h₀, h₁, h₂, h₃⟩ := reference_coeffs_rat
  exact ⟨by simpa using h 0 _ h₀, by simpa using h 1 _ h₁,
    by simpa using h 2 _ h₂, by simpa using h 3 _ h₃⟩

/-- The affine gap in the fourteen matching coordinates. -/
def gap {R : Type*} [CommRing R] (x : Fin 6 → R) (i : Fin 14) : R :=
  (exceptionalInt (basisIndex i) : R) + ∑ j, x j * (ordinaryInt (axes j) (basisIndex i) : R)

theorem map_gap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 6 → R) :
    φ ∘ gap x = gap (φ ∘ x) := by
  funext i
  simp [gap, map_sum, Function.comp_apply]

theorem eval_section_gap {R : Type*} [CommRing R] (x : Fin 6 → R) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) x ∘ SpectralCoefficientBound.sectionGap axes = gap x := by
  funext i
  simp only [gap, SpectralCoefficientBound.sectionGap, Function.comp_apply, map_add, map_sum,
    map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Int.coe_castRingHom]

private def basisRows : Matrix (Fin 7) (Fin 14) ℤ :=
  ![![2,1,1,1,0,1,0,0,0,0,1,0,0,0],
    ![1,1,1,1,1,0,0,0,0,0,0,0,0,0],
    ![0,0,1,1,0,0,0,0,0,0,1,1,0,0],
    ![0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    ![0,1,0,1,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,1,0,0,0,0,1,0,0,0],
    ![0,0,0,1,0,0,0,0,1,0,0,0,0,0]]

set_option maxRecDepth 50000 in
private theorem basis_rows : ∀ i : Fin 14,
    exceptionalInt (basisIndex i) = basisRows 0 i ∧
    ∀ j : Fin 6, ordinaryInt (axes j) (basisIndex i) = basisRows j.succ i := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem gap_formula {R : Type*} [CommRing R] (a b c d e f : R) :
    gap ![a,b,c,d,e,f] =
      ![2+a, 1+a+d, 1+a+b, 1+a+b+d+f, a, 1+e, 0, 0, f, c, 1+b+e, b, 0, 0] := by
  funext i
  obtain ⟨hr, ho⟩ := basis_rows i
  simp only [gap, hr, ho, Fin.sum_univ_succ, Fin.sum_univ_zero, basisRows,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  fin_cases i <;> norm_num only [Matrix.cons_val_zero', Matrix.cons_val_succ',
    Int.cast_zero, Int.cast_one, Int.cast_ofNat, mul_one, mul_zero, zero_add, add_zero] <;> ring

/-- The quadratic height invariant is independent of the singleton coordinate. -/
theorem quadratic_gap {R : Type*} [CommRing R] (a b c d e f : R) :
    quadratic (gap ![a,b,c,d,e,f]) = 2 * ((1+b+c)*(1+d+e+f)+(d+e)*f) := by
  simp [gap_formula, quadratic, polar, hessian, ones, Matrix.mulVec, dotProduct, sum14]
  ring

end OMA.MDO4.MixedSingletonPolynomial
