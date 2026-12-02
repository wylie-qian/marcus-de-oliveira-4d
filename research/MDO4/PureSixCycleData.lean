import MDO4.SignedRadialRoot
import MDO4.SixSectionData
import MDO4.SpectralCoefficientBound

/-! Exact radial coefficient signs and the affine gap for the six four-cycle section. -/

namespace OMA.MDO4.PureSixCycleData

open scoped BigOperators Matrix Polynomial
open BlockGapCoordinates (exceptionalInt ordinaryInt)
open SectionPolynomial (Term value)
open SpectralMatching SpectralCubic

abbrev axes : Fin 6 ↪ Fin 13 := SixSectionData.axes 102
abbrev terms : List (Term 6) := SixSectionData.terms 102

private def totalDegree (t : Term 6) : ℕ := ∑ i, t.powers i

private def termsAt (l : List (Term 6)) (j : ℕ) : List (Term 6) :=
  l.filter (fun t => totalDegree t == j)

private theorem mem_termsAt {l : List (Term 6)} {j : ℕ} {t : Term 6} :
    t ∈ termsAt l j ↔ t ∈ l ∧ totalDegree t = j := by
  simp [termsAt]

set_option maxRecDepth 46000 in
set_option maxHeartbeats 10000000 in
private theorem term_signs : ∀ t ∈ terms, totalDegree t ≤ 9 ∧
    (totalDegree t < 6 → 0 ≤ t.coefficient) ∧
    (6 < totalDegree t → t.coefficient ≤ 0) ∧
    (totalDegree t = 9 → t.coefficient < 0) := by decide +kernel

/-- The signed section factor on the ray with these crossed costs as direction. -/
noncomputable def radial (u : Fin 6 → ℝ) : ℝ[X] :=
  value (fun i => Polynomial.C (u i) * Polynomial.X) terms

private theorem radial_term (u : Fin 6 → ℝ) (t : Term 6) :
    (t.coefficient : ℝ[X]) * (∏ i, (Polynomial.C (u i) * Polynomial.X)^t.powers i) =
      Polynomial.C ((t.coefficient : ℝ) * ∏ i, (u i)^t.powers i) * Polynomial.X^totalDegree t := by
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul,
    map_intCast, map_prod, map_pow, totalDegree, mul_assoc]

private theorem coeff_value (u : Fin 6 → ℝ) (l : List (Term 6)) (j : ℕ) :
    (value (fun i => Polynomial.C (u i) * Polynomial.X) l).coeff j = value u (termsAt l j) := by
  induction l with
  | nil => simp [value, termsAt]
  | cons t l ih =>
    simp only [value, radial_term, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ih]
    by_cases h : totalDegree t = j
    · simp [termsAt, h, value]
    · simp [termsAt, h, Ne.symm h]

theorem coeff_radial (u : Fin 6 → ℝ) (j : ℕ) :
    (radial u).coeff j = value u (termsAt terms j) := coeff_value u terms j

private def headZero : Term 6 := (termsAt terms 0).headD ⟨0, fun _ => 0⟩

set_option maxRecDepth 46000 in
private theorem zero_check : (termsAt terms 0).length = 1 ∧
    headZero.coefficient = 1 ∧ ∀ i, headZero.powers i = 0 := by decide +kernel

theorem coeff_zero (u : Fin 6 → ℝ) : (radial u).coeff 0 = 1 := by
  obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp zero_check.1
  have hz := zero_check.2
  simp only [headZero, ht, List.headD] at hz
  rw [coeff_radial, ht]
  simp [value, hz.1, hz.2]

private theorem value_nonpos (u : Fin 6 → ℝ) (hu : ∀ i, 0 ≤ u i) (l : List (Term 6))
    (hn : ∀ t ∈ l, t.coefficient ≤ 0) : value u l ≤ 0 := by
  induction l with
  | nil => simp [value]
  | cons t l ih =>
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn t List.mem_cons_self)
      (Finset.prod_nonneg fun i _ => pow_nonneg (hu i) _)) (ih fun s hs => hn s (List.mem_cons_of_mem t hs))

private theorem nonnegative_low (u : Fin 6 → ℝ) (hu : ∀ i, 0 ≤ u i) {j : ℕ} (hj : j < 6) :
    0 ≤ (radial u).coeff j := by
  rw [coeff_radial]
  apply SectionPolynomial.value_nonneg u hu
  intro t ht
  obtain ⟨ht, he⟩ := mem_termsAt.mp ht
  exact (term_signs t ht).2.1 (by simpa only [he] using hj)

private theorem nonpositive_high (u : Fin 6 → ℝ) (hu : ∀ i, 0 ≤ u i) {j : ℕ} (hj : 6 < j) :
    (radial u).coeff j ≤ 0 := by
  rw [coeff_radial]
  apply value_nonpos u hu
  intro t ht
  obtain ⟨ht, he⟩ := mem_termsAt.mp ht
  exact (term_signs t ht).2.2.1 (by simpa only [he] using hj)

set_option maxRecDepth 46000 in
private theorem top_nonempty : (termsAt terms 9).length ≠ 0 := by decide +kernel

private theorem top_neg (u : Fin 6 → ℝ) (hu : ∀ i, 0 < u i) : (radial u).coeff 9 < 0 := by
  rw [coeff_radial]
  cases he : termsAt terms 9 with
  | nil => exact False.elim (top_nonempty (he ▸ rfl))
  | cons t l =>
    have hpiece (s : Term 6) (hs : s ∈ t :: l) : s.coefficient < 0 := by
      have hm := mem_termsAt.mp (he.symm ▸ hs)
      exact (term_signs s hm.1).2.2.2 hm.2
    exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos (by exact_mod_cast hpiece t List.mem_cons_self)
      (Finset.prod_pos fun i _ => pow_pos (hu i) _)) (value_nonpos u (fun i => (hu i).le) l
      (fun s hs => (hpiece s (List.mem_cons_of_mem t hs)).le))

theorem degree_le (u : Fin 6 → ℝ) : (radial u).natDegree ≤ 9 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_radial]
  have he : termsAt terms j = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t ht
    have hm := mem_termsAt.mp ht
    have hn : j ≤ 9 := by simpa only [hm.2] using (term_signs t hm.1).1
    exact (not_lt_of_ge hn) hj
  rw [he]
  rfl

/-- Each positive direction has the same single sign transition at degree six. -/
theorem root_shape (u : Fin 6 → ℝ) (hu : ∀ i, 0 < u i) :
    SignedRadialRoot.Shape (radial u) 6 := by
  have hn := top_neg u hu
  have hd := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (degree_le u) hn.ne
  refine ⟨by rw [coeff_zero]; norm_num, by rw [hd]; decide, ?_, ?_, ?_⟩
  · rwa [Polynomial.leadingCoeff, hd]
  · exact fun j hj => nonnegative_low u (fun i => (hu i).le) hj
  · exact fun j hj => nonpositive_high u (fun i => (hu i).le) hj

/-- A ring homomorphism commutes with the sparse evaluation. -/
theorem map_value {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u : Fin 6 → R) (l : List (Term 6)) : φ (value u l) = value (φ ∘ u) l := by
  induction l with
  | nil => simp [value]
  | cons t l ih => simp only [value, Function.comp_apply, map_add, map_mul, map_intCast, map_prod, map_pow, ih]

set_option maxRecDepth 14000 in
theorem eval_radial (u : Fin 6 → ℝ) (t : ℝ) : (radial u).eval t = value (fun i => t * u i) terms := by
  have h : Polynomial.evalRingHom t ∘ (fun i => Polynomial.C (u i) * Polynomial.X) =
      fun i => t * u i := by
    funext i
    change (Polynomial.C (u i) * Polynomial.X).eval t = t * u i
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact mul_comm (u i) t
  change Polynomial.evalRingHom t (radial u) = _
  rw [radial, map_value, h]

set_option maxRecDepth 46000 in
private theorem uniform_zero_int : value (fun _ : Fin 6 => (1 : ℤ)) terms = 0 := by decide +kernel

set_option maxRecDepth 14000 in
theorem uniform_root : (radial (fun _ : Fin 6 => (1 : ℝ))).eval 1 = 0 := by
  rw [eval_radial]
  have he : (Int.castRingHom ℝ) ∘ (fun _ : Fin 6 => (1 : ℤ)) = fun _ : Fin 6 => (1 : ℝ) := by
    funext i
    simp [Function.comp_apply]
  have h := congrArg (Int.castRingHom ℝ) uniform_zero_int
  rw [map_value, he, map_zero] at h
  simpa only [one_mul] using h

private theorem continuous_value (l : List (Term 6)) : Continuous (fun u : Fin 6 → ℝ => value u l) := by
  induction l with
  | nil => exact continuous_const
  | cons t l ih =>
    exact (continuous_const.mul (continuous_finsetProd _ fun i _ =>
      (continuous_apply i).pow (t.powers i))).add ih

theorem continuous_coeff (j : ℕ) : Continuous (fun u : Fin 6 → ℝ => (radial u).coeff j) := by
  simp_rw [coeff_radial]
  exact continuous_value _

/-- Ordinary costs in the fourteen matching coordinates. -/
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
    ![0,0,1,1,0,0,0,0,0,0,1,1,0,0],
    ![0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    ![0,1,0,1,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,1,0,0,0,0,1,0,0,0],
    ![0,0,0,1,0,0,0,0,1,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,1,0,0,1]]

set_option maxRecDepth 46000 in
private theorem basis_rows : ∀ i : Fin 14,
    exceptionalInt (basisIndex i) = basisRows 0 i ∧
    ∀ j : Fin 6, ordinaryInt (axes j) (basisIndex i) = basisRows j.succ i := by
  decide +kernel

private theorem gap_formula {R : Type*} [CommRing R] (a b c d e f : R) :
    gap ![a,b,c,d,e,f] =
      ![2,1+c,1+a,1+a+c+e,0,1+d,0,0,e,b,1+a+d+f,a,0,f] := by
  funext i
  obtain ⟨hr, ho⟩ := basis_rows i
  simp only [gap, hr, ho, Fin.sum_univ_succ, Fin.sum_univ_zero, basisRows,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  fin_cases i <;> norm_num only [Matrix.cons_val_zero', Matrix.cons_val_succ',
    Int.cast_zero, Int.cast_one, Int.cast_ofNat, mul_one, mul_zero, zero_add, add_zero] <;> ring

private theorem quadratic_gap {R : Type*} [CommRing R] (a b c d e f : R) :
    quadratic (gap ![a,b,c,d,e,f]) =
      2 * ((1+a+b)*(1+c+d)+(e+f)*(1+a+b+c+d)) := by
  simp [gap_formula, quadratic, polar, hessian, ones, Matrix.mulVec, dotProduct, sum14]
  ring

/-- The common height is well defined throughout the nonnegative crossed-cost orthant. -/
theorem quadratic_pos (u : Fin 6 → ℝ) (hu : ∀ i, 0 ≤ u i) : 0 < quadratic (gap u) := by
  have he : ![u 0,u 1,u 2,u 3,u 4,u 5] = u := by
    funext i
    fin_cases i <;> rfl
  rw [← he, quadratic_gap]
  have ha := hu (0 : Fin 6)
  have hb := hu (1 : Fin 6)
  have hc := hu (2 : Fin 6)
  have hd := hu (3 : Fin 6)
  have he := hu (4 : Fin 6)
  have hf := hu (5 : Fin 6)
  positivity

end OMA.MDO4.PureSixCycleData
