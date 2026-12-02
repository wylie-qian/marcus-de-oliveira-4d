import MDO4.MixedPrincipalPositiveData
import MDO4.MixedSingletonPolynomial
import MDO4.SectionExpression

/-! Exact quadratic matching data for the principal axis and five four-cycles. -/

namespace OMA.MDO4.MixedPrincipalData

open scoped BigOperators Matrix
open BlockGapCoordinates (exceptionalInt ordinaryInt)
open MixedSingletonPolynomial (powerTerms P₀)
open SectionExpression (Expr)
open SectionPolynomial (Term value)
open SpectralMatching SpectralCubic

abbrev axes : Fin 6 ↪ Fin 13 := SixSectionData.axes 87
abbrev terms : List (Term 6) := SixSectionData.terms 87

set_option maxRecDepth 50000 in
private theorem first_degree : ∀ t ∈ terms, t.powers 0 ≤ 2 := by decide +kernel

set_option maxRecDepth 50000 in
private theorem degree_three_empty : (powerTerms 3 terms).length = 0 := by decide +kernel

/-- The sparse five-variable table for the selected principal power. -/
def coefficientTable (j : ℕ) : List (Term 5) := powerTerms j terms

def coefficient {R : Type*} [CommRing R] (j : ℕ) (u : Fin 5 → R) : R :=
  value u (coefficientTable j)

def q {R : Type*} [CommRing R] (u : Fin 5 → R) (a : R) : R :=
  coefficient 0 u + a*coefficient 1 u + a^2*coefficient 2 u

set_option maxRecDepth 10000 in
theorem value_eq {R : Type*} [CommRing R] (u : Fin 5 → R) (a : R) :
    value (Fin.cases a u) terms = q u a := by
  have h := List.length_eq_zero_iff.mp degree_three_empty
  rw [MixedSingletonPolynomial.split_value a u terms (fun t ht => (first_degree t ht).trans (by decide)), h]
  simp only [q, coefficient, coefficientTable, value, mul_zero, add_zero]

private def encode (t : Term 5) : ℤ × (Fin 5 → ℕ) := (t.coefficient, t.powers)

set_option maxRecDepth 50000 in
private theorem constant_table_check :
    (coefficientTable 0).map encode =
      (powerTerms 0 MixedSingletonPolynomial.terms).map encode := by decide +kernel

theorem coeff_zero (u : Fin 5 → ℝ) : coefficient 0 u = P₀ u * (P₀ u - 4 * ∏ i, u i) := by
  have hi : Function.Injective encode := by
    intro t s h
    cases t
    cases s
    unfold encode at h
    simp_all
  rw [coefficient, List.map_injective_iff.mpr hi constant_table_check,
    ← MixedSingletonPolynomial.coeffAt_eq_powerTerms, MixedSingletonPolynomial.coeff_zero]

theorem continuous_coeff (j : ℕ) : Continuous (coefficient j : (Fin 5 → ℝ) → ℝ) :=
  MixedSingletonPolynomial.continuous_value id continuous_id (coefficientTable j)

/-- Nonnegative ordinary monomials with a positive coefficient somewhere are positive on the open orthant. -/
theorem value_pos (l : List (Term 5)) (hl : l.length ≠ 0) (hp : ∀ t ∈ l, 0 < t.coefficient)
    (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) : 0 < value u l := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons t l =>
    exact add_pos_of_pos_of_nonneg
      (mul_pos (by exact_mod_cast hp t List.mem_cons_self) (Finset.prod_pos fun i _ => pow_pos (hu i) _))
      (SectionPolynomial.value_nonneg u (fun i => (hu i).le) l
        (fun v hv => (hp v (List.mem_cons_of_mem t hv)).le))

set_option maxRecDepth 50000 in
private theorem linear_table_check : (coefficientTable 1).length ≠ 0 ∧
    ∀ t ∈ coefficientTable 1, 0 < t.coefficient := by decide +kernel

theorem coeff_one_pos (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) : 0 < coefficient 1 u :=
  value_pos _ linear_table_check.1 linear_table_check.2 u hu

private def atOneExpr : Expr 5 :=
  .add (.add (.table (coefficientTable 0)) (.table (coefficientTable 1))) (.table (coefficientTable 2))

set_option maxRecDepth 72000 in
set_option maxHeartbeats 72000000 in
set_option Elab.async false in
private theorem at_one_check : SectionExpression.check 2 atOneExpr (.table MixedPrincipalPositiveData.atOne) = true := by
  decide +kernel

set_option maxRecDepth 42000 in
private theorem at_one_positive : MixedPrincipalPositiveData.atOne.length ≠ 0 ∧
    ∀ t ∈ MixedPrincipalPositiveData.atOne, 0 < t.coefficient := by decide +kernel

theorem q_at_one_pos (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) : 0 < q u 1 := by
  have he := SectionExpression.value_eq_of_check 2 _ _ at_one_check u
  change coefficient 0 u + coefficient 1 u + coefficient 2 u = value u _ at he
  simpa only [q, one_mul, one_pow, he] using value_pos _ at_one_positive.1 at_one_positive.2 u hu

def crossSum {R : Type*} [CommRing R] (u : Fin 5 → R) : R := u 2 + u 3

def k₀ {R : Type*} [CommRing R] (u : Fin 5 → R) : R :=
  (1+u 0+u 1)*(1+u 2+u 3+u 4)+(u 2+u 3)*u 4

private def crossSumTable : List (Term 5) := [⟨1, ![0,0,1,0,0]⟩, ⟨1, ![0,0,0,1,0]⟩]

private def kTable : List (Term 5) :=
  [⟨1, ![0,0,0,0,0]⟩, ⟨1, ![1,0,0,0,0]⟩, ⟨1, ![0,1,0,0,0]⟩,
   ⟨1, ![0,0,1,0,0]⟩, ⟨1, ![0,0,0,1,0]⟩, ⟨1, ![0,0,0,0,1]⟩,
   ⟨1, ![1,0,1,0,0]⟩, ⟨1, ![1,0,0,1,0]⟩, ⟨1, ![1,0,0,0,1]⟩,
   ⟨1, ![0,1,1,0,0]⟩, ⟨1, ![0,1,0,1,0]⟩, ⟨1, ![0,1,0,0,1]⟩,
   ⟨1, ![0,0,1,0,1]⟩, ⟨1, ![0,0,0,1,1]⟩]

private theorem finThree : (2 : Fin 4).succ = (3 : Fin 5) := rfl
private theorem finFour : (2 : Fin 3).succ.succ = (4 : Fin 5) := rfl

private theorem value_cross_sum (u : Fin 5 → ℝ) : value u crossSumTable = crossSum u := by
  norm_num [crossSumTable, crossSum, value, Fin.prod_univ_succ, finThree]

private theorem value_k (u : Fin 5 → ℝ) : value u kTable = k₀ u := by
  norm_num [kTable, k₀, value, Fin.prod_univ_succ, finThree, finFour]
  ring

private def cutExpr : Expr 5 :=
  let D := Expr.table crossSumTable
  let K := Expr.table kTable
  .add (.add (.mul (.mul D D) (.table (coefficientTable 0)))
    (.mul (.mul D K) (.table (coefficientTable 1))))
    (.mul (.mul K K) (.table (coefficientTable 2)))

private def positiveCut : Expr 5 :=
  .mul (.table MixedPrincipalPositiveData.cutFirst) (.table MixedPrincipalPositiveData.cutSecond)

set_option maxRecDepth 90000 in
set_option maxHeartbeats 160000000 in
set_option Elab.async false in
private theorem cut_check : SectionExpression.check 4 cutExpr positiveCut = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem positive_tables :
    (MixedPrincipalPositiveData.cutFirst.length ≠ 0 ∧
      ∀ t ∈ MixedPrincipalPositiveData.cutFirst, 0 < t.coefficient) ∧
    (MixedPrincipalPositiveData.cutSecond.length ≠ 0 ∧
      ∀ t ∈ MixedPrincipalPositiveData.cutSecond, 0 < t.coefficient) := by decide +kernel

theorem crossSum_pos (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) : 0 < crossSum u := by
  exact add_pos (hu 2) (hu 3)

theorem crossSum_lt_k (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) : crossSum u < k₀ u := by
  have h := mul_pos (show 0 < 1+u 0+u 1 by linarith [hu 0, hu 1]) (show 0 < 1+u 4 by linarith [hu 4])
  unfold crossSum k₀
  have hD := add_nonneg (hu 2).le (hu 3).le
  nlinarith only [h, mul_nonneg (add_nonneg (hu 0).le (hu 1).le) hD, mul_nonneg hD (hu 4).le]

/-- The matching factor is positive at the unique putative zero of the quadratic height. -/
theorem q_at_height_cut_pos (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) :
    0 < q u (k₀ u / crossSum u) := by
  have h := SectionExpression.value_eq_of_check 4 _ _ cut_check u
  change value u crossSumTable * value u crossSumTable * coefficient 0 u +
    value u crossSumTable * value u kTable * coefficient 1 u +
    value u kTable * value u kTable * coefficient 2 u =
      value u MixedPrincipalPositiveData.cutFirst * value u MixedPrincipalPositiveData.cutSecond at h
  rw [value_cross_sum, value_k] at h
  have hc := (crossSum_pos u hu).ne'
  apply (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hc)).mp
  calc
    0 < value u MixedPrincipalPositiveData.cutFirst * value u MixedPrincipalPositiveData.cutSecond :=
      mul_pos (value_pos _ positive_tables.1.1 positive_tables.1.2 u hu)
        (value_pos _ positive_tables.2.1 positive_tables.2.2 u hu)
    _ = crossSum u * crossSum u * coefficient 0 u +
        crossSum u * k₀ u * coefficient 1 u + k₀ u * k₀ u * coefficient 2 u := h.symm
    _ = crossSum u ^ 2 * q u (k₀ u / crossSum u) := by
      unfold q
      field_simp [hc]

/-- The mixed principal gap in the fourteen matching coordinates. -/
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
    ![1,1,0,0,0,1,1,0,0,0,0,0,0,0],
    ![0,0,1,1,0,0,0,0,0,0,1,1,0,0],
    ![0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    ![0,1,0,1,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,1,0,0,0,0,1,0,0,0],
    ![0,0,0,1,0,0,0,0,1,0,0,0,0,0]]

set_option maxRecDepth 50000 in
private theorem basis_rows : ∀ i : Fin 14,
    exceptionalInt (basisIndex i) = basisRows 0 i ∧
    ∀ j : Fin 6, ordinaryInt (axes j) (basisIndex i) = basisRows j.succ i := by decide +kernel

private theorem gap_formula {R : Type*} [CommRing R] (a b c d e f : R) :
    gap ![a,b,c,d,e,f] = ![2+a,1+a+d,1+b,1+b+d+f,0,1+a+e,a,0,f,c,1+b+e,b,0,0] := by
  funext i
  obtain ⟨hr, ho⟩ := basis_rows i
  simp only [gap, hr, ho, Fin.sum_univ_succ, Fin.sum_univ_zero, basisRows,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  fin_cases i <;> norm_num only [Matrix.cons_val_zero', Matrix.cons_val_succ',
    Int.cast_zero, Int.cast_one, Int.cast_ofNat, mul_one, mul_zero, zero_add, add_zero] <;> ring

theorem quadratic_gap (u : Fin 5 → ℝ) (a : ℝ) :
    quadratic (gap (Fin.cases a u)) = 2 * (k₀ u - a * crossSum u) := by
  have hu : (Fin.cases a u : Fin 6 → ℝ) = ![a,u 0,u 1,u 2,u 3,u 4] := by
    funext i
    fin_cases i <;> rfl
  rw [hu, gap_formula]
  simp [k₀, crossSum, quadratic, polar, hessian, ones, Matrix.mulVec, dotProduct, sum14]
  ring

end OMA.MDO4.MixedPrincipalData
