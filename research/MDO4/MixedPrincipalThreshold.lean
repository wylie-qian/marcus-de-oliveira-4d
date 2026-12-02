import MDO4.MixedPrincipalData
import MDO4.SignedRadialRoot

/-! Scaling the two principal-adjacent crossed costs gives a continuous threshold. -/

namespace OMA.MDO4.MixedPrincipalThreshold

open Matrix Polynomial
open MixedPrincipalData (coefficient coefficientTable)
open SectionPolynomial (Term value)
open scoped BigOperators Polynomial

abbrev Crossed := Fin 5 → ℝ
abbrev Positive := {u : Crossed // ∀ i, 0 < u i}

def scalePair {R : Type*} [CommRing R] (u : Fin 5 → R) (t : R) : Fin 5 → R :=
  ![u 0,u 1,t*u 2,t*u 3,u 4]

private def pairDegree (t : Term 5) : ℕ := t.powers 2 + t.powers 3

private def selected (l : List (Term 5)) (j : ℕ) : List (Term 5) :=
  l.filter (fun t => pairDegree t == j)

private theorem mem_selected {l : List (Term 5)} {j : ℕ} {t : Term 5} :
    t ∈ selected l j ↔ t ∈ l ∧ pairDegree t = j := by simp [selected]

set_option maxRecDepth 50000 in
private theorem pair_signs : ∀ t ∈ coefficientTable 2,
    1 ≤ pairDegree t ∧ pairDegree t ≤ 4 ∧
    (pairDegree t = 1 → 0 < t.coefficient) ∧
    (3 ≤ pairDegree t → t.coefficient < 0) := by decide +kernel

private def part (j : ℕ) (u : Crossed) : ℝ := value u (selected (coefficientTable 2) j)

set_option maxRecDepth 50000 in
private theorem constant_present : (selected (coefficientTable 2) 1).length ≠ 0 := by decide +kernel

set_option maxRecDepth 50000 in
private theorem highest_present : (selected (coefficientTable 2) 4).length ≠ 0 := by decide +kernel

private theorem constant_pos (u : Positive) : 0 < part 1 u.val := by
  apply MixedPrincipalData.value_pos _ constant_present _ _ u.property
  intro t ht
  have hm := mem_selected.mp ht
  exact (pair_signs t hm.1).2.2.1 hm.2

private theorem value_nonpos (u : Crossed) (hu : ∀ i, 0 ≤ u i) (l : List (Term 5))
    (hn : ∀ t ∈ l, t.coefficient ≤ 0) : value u l ≤ 0 := by
  induction l with
  | nil => simp [value]
  | cons t l ih =>
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn t List.mem_cons_self)
      (Finset.prod_nonneg fun i _ => pow_nonneg (hu i) _)) (ih fun s hs => hn s (List.mem_cons_of_mem t hs))

private theorem negative_terms {j : ℕ} (hj : 3 ≤ j) (t : Term 5) (ht : t ∈ selected (coefficientTable 2) j) :
    t.coefficient < 0 := by
  have hm := mem_selected.mp ht
  exact (pair_signs t hm.1).2.2.2 (by simpa only [hm.2] using hj)

private theorem cubic_neg (u : Positive) : part 4 u.val < 0 := by
  unfold part
  cases he : selected (coefficientTable 2) 4 with
  | nil => exact False.elim (highest_present (he ▸ rfl))
  | cons t l =>
    have hn (s : Term 5) (hs : s ∈ t :: l) := negative_terms (show 3 ≤ 4 by decide) s (he.symm ▸ hs)
    exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos
      (by exact_mod_cast hn t List.mem_cons_self)
      (Finset.prod_pos fun i _ => pow_pos (u.property i) _))
      (value_nonpos u.val (fun i => (u.property i).le) l (fun s hs => (hn s (List.mem_cons_of_mem t hs)).le))

private theorem quadratic_nonpos (u : Positive) : part 3 u.val ≤ 0 :=
  value_nonpos u.val (fun i => (u.property i).le) _ (fun t ht => (negative_terms le_rfl t ht).le)

private theorem i₃ : (2 : Fin 4).succ = (3 : Fin 5) := rfl
private theorem term_scaling (u : Crossed) (x : ℝ) (t : Term 5) :
    (∏ i, (scalePair u x i)^t.powers i) = x^pairDegree t * ∏ i, (u i)^t.powers i := by
  simp [scalePair, pairDegree, Fin.prod_univ_succ, i₃, mul_pow, pow_add]
  ring

private theorem scaling_sum (u : Crossed) (x : ℝ) (l : List (Term 5))
    (hd : ∀ t ∈ l, 1 ≤ pairDegree t ∧ pairDegree t ≤ 4) :
    value (scalePair u x) l = x * (value u (selected l 1) + x*value u (selected l 2) +
      x^2*value u (selected l 3) + x^3*value u (selected l 4)) := by
  induction l with
  | nil => simp [value, selected]
  | cons t l ih =>
    obtain ⟨hl, hh⟩ := hd t List.mem_cons_self
    simp only [value, term_scaling, ih (fun u hu => hd u (List.mem_cons_of_mem _ hu))]
    obtain he | he | he | he : pairDegree t = 1 ∨ pairDegree t = 2 ∨
        pairDegree t = 3 ∨ pairDegree t = 4 := by omega
    all_goals (simp [selected, he, value]; ring)

private noncomputable def polynomial (u : Crossed) : ℝ[X] :=
  C (part 1 u) + C (part 2 u)*X + C (part 3 u)*X^2 + C (part 4 u)*X^3

theorem eval_q₂ (u : Crossed) (x : ℝ) :
    coefficient 2 (scalePair u x) = x * (polynomial u).eval x := by
  rw [coefficient, scaling_sum u x _ (fun t ht => ⟨(pair_signs t ht).1, (pair_signs t ht).2.1⟩)]
  simp only [polynomial, part, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

private theorem degree_le (u : Crossed) : (polynomial u).natDegree ≤ 3 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have h₀ : j ≠ 0 := by omega
  have h₁ : j ≠ 1 := by omega
  have h₂ : j ≠ 2 := by omega
  have h₃ : j ≠ 3 := by omega
  simp [polynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C, Polynomial.coeff_X, h₀, Ne.symm h₁, h₂, h₃]

private theorem shape (u : Positive) : SignedRadialRoot.Shape (polynomial u.val) 1 := by
  have h₀ : (polynomial u.val).coeff 0 = part 1 u.val := by
    simp [polynomial, Polynomial.coeff_add, Polynomial.coeff_X_pow]
  have h₂ : (polynomial u.val).coeff 2 = part 3 u.val := by
    simp [polynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have h₃ : (polynomial u.val).coeff 3 = part 4 u.val := by
    simp [polynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hc : (polynomial u.val).coeff 3 < 0 := by rw [h₃]; exact cubic_neg u
  have hd := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (degree_le u.val) hc.ne
  refine ⟨by rw [h₀]; exact constant_pos u, by rw [hd]; decide,
    by rw [Polynomial.leadingCoeff, hd]; exact hc, ?_, ?_⟩
  · intro j hj
    have : j = 0 := by omega
    subst j
    rw [h₀]
    exact (constant_pos u).le
  · intro j hj
    by_cases hle : j ≤ 3
    · interval_cases j
      · rw [h₂]
        exact quadratic_nonpos u
      · exact hc.le
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((degree_le u.val).trans_lt (lt_of_not_ge hle))]

private theorem continuous_part (k : ℕ) : Continuous (fun u : Positive => part k u.val) :=
  MixedSingletonPolynomial.continuous_value Subtype.val continuous_subtype_val _

attribute [local irreducible] part

/-- The value of the common scale at which the leading principal coefficient changes sign. -/
noncomputable def threshold (u : Positive) : ℝ := SignedRadialRoot.root (shape u)

theorem threshold_pos (u : Positive) : 0 < threshold u := SignedRadialRoot.root_pos (shape u)

theorem continuous_threshold : Continuous threshold := by
  apply SignedRadialRoot.continuous_root (fun u : Positive => polynomial u.val) shape (by decide)
  simp_rw [polynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have h (k : ℕ) : Continuous (fun z : Positive × ℝ => part k z.1.val) :=
    (continuous_part k).comp continuous_fst
  exact (((h 1).add ((h 2).mul continuous_snd)).add ((h 3).mul (continuous_snd.pow 2))).add
    ((h 4).mul (continuous_snd.pow 3))

theorem q₂_neg_iff (u : Positive) {x : ℝ} (hx : 0 < x) :
    coefficient 2 (scalePair u.val x) < 0 ↔ threshold u < x := by
  rw [eval_q₂]
  refine Iff.trans ?_ (SignedRadialRoot.eval_neg_iff (shape u) (by decide) hx)
  exact ⟨fun h => neg_of_mul_neg_right h hx.le, mul_neg_of_pos_of_neg hx⟩

end OMA.MDO4.MixedPrincipalThreshold
