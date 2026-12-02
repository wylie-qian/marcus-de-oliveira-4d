import MDO4.SectionExpression
import MDO4.SectionSupportTable

/-! Exact positive combinations of matching factors and projected cost polynomials. -/

namespace OMA.MDO4.FiveChamberCertificate

open scoped BigOperators
open SectionExpression (Expr)
open SectionPolynomial (Term value value_nonneg)
open SectionSupportTable (positiveCoefficients positive_of_coefficients)

variable {s n : ℕ}

/-- A constant term or a single coordinate as an arithmetic expression. -/
def constant (c : ℤ) : Expr s := .table [⟨c, fun _ => 0⟩]

def coordinate (i : Fin s) : Expr s := .table [⟨1, fun j => if j = i then 1 else 0⟩]

def sub (a b : Expr s) : Expr s := .add a (.neg b)

def scale (a : ℤ) (p : Expr s) : Expr s := .mul (constant a) p

@[simp] theorem constant_value {R : Type*} [CommRing R] (x : Fin s → R) (c : ℤ) :
    (constant c : Expr s).value x = (c : R) := by simp [constant, Expr.value, value]

@[simp] theorem coordinate_value {R : Type*} [CommRing R] (x : Fin s → R) (i : Fin s) :
    (coordinate i).value x = x i := by
  simp [coordinate, Expr.value, value]

@[simp] theorem sub_value {R : Type*} [CommRing R] (a b : Expr s) (x : Fin s → R) :
    (sub a b).value x = a.value x-b.value x := by simp [sub, Expr.value, sub_eq_add_neg]

@[simp] theorem scale_value {R : Type*} [CommRing R] (a : ℤ) (p : Expr s) (x : Fin s → R) :
    (scale a p).value x = (a : R)*p.value x := by simp [scale, Expr.value]

private def sumExpr : List (Expr s) → Expr s
  | [] => constant 0
  | a :: r => .add a (sumExpr r)

private theorem value_sumExpr (l : List (Expr s)) (x : Fin s → ℝ) :
    (sumExpr l).value x = (l.map (fun p => p.value x)).sum := by
  induction l with
  | nil => simp [sumExpr]
  | cons a r ih => simp [sumExpr, Expr.value, ih]

/-- The left multiplier and the remainder are sparse tables. Each term
of the sum is a monomial times one of the supplied generators. -/
structure Certificate (s n : ℕ) where
  factor : List (Term s)
  multiplier : List (Term s)
  remainder : List (Term s)
  weighted : List (Term s × Fin n)

private def isConstant (t : Term s) : Bool := decide (∀ i, t.powers i = 0)

private def weightedExpr (g : Fin n → Expr s) (p : Term s × Fin n) : Expr s :=
  .mul (.table [p.1]) (g p.2)

private def right (g : Fin n → Expr s) (c : Certificate s n) : Expr s :=
  .add (.table c.remainder) (sumExpr (c.weighted.map (weightedExpr g)))

/-- Check a cone identity and its strict anchor with a specified chamber expression
for the left factor. -/
def checkExpression (d : ℕ) (g : Fin n → Expr s) (strict : Fin n → Bool)
    (c : Certificate s n) (f : Expr s) : Bool :=
  positiveCoefficients c.multiplier &&
  c.remainder.all (fun t => decide (0 ≤ t.coefficient)) &&
  c.weighted.all (fun p => decide (0 ≤ p.1.coefficient)) &&
  (c.remainder.any (fun t => decide (0 < t.coefficient) && isConstant t) ||
   c.weighted.any (fun p => decide (0 < p.1.coefficient) && isConstant p.1 && strict p.2)) &&
  SectionExpression.check d (.mul (.table c.multiplier) f) (right g c)

/-- Check the factor in its original coordinates. -/
def check (d : ℕ) (g : Fin n → Expr s) (strict : Fin n → Bool) (c : Certificate s n) : Bool :=
  checkExpression d g strict c (.table c.factor)

private theorem sum_pos_of_mem (l : List ℝ) (hn : ∀ z ∈ l, 0 ≤ z)
    {a : ℝ} (ha : a ∈ l) (hp : 0 < a) : 0 < l.sum := by
  obtain ⟨l₁,l₂,rfl⟩ := List.mem_iff_append.mp ha
  rw [List.sum_append, List.sum_cons]
  exact add_pos_of_nonneg_of_pos (List.sum_nonneg (fun z hz => hn z (List.mem_append_left _ hz)))
    (add_pos_of_pos_of_nonneg hp
      (List.sum_nonneg (fun z hz => hn z (List.mem_append_right _ (List.mem_cons_of_mem _ hz)))))

private abbrev termValue (x : Fin s → ℝ) (t : Term s) : ℝ :=
  (t.coefficient : ℝ) * ∏ i, x i ^ t.powers i

private theorem term_pos (x : Fin s → ℝ) (t : Term s) (hp : 0 < t.coefficient)
    (hz : ∀ i, t.powers i = 0) : 0 < termValue x t := by
  have h : (0 : ℝ) < t.coefficient := by exact_mod_cast hp
  simpa [termValue, hz] using h

private theorem value_eq_sum (x : Fin s → ℝ) (l : List (Term s)) :
    value x l = (l.map (termValue x)).sum := by
  induction l with
  | nil => rfl
  | cons t l ih => simp only [value, List.map_cons, List.sum_cons, ih]

/-- A checked identity proves positivity on the nonnegative orthant
where the corresponding generator bounds hold. -/
theorem expression_pos (d : ℕ) (g : Fin n → Expr s) (strict : Fin n → Bool)
    (c : Certificate s n) (f : Expr s) (h : checkExpression d g strict c f = true)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ i, 0 ≤ (g i).value x) (hs : ∀ i, strict i = true → 0 < (g i).value x) :
    0 < f.value x := by
  simp only [checkExpression, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hM,hR⟩,hW⟩,hA⟩,hId⟩ := h
  have hM' := positive_of_coefficients c.multiplier hM x hx
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] at hM'
  have hId' := SectionExpression.value_eq_of_check d _ _ hId x
  let w := fun p : Term s × Fin n => termValue x p.1 * (g p.2).value x
  have hterm (t : Term s) (ht : 0 ≤ t.coefficient) : 0 ≤ termValue x t :=
    mul_nonneg (by exact_mod_cast ht) (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _)
  have hW' (p : Term s × Fin n) (hp : p ∈ c.weighted) : 0 ≤ w p :=
    mul_nonneg (hterm p.1 (hW p hp)) (hg p.2)
  have hS (z : ℝ) (hz : z ∈ c.weighted.map w) : 0 ≤ z := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    exact hW' p hp
  have hR' (z : ℝ) (hz : z ∈ c.remainder.map (termValue x)) : 0 ≤ z := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    exact hterm t (hR t ht)
  have hright : (right g c).value x = value x c.remainder + (c.weighted.map w).sum := by
    simp [right, Expr.value, value_sumExpr, List.map_map, Function.comp_def,
      w, weightedExpr, value, termValue]
  have ha : (∃ t ∈ c.remainder, 0 < t.coefficient ∧ ∀ i, t.powers i = 0) ∨
      ∃ p ∈ c.weighted, (0 < p.1.coefficient ∧ ∀ i, p.1.powers i = 0) ∧ strict p.2 = true := by
    simpa only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, isConstant, decide_eq_true_eq] using hA
  have hp : 0 < (right g c).value x := by
    rw [hright]
    rcases ha with ⟨t,ht,htc,htp⟩ | ⟨p,hp,⟨hpc,hpp⟩,hps⟩
    · rw [value_eq_sum]
      exact add_pos_of_pos_of_nonneg
        (sum_pos_of_mem _ hR' (List.mem_map_of_mem ht) (term_pos x t htc htp))
        (List.sum_nonneg hS)
    · exact add_pos_of_nonneg_of_pos (value_nonneg x hx _ hR)
        (sum_pos_of_mem _ hS (List.mem_map_of_mem hp) (mul_pos (term_pos x p.1 hpc hpp) (hs p.2 hps)))
  rw [← hId'] at hp
  exact (mul_pos_iff_of_pos_left hM').1 hp

/-- The untransformed factor inherits the positivity of the checked expression. -/
theorem factor_pos (d : ℕ) (g : Fin n → Expr s) (strict : Fin n → Bool)
    (c : Certificate s n) (h : check d g strict c = true)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ i, 0 ≤ (g i).value x) (hs : ∀ i, strict i = true → 0 < (g i).value x) :
    0 < value x c.factor :=
  expression_pos d g strict c (.table c.factor) h x hx hg hs

/-- Verify the complete section as a product of checked positive factors. -/
theorem product_pos (d : ℕ) (g : Fin n → Expr s) (strict : Fin n → Bool)
    (q : List (Term s)) (rows : List (Certificate s n))
    (hprod : SectionFactorization.check 3 q (rows.map Certificate.factor) = true)
    (hrows : rows.all (check d g strict) = true)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ i, 0 ≤ (g i).value x) (hs : ∀ i, strict i = true → 0 < (g i).value x) :
    0 < value x q := by
  rw [SectionFactorization.value_product_of_check 3 _ _ hprod]
  apply List.prod_pos
  intro v hv
  rw [List.map_map] at hv
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
  exact factor_pos d g strict c (List.all_eq_true.mp hrows c hc) x hx hg hs

end OMA.MDO4.FiveChamberCertificate
