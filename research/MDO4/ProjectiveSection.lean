import MDO4.FiveChamberCoordinates

/-! Denominator-cleared changes of coordinates for signs of principal coefficient polynomials. -/
namespace OMA.MDO4.ProjectiveSection

open scoped BigOperators
open SectionExpression (Expr)
open SectionPolynomial (Term value)
open FiveChamberCertificate (constant)
open FiveChamberCoordinates (power)
variable {n : ℕ}

structure Chart (n : ℕ) where
  denominator : Expr n
  numerator : Fin n → Expr n

/-- The polynomial coordinates for a point on a chart, with a positive common denominator. -/
def Represents (c : Chart n) (x y : Fin n → ℝ) : Prop :=
  0 < c.denominator.value y ∧ ∀ i, (c.numerator i).value y = c.denominator.value y * x i

private def productExpr : List (Expr n) → Expr n
  | [] => constant 1
  | e :: es => .mul e (productExpr es)

private theorem productExpr_value (es : List (Expr n)) (y : Fin n → ℝ) :
    (productExpr es).value y = (es.map (fun p => p.value y)).prod := by
  induction es with
  | nil => simp [productExpr]
  | cons e es ih => simp only [productExpr, Expr.value, ih, List.map_cons, List.prod_cons]

private def substituted (c : Chart n) (D : ℕ) (t : Term n) : Expr n :=
  .mul (constant t.coefficient) (.mul
    (productExpr (List.ofFn fun i => power (c.numerator i) (t.powers i)))
    (power c.denominator (D-∑ i, t.powers i)))

private def transformed (c : Chart n) (D : ℕ) : List (Term n) → Expr n
  | [] => constant 0
  | t :: l => .add (substituted c D t) (transformed c D l)

private theorem term_identity (c : Chart n) (x y : Fin n → ℝ) (hc : Represents c x y)
    (D : ℕ) (t : Term n) (hd : ∑ i, t.powers i ≤ D) :
    (substituted c D t).value y =
      c.denominator.value y ^ D * ((t.coefficient : ℝ)*∏ i, x i ^ t.powers i) := by
  simp only [substituted, Expr.value, FiveChamberCertificate.constant_value, productExpr_value,
    List.map_ofFn, FiveChamberCoordinates.power_value, hc.2, mul_pow, Function.comp_def,
    List.prod_ofFn, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show c.denominator.value y ^ D =
    c.denominator.value y^(∑ i, t.powers i) * c.denominator.value y^(D-∑ i, t.powers i) from by
      rw [← pow_add, Nat.add_sub_of_le hd]]
  ring

private theorem identity (c : Chart n) (x y : Fin n → ℝ) (hc : Represents c x y)
    (D : ℕ) (l : List (Term n)) (hd : ∀ t ∈ l, ∑ i, t.powers i ≤ D) :
    (transformed c D l).value y = c.denominator.value y ^ D * value x l := by
  induction l with
  | nil => simp [transformed, value]
  | cons t l ih =>
    simp only [transformed, Expr.value, value, mul_add, term_identity c x y hc D t (hd _ List.mem_cons_self)]
    exact congrArg (_ + ·) (ih fun u hu => hd _ (List.mem_cons_of_mem _ hu))

/-- The degree-`D` homogeneous numerator after a common-denominator chart substitution. -/
def homogeneousNumerator (c : Chart n) (D : ℕ) (l : List (Term n)) : Expr n := transformed c D l

theorem homogeneousNumerator_value (c : Chart n) (x y : Fin n → ℝ) (hc : Represents c x y)
    (D : ℕ) (l : List (Term n)) (hd : ∀ t ∈ l, ∑ i, t.powers i ≤ D) :
    (homogeneousNumerator c D l).value y = c.denominator.value y ^ D * value x l :=
  identity c x y hc D l hd

def check (d D : ℕ) (c : Chart n) (l r : List (Term n)) : Bool :=
  l.all (fun t => decide (∑ i, t.powers i ≤ D)) &&
    SectionExpression.check d (transformed c D l) (.table r)

/-- A finite integer check proves the cleared identity at every represented real point. -/
theorem value_identity (d D : ℕ) (c : Chart n) (l r : List (Term n))
    (h : check d D c l r = true) (x y : Fin n → ℝ) (hc : Represents c x y) :
    c.denominator.value y ^ D * value x l = value y r := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rw [← identity c x y hc D l h.1]
  exact SectionExpression.value_eq_of_check d _ _ h.2 y

/-- Test the cleared numerator against a signed arithmetic expression on an interpolated grid. -/
def checkExpression (d D : ℕ) (c : Chart (n+1)) (q : ℕ) (l : List (Term (n+1))) (e : Expr (n+1)) : Bool :=
  l.all (fun t => decide (∑ i, t.powers i ≤ D)) &&
    SectionExpression.checkSlices d (.mul (constant (q : ℤ)) (transformed c D l)) e

theorem expression_identity (d D : ℕ) (c : Chart (n+1)) (q : ℕ) (l : List (Term (n+1))) (e : Expr (n+1))
    (h : checkExpression d D c q l e = true) (x y : Fin (n+1) → ℝ) (hc : Represents c x y) :
    (q : ℝ)*(c.denominator.value y^D*value x l) = e.value y := by
  simp only [checkExpression,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have he := SectionExpression.value_eq_of_checkSlices d _ _ h.2 y
  simpa only [Expr.value,FiveChamberCertificate.constant_value,Int.cast_natCast,identity c x y hc D l h.1] using he

/-- Nonnegative coefficients in a chart numerator suffice on the whole chart. -/
theorem nonneg (d D : ℕ) (c : Chart n) (l r : List (Term n)) (h : check d D c l r = true)
    (hr : ∀ t ∈ r, 0 ≤ t.coefficient) (x y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i) (hc : Represents c x y) :
    0 ≤ value x l :=
  (mul_nonneg_iff_of_pos_left (pow_pos hc.1 D)).mp
    ((value_identity d D c l r h x y hc).symm ▸ SectionPolynomial.value_nonneg y hy r hr)

/-- A positive constant in the chart numerator gives a strict sign even when some chart coordinates vanish. -/
theorem pos (d D : ℕ) (c : Chart n) (l r : List (Term n)) (h : check d D c l r = true)
    (hr : SectionSupportTable.positiveCoefficients r = true) (x y : Fin n → ℝ)
    (hy : ∀ i, 0 ≤ y i) (hc : Represents c x y) : 0 < value x l := by
  have hp := SectionSupportTable.positive_of_coefficients r hr y hy
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, ← value_identity d D c l r h x y hc] at hp
  exact (mul_pos_iff_of_pos_left (pow_pos hc.1 D)).mp hp

/-- Pack exponents as low radix digits and the nonnegative coefficient as the leading quotient. -/
def natTable (radix : ℕ) (codes : List ℕ) : List (Term n) :=
  codes.map fun z => ⟨((z/radix^n : ℕ) : ℤ),fun i => z/radix^i.val%radix⟩

theorem natTable_nonneg (radix : ℕ) (codes : List ℕ) : ∀ t ∈ natTable (n := n) radix codes, 0 ≤ t.coefficient := by
  intro t ht
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
  exact Int.natCast_nonneg _

/-- Choose a finite chart and use its denominator-cleared exact coefficient identity. -/
theorem chart_nonneg {k : ℕ} (charts : Fin k → Chart n) (d D radix : ℕ) (p : List (Term n))
    (codes : Fin k → List ℕ) (h : ∀ j, check d D (charts j) p (natTable radix (codes j)) = true)
    (x : Fin n → ℝ) (cover : ∃ j y, (∀ i, 0 ≤ y i) ∧ Represents (charts j) x y) : 0 ≤ value x p := by
  obtain ⟨j,y,hy,hrep⟩ := cover
  exact nonneg d D _ p _ (h j) (natTable_nonneg _ _) x y hy hrep

/-- The chart polynomials can have different constant terms; every chart includes its own strict check. -/
theorem chart_pos {k : ℕ} (charts : Fin k → Chart n) (d D radix : ℕ) (p : List (Term n))
    (codes : Fin k → List ℕ) (h : ∀ j, check d D (charts j) p (natTable radix (codes j)) = true)
    (hz : ∀ j, SectionSupportTable.positiveCoefficients (natTable (n := n) radix (codes j)) = true)
    (x : Fin n → ℝ) (cover : ∃ j y, (∀ i, 0 ≤ y i) ∧ Represents (charts j) x y) : 0 < value x p := by
  obtain ⟨j,y,hy,hrep⟩ := cover
  exact pos d D _ p _ (h j) (hz j) x y hy hrep

end OMA.MDO4.ProjectiveSection
