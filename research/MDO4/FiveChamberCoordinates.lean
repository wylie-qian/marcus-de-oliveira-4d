import MDO4.FiveChamberGenerators

/-! Exact one-coordinate substitutions and sign-preserving ordered chambers. -/

namespace OMA.MDO4.FiveChamberCoordinates

open scoped BigOperators
open SectionExpression (Expr)
open SectionPolynomial (Term value)
open FiveChamberCertificate (Certificate constant coordinate checkExpression)
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

variable {s n : ℕ}

def power (a : Expr s) : ℕ → Expr s
  | 0 => constant 1
  | k+1 => .mul (power a k) a

@[simp] theorem power_value {R : Type*} [CommRing R] (a : Expr s) (k : ℕ) (x : Fin s → R) :
    (power a k).value x = (a.value x)^k := by
  induction k with
  | zero => simp [power]
  | succ k ih => simp [power, Expr.value, ih, pow_succ]

private def stripPower (i : Fin s) (t : Term s) : Term s :=
  ⟨t.coefficient, Function.update t.powers i 0⟩

private theorem update_term_value {R : Type*} [CommRing R] (x : Fin s → R) (i : Fin s)
    (v : R) (t : Term s) :
    value (Function.update x i v) [t] = value x [stripPower i t] * v^t.powers i := by
  let J := (Finset.univ : Finset (Fin s)).erase i
  have hL : (∏ j, (Function.update x i v) j ^ t.powers j) = v^t.powers i * ∏ j ∈ J, x j^t.powers j := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hR : (∏ j, x j ^ (Function.update t.powers i 0) j) = ∏ j ∈ J, x j^t.powers j := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, pow_zero, one_mul]
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  simp only [value, stripPower, add_zero, hL, hR]
  ring

private def replaceTerm (i : Fin s) (a : Expr s) (t : Term s) : Expr s :=
  if t.powers i = 0 then .table [t]
  else .mul (.table [stripPower i t]) (power a (t.powers i))

private theorem replaceTerm_value {R : Type*} [CommRing R] (i : Fin s) (a : Expr s) (t : Term s)
    (x : Fin s → R) :
    (replaceTerm i a t).value x = value (Function.update x i (a.value x)) [t] := by
  by_cases h : t.powers i = 0
  · have he : stripPower i t = t := by
      cases t with
      | mk c p =>
        simp only [stripPower, Term.mk.injEq, true_and]
        funext j
        by_cases hj : j = i
        · subst j
          simpa [Function.update] using h.symm
        · rw [Function.update_of_ne hj]
    simp [replaceTerm, h, Expr.value, update_term_value, he]
  · simp [replaceTerm, h, Expr.value, update_term_value]

private def replaceTable (i : Fin s) (a : Expr s) : List (Term s) → Expr s
  | [] => constant 0
  | t :: l => .add (replaceTerm i a t) (replaceTable i a l)

private theorem replaceTable_value {R : Type*} [CommRing R] (i : Fin s) (a : Expr s) (l : List (Term s))
    (x : Fin s → R) :
    (replaceTable i a l).value x = value (Function.update x i (a.value x)) l := by
  induction l with
  | nil => simp [replaceTable, value]
  | cons t l ih => simp [replaceTable, Expr.value, replaceTerm_value, ih, value]

/-- Replace one variable throughout a signed arithmetic expression. -/
def replace (i : Fin s) (a : Expr s) : Expr s → Expr s
  | .table l => replaceTable i a l
  | .add b c => .add (replace i a b) (replace i a c)
  | .mul b c => .mul (replace i a b) (replace i a c)
  | .neg b => .neg (replace i a b)

theorem replace_value {R : Type*} [CommRing R] (i : Fin s) (a p : Expr s) (x : Fin s → R) :
    (replace i a p).value x = p.value (Function.update x i (a.value x)) := by
  induction p with
  | table l => exact replaceTable_value i a l x
  | add b c h₁ h₂ => simp [replace, Expr.value, h₁, h₂]
  | mul b c h₁ h₂ => simp [replace, Expr.value, h₁, h₂]
  | neg b hb => simp [replace, Expr.value, hb]

/-- Lowering a nonnegative coefficient preserves both the orthant and the strict actual cost. -/
theorem decrease_budget (U : Unitary4) (axes : Fin s ↪ Fin 13) (i : Fin s) (x : Fin s → ℝ)
    (hx : ∀ j, 0 ≤ x j) {v : ℝ} (hv : 0 ≤ v) (hle : v ≤ x i)
    (hc : (∑ j, x j * ordinaryCost (weight U) (axes j)) < -expectation (weight U) exceptional) :
    (∀ j, 0 ≤ Function.update x i v j) ∧
    (∑ j, Function.update x i v j * ordinaryCost (weight U) (axes j)) <
      -expectation (weight U) exceptional := by
  constructor
  · intro j
    by_cases h : j = i
    · subst j
      simpa [Function.update] using hv
    · simpa only [Function.update_of_ne h] using hx j
  · have h (j : Fin s) : Function.update x i v j ≤ x j := by
      by_cases h : j = i
      · subst j
        simpa [Function.update] using hle
      · rw [Function.update_of_ne h]
    exact (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (h j) (ordinaryCost_nonneg U _)).trans_lt hc

def ordered (large small : Fin s) (p : Expr s) : Expr s :=
  replace large (.add (coordinate large) (coordinate small)) p

private theorem ordered_value (large small : Fin s) (hne : large ≠ small) (p : Expr s)
    (x : Fin s → ℝ) :
    (ordered large small p).value (Function.update x large (x large-x small)) = p.value x := by
  rw [ordered, replace_value]
  simp only [Expr.value, FiveChamberCertificate.coordinate_value, Function.update_self,
    Function.update_of_ne hne.symm, sub_add_cancel]
  congr
  funext j
  by_cases h : j = large
  · subst j
    simp
  · simp [Function.update_of_ne h]

/-- A chamber replacing the larger coordinate by the smaller plus its excess
gives strict positivity of every factor with a checked cone identity. -/
theorem ordered_product_pos (large small : Fin s) (hne : large ≠ small)
    (d : ℕ) (g : Fin n → Expr s) (strict : Fin n → Bool) (q : List (Term s))
    (rows : List (Certificate s n))
    (hprod : SectionFactorization.check 3 q (rows.map Certificate.factor) = true)
    (hrows : rows.all (fun c => checkExpression d (fun i => ordered large small (g i)) strict c
      (ordered large small (.table c.factor))) = true)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) (horder : x small ≤ x large)
    (hg : ∀ i, 0 ≤ (g i).value x) (hs : ∀ i, strict i = true → 0 < (g i).value x) :
    0 < value x q := by
  let y := Function.update x large (x large-x small)
  have hy (i : Fin s) : 0 ≤ y i := by
    by_cases he : i = large
    · subst i
      simpa only [y, Function.update_self] using sub_nonneg.mpr horder
    · simpa only [y, Function.update_of_ne he] using hx i
  rw [SectionFactorization.value_product_of_check 3 _ _ hprod]
  apply List.prod_pos
  intro v hv
  rw [List.map_map] at hv
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
  have h := FiveChamberCertificate.expression_pos d _ strict c _
    (List.all_eq_true.mp hrows c hc) y hy
    (fun i => (ordered_value large small hne (g i) x).symm ▸ hg i)
    (fun i hi => (ordered_value large small hne (g i) x).symm ▸ hs i hi)
  simpa only [y, ordered_value large small hne, Expr.value, Function.comp_apply] using h

end OMA.MDO4.FiveChamberCoordinates
