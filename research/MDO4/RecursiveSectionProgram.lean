import MDO4.RecursiveFactorValue
import MDO4.RecursiveSparseSigns

/-! Reconstruct the residual factor and the coefficient remainder from a compact sign program. -/
namespace OMA.MDO4.RecursiveSectionProgram

open SectionFactorBudget (PositiveOnBudget)
open SectionPolynomial (Term value)
open SectionExpression (Expr)
open CheckedGenerator (Spec)

variable {s : ℕ}

/-- Decode a small sparse factor in the same base-four exponent order as the section. -/
def table (words : List (ℤ × ℕ)) : List (Term s) :=
  words.map fun (c,p) => ⟨c, fun i => (p / 4^(s-1-i.val)) % 4⟩

/-- The elementary tests for the factors removed before the computed quotient. -/
inductive Easy (s : ℕ)
  | coefficients
  | principal (i j : Fin s) (degree : ℕ)

def Easy.check (axes : Fin s ↪ Fin 13) (p : List (Term s)) : Easy s → Bool
  | .coefficients => SectionSupportTable.positiveCoefficients p
  | .principal i j d =>
    decide ((axes i).val < 3 ∧ (axes j).val < 3 ∧ i ≠ j) &&
      PrincipalSectionPositivity.check i [j] d p

theorem Easy.positive (axes : Fin s ↪ Fin 13) (p : List (Term s)) (e : Easy s)
    (h : e.check axes p = true) : PositiveOnBudget axes p := by
  cases e with
  | coefficients => exact fun _ x hx _ => SectionSupportTable.positive_of_coefficients _ h x hx
  | principal i j d =>
    simp only [Easy.check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hi,hj,hij⟩,hc⟩ := h
    exact fun U => PrincipalSectionPositivity.evaluate_pos_of_check U axes i [j] d p hi
      (fun k hk => (List.mem_singleton.mp hk).symm ▸ hj)
      (fun he => hij (List.mem_singleton.mp he)) (by simp) hc

abbrev Prefix (s : ℕ) := List (List (Term s) × Easy s)

def repeated (n : ℕ) (p : List (Term s)) (e : Easy s := .coefficients) : Prefix s :=
  List.replicate n (p,e)

/-- One packed division by the product of all supplied factors. -/
def residual (q : List (Term s)) (p : Prefix s) : List (Term s) :=
  RecursiveFactorValue.fromPacked 3 8 (RecursiveFactorValue.pack 3 8 q)
    ((p.map fun f => RecursiveFactorValue.pack 3 8 f.1).prod)

def factors (q : List (Term s)) (p : Prefix s) : List (List (Term s)) :=
  p.map Prod.fst ++ [residual q p]

/-- For coefficientwise positive initial factors, apply the cone directly to the full section. -/
def weightProduct (p : Prefix s) (w : List (Term s)) : List (Term s) :=
  CompactCoefficientExpressions.terms (.mul (.table w)
    (RecursiveSparseSigns.product (p.map Prod.fst)))

/-- A donor is a product of the selected reconstructed factors of a smaller section. -/
def donor (q : List (Term s)) (p : Prefix s) (indices : List ℕ) : List (Term s) :=
  let fs := (factors q p).toArray
  CompactCoefficientExpressions.terms <|
    indices.foldr (fun j rest => .mul (.table (fs[j]?.getD [])) rest) (.table (table [(1,0)]))

theorem donor_pos (axes : Fin s ↪ Fin 13) (q : List (Term s)) (p : Prefix s)
    (indices : List ℕ) (hq : PositiveOnBudget axes q)
    (h : RecursiveFactorValue.check 3 8 q [donor q p indices] = true)
    (hconstant : 0 < value (fun _ : Fin s => (0:ℤ)) (donor q p indices)) :
    PositiveOnBudget axes (donor q p indices) :=
  RecursiveFactorValue.positive_divisor axes 8 q _ hq h hconstant

/-- Only the integer weights and the anchor accompany a cone proof. -/
structure Weights (s k : ℕ) where
  multiplier : ℤ
  weights : Fin k → List (Term s)
  anchor : ℤ

inductive Tail (s : ℕ)
  | simple (e : Easy s)
  | cone {k : ℕ} (guards : Fin k → Spec s) (weights : Weights s k)

def Tail.check (axes : Fin s ↪ Fin 13) (p : List (Term s)) : Tail s → Bool
  | .simple e => e.check axes p
  | .cone g w => RecursiveSparseSigns.Cone.check axes p g w.weights w.multiplier w.anchor

def Tail.Input (axes : Fin s ↪ Fin 13) : Tail s → Prop
  | .simple _ => True
  | .cone g _ => ∀ i, (g i).Proof axes

theorem Tail.positive (axes : Fin s ↪ Fin 13) (p : List (Term s)) (t : Tail s)
    (h : t.check axes p = true) (hp : t.Input axes) : PositiveOnBudget axes p := by
  cases t with
  | simple e => exact e.positive axes p h
  | cone g w => exact RecursiveSparseSigns.Cone.positive axes p g w.weights w.multiplier w.anchor h hp

def check (axes : Fin s ↪ Fin 13) (q : List (Term s)) (p : Prefix s) (t : Tail s) : Bool :=
  RecursiveSparseSigns.checkProduct q (factors q p) &&
    p.all (fun w => w.2.check axes w.1) && t.check axes (residual q p)

/-- Exact factorization and computed-remainder checks certify the original section sign. -/
theorem positive (axes : Fin s ↪ Fin 13) (q : List (Term s)) (p : Prefix s) (t : Tail s)
    (h : check axes q p t = true) (ht : t.Input axes) : PositiveOnBudget axes q := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨hprod,hp⟩,hres⟩ := h
  intro U x hx hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial,
    RecursiveSparseSigns.value_product_of_check q (factors q p) hprod]
  apply List.prod_pos
  intro v hv
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hv
  have hpositive : PositiveOnBudget axes f := by
    rcases List.mem_append.mp hf with hm | hm
    · obtain ⟨c,hc',rfl⟩ := List.mem_map.mp hm
      exact c.2.positive axes c.1 (List.all_eq_true.mp hp _ hc')
    · exact (List.mem_singleton.mp hm).symm ▸ t.positive axes _ hres ht
  simpa only [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] using hpositive U x hx hc

end OMA.MDO4.RecursiveSectionProgram
