import MDO4.CompactBudgetCosts
import MDO4.RecursiveRadixValue
import MDO4.RecursiveSectionProgram

/-! Reuse checked proper divisors and budget generators across a family of sections. -/
namespace OMA.MDO4.RecursiveSectionCatalog

open SectionPolynomial (Term value)
open SectionFactorBudget (PositiveOnBudget)
open CheckedGenerator (Donor Spec)
open RecursiveSectionProgram (Prefix Easy Tail Weights donor)

structure DonorBook (s : ℕ) where
  count : ℕ
  get : Fin count → Donor s
  positive : ∀ i, PositiveOnBudget (get i).axes (get i).terms

abbrev Library := (s : ℕ) → DonorBook s

def empty (s : ℕ) : DonorBook s := ⟨0, Fin.elim0, fun i => Fin.elim0 i⟩

variable {s n k : ℕ}

/-- A source row and the indices of its selected factors. -/
structure Choice (n : ℕ) where
  row : Fin n
  factors : List ℕ

def checkChoice (terms : Fin n → List (Term s)) (initial : Fin n → Prefix s) (c : Choice n) : Bool :=
  let q := terms c.row
  let p := donor q (initial c.row) c.factors
  RecursiveFactorValue.check 3 8 q [p] && decide (0 < value (fun _ : Fin s => (0 : ℤ)) p)

/-- Certify every available divisor with one factorization/ray lemma. -/
def book (axes : Fin n → Fin s ↪ Fin 13) (terms : Fin n → List (Term s))
    (initial : Fin n → Prefix s) (choice : Fin k → Choice n)
    (hsection : ∀ j, PositiveOnBudget (axes j) (terms j))
    (hchoice : ∀ i, checkChoice terms initial (choice i) = true) : DonorBook s where
  count := k
  get i := ⟨axes (choice i).row, donor (terms (choice i).row) (initial (choice i).row) (choice i).factors⟩
  positive i := by
    have h := hchoice i
    simp only [checkChoice, Bool.and_eq_true, decide_eq_true_eq] at h
    exact RecursiveSectionProgram.donor_pos _ _ _ _ (hsection (choice i).row) h.1 h.2

/-- Syntax for checked geometric costs, physical donor embeddings and products. -/
inductive Guard (lib : Library) (s : ℕ)
  | basic (spec : Spec s)
  | face {m : ℕ} (r : Fin 24) (embedding : Fin m → Fin s) (donor : Fin (lib m).count)
  | cff (spectral : Bool) (r : Fin 24) (embedding : Fin 3 → Fin s)
  | product (a b : Guard lib s)

variable {lib : Library}

def Guard.spec : Guard lib s → Spec s
  | .basic g => g
  | .face r f i => .lift r f ((lib _).get i)
  | .cff t _ f => CompactBudgetCosts.cffSpec t f
  | .product a b => .product a.spec b.spec

private def primitiveSpec : Spec s → Bool
  | .slack .. | .star .. | .square .. | .dcf .. | .dff .. | .ccf .. => true
  | _ => false

def Guard.check (axes : Fin s ↪ Fin 13) : Guard lib s → Bool
  | .basic g => primitiveSpec g
  | .face .. => true
  | .cff _ r f => decide (∀ i, ContactOrbitData.axis r (SixCrossedCosts.cffLabels i) = axes (f i))
  | .product a b => a.check axes && b.check axes

theorem Guard.proof (axes : Fin s ↪ Fin 13) (g : Guard lib s) (h : g.check axes = true) :
    g.spec.Proof axes := by
  induction g with
  | basic g => cases g <;> simp [Guard.check, Guard.spec, primitiveSpec, Spec.Proof] at *
  | face r f i => exact (lib _).positive i
  | cff t r f => exact CompactBudgetCosts.cff_proof axes t r f (of_decide_eq_true h)
  | product a b ha hb =>
    change (a.check axes && b.check axes) = true at h
    simp only [Bool.and_eq_true] at h
    exact ⟨ha h.1, hb h.2⟩

structure Combination (lib : Library) (s k : ℕ) where
  guards : Fin k → Guard lib s
  weights : Weights s k
  commonFactors : List (List (Term s))
  degrees : Fin s → ℕ
  bits : ℕ

def Combination.tail (c : Combination lib s k) : Tail s :=
  .cone (fun i => (c.guards i).spec) c.weights

def Combination.check (axes : Fin s ↪ Fin 13) (c : Combination lib s k) : Bool :=
  decide (∀ i, (c.guards i).check axes = true)

theorem Combination.input (axes : Fin s ↪ Fin 13) (c : Combination lib s k) (h : c.check axes = true) :
    c.tail.Input axes :=
  fun i => (c.guards i).proof axes (of_decide_eq_true h i)

def Combination.certificate (c : Combination lib s k) (q : List (Term s)) :
    CompactChamberTable.Certificate s k :=
  ⟨q, CompactChamberTable.constTable c.weights.multiplier, c.weights.weights,
    c.commonFactors, c.weights.anchor, c.degrees, c.bits⟩

private def Combination.packedCheckOriginal (axes : Fin s ↪ Fin 13) (q : List (Term s))
    (c : Combination lib s k) : Bool :=
  c.check axes && CheckedGenerator.check axes (fun i => (c.guards i).spec) (c.certificate q)

def Combination.packedCheck (axes : Fin s ↪ Fin 13) (q : List (Term s))
    (c : Combination lib s k) : Bool :=
  let allSpecs := fun i => (c.guards i).spec
  let cert := c.certificate q
  let positive := SectionSupportTable.positiveCoefficients
  let weight := fun i => cert.commonFactors.foldr
    (fun f rest => SectionExpression.Expr.mul (.table f) rest) (.table (cert.weights i))
  c.check axes && (decide (∀ i, (allSpecs i).compatible axes = true) &&
  positive cert.multiplier && -- The remaining parentheses match `checkExpression` below.
  (cert.commonFactors.all positive &&
    (decide (∀ i, (cert.weights i).all (fun t => decide (0 ≤ t.coefficient)) = true) &&
      (decide (0 ≤ cert.anchor) &&
        ((decide (0 < cert.anchor) || decide (∃ i, (allSpecs i).strict = true ∧ positive (cert.weights i) = true)) &&
          RecursiveRadixValue.check cert.degrees cert.bits (CompactChamberCertificate.remainder
            (.table q) (.table cert.multiplier) weight (fun i => (allSpecs i).expression) cert.anchor))))))

private theorem Combination.packedCheck_eq (axes : Fin s ↪ Fin 13) (q : List (Term s))
    (c : Combination lib s k) : c.packedCheck axes q = c.packedCheckOriginal axes q := by
  simp only [Combination.packedCheck, Combination.packedCheckOriginal, RecursiveRadixValue.check_eq]
  simp only [CheckedGenerator.check, CompactChamberTable.check, CompactChamberTable.checkExpression, Bool.and_assoc]
  rfl

theorem Combination.packedPositive (axes : Fin s ↪ Fin 13) (q : List (Term s))
    (c : Combination lib s k) (h : c.packedCheck axes q = true) : PositiveOnBudget axes q := by
  rw [Combination.packedCheck_eq] at h
  simp only [Combination.packedCheckOriginal, Combination.check, CheckedGenerator.check,
    Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hguards, hcompat, hcert⟩ := h
  intro U x hx hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  refine CompactChamberTable.section_pos _ _ _ hcert x hx ?_ ?_
  · intro i
    let g := (c.guards i).spec
    have hv := (CheckedGenerator.certify axes g (hcompat i) ((c.guards i).proof axes (hguards i))).sound
      U x hx hc
    change (if g.strict = true then 0 < g.expression.value x else 0 ≤ g.expression.value x) at hv
    by_cases hi : g.strict = true
    · rw [if_pos hi] at hv
      exact hv.le
    · simpa only [if_neg hi] using hv
  · intro i hi
    let g := (c.guards i).spec
    have hv := (CheckedGenerator.certify axes g (hcompat i) ((c.guards i).proof axes (hguards i))).sound
      U x hx hc
    change (if g.strict = true then 0 < g.expression.value x else 0 ≤ g.expression.value x) at hv
    change g.strict = true at hi
    rw [if_pos hi] at hv
    exact hv

/-- An elementary sign, a direct combination, or a combination for the last factor. -/
inductive Rule (lib : Library) (s : ℕ)
  | elementary (e : Easy s)
  | direct {k : ℕ} (c : Combination lib s k)
  | factored {k : ℕ} (initial : Prefix s) (c : Combination lib s k)

def Rule.check (axes : Fin s ↪ Fin 13) (q : List (Term s)) : Rule lib s → Bool
  | .elementary e => e.check axes q
  | .direct c => c.packedCheck axes q
  | .factored p c => c.check axes && RecursiveSectionProgram.check axes q p c.tail

/-- A checked rule establishes the actual unitary budget sign on the closed coordinate orthant. -/
theorem Rule.positive (axes : Fin s ↪ Fin 13) (q : List (Term s)) (r : Rule lib s)
    (h : r.check axes q = true) : PositiveOnBudget axes q := by
  cases r with
  | elementary e => exact e.positive axes q h
  | direct c => exact c.packedPositive axes q h
  | factored p c =>
    change (c.check axes && RecursiveSectionProgram.check axes q p c.tail) = true at h
    simp only [Bool.and_eq_true] at h
    exact RecursiveSectionProgram.positive axes q p c.tail h.2 (c.input axes h.1)

end OMA.MDO4.RecursiveSectionCatalog
