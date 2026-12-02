import MDO4.CompactChamberTable
import MDO4.SixChamberStar

/-! The polynomial and its strict sign under a genuine unitary budget share one certificate. -/

namespace OMA.MDO4

open scoped BigOperators
open SpectralOrbit (Unitary4)
open SectionExpression (Expr)
open SectionPolynomial (Term)
open SectionFactorBudget (PositiveOnBudget)
open BlockGapCoordinates (ordinaryCost expectation exceptional)

variable {s m n : ℕ}

private abbrev OnBudget (axes : Fin s ↪ Fin 13) (P : (Fin s → ℝ) → Prop) : Prop :=
  ∀ (U : Unitary4) (x : Fin s → ℝ), (∀ i, 0 ≤ x i) →
    (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional → P x

/-- A generator records its exact expression and whether the genuine budget makes it strict. -/
structure CheckedGenerator (axes : Fin s ↪ Fin 13) where
  expression : Expr s
  strict : Bool
  sound : OnBudget axes (fun x => if strict = true then 0 < expression.value x else 0 ≤ expression.value x)

namespace CheckedGenerator

open FiveChamberGenerators (differenceSquare differenceSquare_nonneg slack slack_pos
  dcf dcfLabels dcf_nonneg crossed dffLabels dff_pos ccfLabels ccf_pos lift_pos)
open SixChamberStar (star star_pos)
open ContactOrbitData (axis)
open SectionEmbedding (liftTable)

/-- A donor's axis labels and terms are computational data. Its proof is supplied separately. -/
structure Donor (m : ℕ) where
  axes : Fin m ↪ Fin 13
  terms : List (Term m)

/-- The source data shared by the coefficient check and the budget proof. -/
inductive Spec (s : ℕ) where
  | slack (i j : Fin s)
  | star (i j k : Fin s)
  | square (i j : Fin s) (a b : ℤ)
  | lift {m : ℕ} (r : Fin 24) (f : Fin m → Fin s) (donor : Donor m)
  | dcf (r : Fin 24) (f : Fin 3 → Fin s)
  | dff (r : Fin 24) (f : Fin 3 → Fin s)
  | ccf (r : Fin 24) (f : Fin 3 → Fin s)
  | product (a b : Spec s)
  | addNonnegative (g : Spec s) (terms : List (Term s))
  | explicit (expression : Expr s) (strict : Bool)

def Spec.expression : Spec s → Expr s
  | .slack i j => FiveChamberGenerators.slack i j
  | .star i j k => SixChamberStar.star i j k
  | .square i j a b => differenceSquare i j a b
  | .lift _ f d => .table (liftTable f d.terms)
  | .dcf _ f => FiveChamberGenerators.dcf f
  | .dff _ f | .ccf _ f => crossed f
  | .product a b => .mul a.expression b.expression
  | .addNonnegative g terms => .add g.expression (.table terms)
  | .explicit expr _ => expr

def Spec.strict : Spec s → Bool
  | .square .. | .dcf .. => false
  | .product a b => a.strict && b.strict
  | .addNonnegative g _ => g.strict
  | .explicit _ strict => strict
  | _ => true

/-- Check all geometry in the same finite budget coordinates as the expression. -/
def Spec.compatible (axes : Fin s ↪ Fin 13) : Spec s → Bool
  | .slack i j => decide ((axes i).val < 3 ∧ (axes j).val < 3 ∧ i ≠ j)
  | .star i j k => decide ((axes i).val < 3 ∧ (axes j).val < 3 ∧ (axes k).val < 3 ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k)
  | .lift r f d => decide (∀ i, axis r (d.axes i) = axes (f i))
  | .dcf r f => decide (∀ i, axis r (dcfLabels i) = axes (f i))
  | .dff r f => decide (∀ i, axis r (dffLabels i) = axes (f i))
  | .ccf r f => decide (∀ i, axis r (ccfLabels i) = axes (f i))
  | .product a b => a.compatible axes && b.compatible axes
  | .addNonnegative g terms => g.compatible axes && terms.all (fun t => decide (0 ≤ t.coefficient))
  | .square .. | .explicit .. => true

def Spec.Proof (axes : Fin s ↪ Fin 13) : Spec s → Prop
  | .lift _ _ d => PositiveOnBudget d.axes d.terms
  | .product a b => a.Proof axes ∧ b.Proof axes
  | .addNonnegative g _ => g.Proof axes
  | .explicit expr strict => OnBudget axes (fun x => if strict = true then 0 < expr.value x else 0 ≤ expr.value x)
  | _ => True

private def Spec.needsProof : Spec s → Bool
  | .lift .. | .product .. | .addNonnegative .. | .explicit .. => true
  | _ => false

/-- A tuple of proofs for the donors and explicit expressions in the listed order. -/
def proofs (axes : Fin s ↪ Fin 13) : List (Spec s) → Prop
  | [] => True
  | g :: gs => if g.needsProof then g.Proof axes ∧ proofs axes gs else proofs axes gs

private theorem proof_of_mem (axes : Fin s ↪ Fin 13) {gs : List (Spec s)}
    (h : proofs axes gs) (g : Spec s) (hg : g ∈ gs) : g.Proof axes := by
  induction gs with
  | nil => cases hg
  | cons b bs ih =>
    rw [proofs] at h
    by_cases hb : b.needsProof = true
    · rw [if_pos hb] at h
      rcases List.mem_cons.mp hg with rfl | hg
      · exact h.1
      · exact ih h.2 hg
    · rw [if_neg hb] at h
      rcases List.mem_cons.mp hg with rfl | hg
      · cases g <;> simp_all [Spec.needsProof, Spec.Proof]
      · exact ih h hg

private theorem injective {lower : Fin m ↪ Fin 13} {upper : Fin s ↪ Fin 13}
    {r : Fin 24} {f : Fin m → Fin s} (h : ∀ i, axis r (lower i) = upper (f i)) : Function.Injective f := by
  intro i j h'
  apply lower.injective
  apply (axis r).injective
  rw [h i, h j, h']

private theorem Spec.sound (axes : Fin s ↪ Fin 13) (g : Spec s) (h : g.compatible axes = true)
    (hp : g.Proof axes) : OnBudget axes
      (fun x => if g.strict = true then 0 < g.expression.value x else 0 ≤ g.expression.value x) := by
  intro U x hx hc
  induction g with
  | slack i j =>
    obtain ⟨hi, hj, hij⟩ := of_decide_eq_true h
    exact slack_pos U axes i j hi hj hij x hx hc
  | star i j k =>
    obtain ⟨hi, hj, hk, hij, hik, hjk⟩ := of_decide_eq_true h
    exact star_pos U axes i j k hi hj hk hij hik hjk x hx hc
  | square i j a b => exact differenceSquare_nonneg x i j a b
  | lift r f d =>
    have hmap : ∀ i, axis r (d.axes i) = axes (f i) := of_decide_eq_true h
    exact lift_pos U r d.axes axes f (injective hmap) hmap d.terms hp x hx hc
  | dcf r f =>
    have hmap : ∀ i, axis r (dcfLabels i) = axes (f i) := of_decide_eq_true h
    exact dcf_nonneg U axes r ⟨f, injective hmap⟩ hmap x hx hc
  | dff r f =>
    have hmap : ∀ i, axis r (dffLabels i) = axes (f i) := of_decide_eq_true h
    exact dff_pos U axes r ⟨f, injective hmap⟩ hmap x hx hc
  | ccf r f =>
    have hmap : ∀ i, axis r (ccfLabels i) = axes (f i) := of_decide_eq_true h
    exact ccf_pos U axes r ⟨f, injective hmap⟩ hmap x hx hc
  | product a b ihA ihB =>
    simp only [Spec.compatible, Bool.and_eq_true] at h
    have ha := ihA h.1 hp.1
    have hb := ihB h.2 hp.2
    cases sa : a.strict <;> cases sb : b.strict <;>
      simp [Spec.strict, Spec.expression, Expr.value, sa, sb] at ha hb ⊢
    · exact mul_nonneg ha hb
    · exact mul_nonneg ha hb.le
    · exact mul_nonneg ha.le hb
    · exact mul_pos ha hb
  | addNonnegative g terms ih =>
    simp only [Spec.compatible, Bool.and_eq_true] at h
    have hg := ih h.1 hp
    have hr := SectionPolynomial.value_nonneg x hx terms (by
      simpa only [List.all_eq_true, decide_eq_true_eq] using h.2)
    cases hs : g.strict
    · simp [hs] at hg
      simpa [Spec.strict, Spec.expression, Expr.value, hs] using add_nonneg hg hr
    · simp [hs] at hg
      simpa [Spec.strict, Spec.expression, Expr.value, hs] using add_pos_of_pos_of_nonneg hg hr
  | explicit _ _ => exact hp U x hx hc

def certify (axes : Fin s ↪ Fin 13) (g : Spec s) (h : g.compatible axes = true) (hp : g.Proof axes) :
    CheckedGenerator axes :=
  ⟨g.expression, g.strict, g.sound axes h hp⟩

def check (axes : Fin s ↪ Fin 13) (gs : Fin n → Spec s)
    (c : CompactChamberTable.Certificate s n) : Bool :=
  decide (∀ i, (gs i).compatible axes = true) &&
    CompactChamberTable.check (fun i => (gs i).expression) (fun i => (gs i).strict) c

theorem section_pos (axes : Fin s ↪ Fin 13) (gs : Fin n → Spec s)
    (c : CompactChamberTable.Certificate s n) (hc : check axes gs c = true) (hp : proofs axes (List.ofFn gs)) :
    PositiveOnBudget axes c.sectionTable := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hcompat, hcert⟩ := hc
  let cert (i : Fin n) := certify axes (gs i) (hcompat i)
    (proof_of_mem axes hp _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  intro U x hx hb
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  refine CompactChamberTable.section_pos _ _ _ hcert x hx ?_ ?_
  · intro i
    have h := (cert i).sound U x hx hb
    change (if (gs i).strict = true then 0 < (gs i).expression.value x
      else 0 ≤ (gs i).expression.value x) at h
    by_cases hs : (gs i).strict = true
    · rw [if_pos hs] at h
      exact h.le
    · simpa only [if_neg hs] using h
  · intro i hs
    have h := (cert i).sound U x hx hb
    change (if (gs i).strict = true then 0 < (gs i).expression.value x
      else 0 ≤ (gs i).expression.value x) at h
    simpa only [if_pos hs] using h

end CheckedGenerator

end OMA.MDO4
