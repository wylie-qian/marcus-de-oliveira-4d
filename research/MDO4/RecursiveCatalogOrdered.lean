import MDO4.CompactChamberOrdered
import MDO4.RecursiveSectionCatalog

/-! Use the shared guard catalog on two complementary weak orders. -/
namespace OMA.MDO4.RecursiveCatalogOrdered

open CheckedGenerator (Spec)
open SectionPolynomial (Term value)
open SectionFactorBudget (PositiveOnBudget)
open RecursiveSectionCatalog (Library Guard)

variable {lib : Library} {s k : ℕ}

structure Weights (s k : ℕ) where
  multiplier : List (Term s)
  coefficients : Fin k → List (Term s)
  anchor : ℤ
  box : Fin s → ℕ
  bits : ℕ

def Weights.certificate (w : Weights s k) (q : List (Term s)) : CompactChamberTable.Certificate s k :=
  ⟨q,w.multiplier,w.coefficients,[],w.anchor,w.box,w.bits⟩

def guardsCheck (axes : Fin s ↪ Fin 13) (g : Fin k → Guard lib s) : Bool :=
  decide (∀ i, (g i).check axes = true ∧ (g i).spec.compatible axes = true)

def check (large small : Fin s) (g : Fin k → Guard lib s) (w : Weights s k) (q : List (Term s)) : Bool :=
  CompactChamberOrdered.check large small (fun i => (g i).spec.expression)
    (fun i => (g i).spec.strict) (w.certificate q)

theorem section_pos (axes : Fin s ↪ Fin 13) (g : Fin k → Guard lib s)
    (hguard : guardsCheck axes g = true) (large small : Fin s) (hne : large ≠ small)
    (q : List (Term s)) (lo hi : Weights s k)
    (hl : check large small g lo q = true) (hh : check small large g hi q = true) :
    PositiveOnBudget axes q := by
  have hg : ∀ i, (g i).check axes = true ∧ (g i).spec.compatible axes = true :=
    of_decide_eq_true hguard
  intro U x hx hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  have hproperties (i : Fin k) :
      (if (g i).spec.strict = true then 0 < (g i).spec.expression.value x
       else 0 ≤ (g i).spec.expression.value x) :=
    (CheckedGenerator.certify axes (g i).spec (hg i).2 ((g i).proof axes (hg i).1)).sound U x hx hc
  have hweak (i : Fin k) : 0 ≤ (g i).spec.expression.value x := by
    have hp := hproperties i
    by_cases h : (g i).spec.strict = true
    · rw [if_pos h] at hp
      exact hp.le
    · simpa only [if_neg h] using hp
  have hstrict (i : Fin k) (h : (g i).spec.strict = true) : 0 < (g i).spec.expression.value x := by
    simpa only [if_pos h] using hproperties i
  rcases le_total (x small) (x large) with ho | ho
  · exact CompactChamberOrdered.section_pos large small hne _ _ _ hl x hx ho hweak hstrict
  · exact CompactChamberOrdered.section_pos small large hne.symm _ _ _ hh x hx ho hweak hstrict

end OMA.MDO4.RecursiveCatalogOrdered
