import MDO4.CompactCheckedGenerators
import MDO4.CompactCoefficientExpressions

/-! Check small-degree factor products and remainders by exact sparse coefficient arithmetic. -/
namespace OMA.MDO4.RecursiveSparseSigns

open SectionPolynomial (Term value)
open SectionExpression (Expr)
open CompactCoefficientExpressions (terms value_terms)
open PrincipalSectionPositivity (mergeTerms value_mergeTerms)
open scoped BigOperators

variable {s : ℕ}

def normalize (l : List (Term s)) : List (Term s) :=
  (mergeTerms l).filter fun t => t.coefficient != 0

private theorem filter_value (l : List (Term s)) (x : Fin s → ℝ) :
    value x (l.filter fun t => t.coefficient != 0) = value x l := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.coefficient = 0 <;> simp [h, value, ih]

private theorem normalize_value (l : List (Term s)) (x : Fin s → ℝ) :
    value x (normalize l) = value x l :=
  (filter_value _ x).trans (value_mergeTerms x l)

def product (fs : List (List (Term s))) : Expr s :=
  fs.foldr (fun p rest => .mul (.table p) rest) (FiveChamberCertificate.constant 1)

private theorem product_value (fs : List (List (Term s))) (x : Fin s → ℝ) :
    (product fs).value x = (fs.map (value x)).prod := by
  induction fs with
  | nil => simp [product, FiveChamberCertificate.constant_value]
  | cons t ts ih =>
    change value x t * (product ts).value x = (value x t) * (ts.map (value x)).prod
    rw [ih]

private def code (t : Term s) : ℤ × List ℕ := (t.coefficient, List.ofFn t.powers)

private theorem code_injective : Function.Injective (code (s := s)) := by
  intro a b h
  cases a
  cases b
  simp only [code, Prod.mk.injEq, List.ofFn_inj] at h
  rcases h with ⟨rfl,rfl⟩
  rfl

def checkProduct (q : List (Term s)) (fs : List (List (Term s))) : Bool :=
  decide ((normalize q).map code = (normalize (terms (product fs))).map code)

theorem value_product_of_check (q : List (Term s)) (fs : List (List (Term s)))
    (h : checkProduct q fs = true) (x : Fin s → ℝ) :
    value x q = (fs.map (value x)).prod := by
  have he : normalize q = normalize (terms (product fs)) :=
    List.map_injective_iff.mpr code_injective (of_decide_eq_true h)
  rw [← product_value, ← value_terms, ← normalize_value q, he, normalize_value]

def checkNonnegative (e : Expr s) : Bool :=
  (normalize (terms e)).all fun t => decide (0 ≤ t.coefficient)

theorem nonnegative_of_check (e : Expr s) (h : checkNonnegative e = true)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ e.value x := by
  have hn := SectionPolynomial.value_nonneg x hx (normalize (terms e)) (by
    simpa only [checkNonnegative, List.all_eq_true, decide_eq_true_eq] using h)
  simpa only [normalize_value, value_terms] using hn

namespace Cone

open CheckedGenerator (Spec)
open SectionSupportTable (positiveCoefficients positive_of_coefficients)
open SectionFactorBudget (PositiveOnBudget)
open FiveChamberCertificate (constant constant_value)

variable {k : ℕ}

def check (axes : Fin s ↪ Fin 13) (p : List (Term s)) (g : Fin k → Spec s)
    (weights : Fin k → List (Term s)) (multiplier anchor : ℤ) : Bool :=
  decide (∀ i, (g i).compatible axes = true) &&
    decide (0 < multiplier ∧ 0 ≤ anchor) &&
    decide (∀ i, (weights i).all (fun t => decide (0 ≤ t.coefficient)) = true) &&
    decide (0 < anchor ∨ ∃ i, (g i).strict = true ∧ positiveCoefficients (weights i) = true) &&
    checkNonnegative (CompactChamberCertificate.remainder (.table p) (constant multiplier)
      (fun i => .table (weights i)) (fun i => (g i).expression) anchor)

theorem positive (axes : Fin s ↪ Fin 13) (p : List (Term s)) (g : Fin k → Spec s)
    (weights : Fin k → List (Term s)) (multiplier anchor : ℤ)
    (h : check axes p g weights multiplier anchor = true) (hp : ∀ i, (g i).Proof axes) :
    PositiveOnBudget axes p := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hmap,hm,ha⟩,hw⟩,hs⟩,hr⟩ := h
  intro U x hx hc
  have hg (i : Fin k) :=
    (CheckedGenerator.certify axes (g i) (hmap i) (hp i)).sound U x hx hc
  change 0 < SectionBudget.evaluate x (SectionPolynomial.polynomial p)
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  apply CompactChamberCertificate.factor_pos_of_remainder (.table p) (constant multiplier)
    (fun i => .table (weights i)) (fun i => (g i).expression) anchor x
  · rw [constant_value]
    exact_mod_cast hm
  · exact fun i => SectionPolynomial.value_nonneg x hx _ (hw i)
  · intro i
    have hi := hg i
    change (if (g i).strict = true then 0 < (g i).expression.value x
      else 0 ≤ (g i).expression.value x) at hi
    by_cases hi' : (g i).strict = true
    · rw [if_pos hi'] at hi
      exact hi.le
    · simpa only [if_neg hi'] using hi
  · exact ha
  · rcases hs with h | ⟨i,hg',hw'⟩
    · exact Or.inl h
    · refine Or.inr ⟨i,?_,?_⟩
      · simpa only [Expr.value, SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
          using positive_of_coefficients _ hw' x hx
      · have hi := hg i
        change (if (g i).strict = true then 0 < (g i).expression.value x
          else 0 ≤ (g i).expression.value x) at hi
        simpa only [if_pos hg'] using hi
  · exact nonnegative_of_check _ hr x hx

end Cone
end OMA.MDO4.RecursiveSparseSigns
