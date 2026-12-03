import MDO4.FourFactorTables
import MDO4.GaleFastSectionDecode

/-! Use the existing factorizations to construct the fourteen four-axis coefficient tables. -/
namespace OMA.MDO4.FourFactoredTable
open FourFactorTables (factorIndex)
open SectionPolynomial (Term)

/-- The balanced code of one of the known factored four-variable polynomials. -/
def sectionRadix (t : Fin 14) : ℤ :=
  let x := GaleSectionValue.point 4
  FourAxisFactors.factoredPolynomial t (x 0) (x 1) (x 2) (x 3)

/-- The position of the factored formula when the section has one. -/
def factorFor : Fin 40 → Option (Fin 14) := ![some 0, some 1, none, none, none, none, some 2, none, none, none, some 3, none, none, none, some 4, none, none, some 5, some 6, none, none, some 7, none, none, none, some 8, none, none, some 9, none, none, some 10, none, none, none, none, some 11, some 12, some 13, none]

def terms : Fin 40 → List (SectionPolynomial.Term 4) :=
  fun j => match factorFor j with
    | some t => GaleFastSectionDecode.fromRadix 4 (sectionRadix t)
    | none => GaleFastSectionDecode.table (FourSectionData.axes j)

private theorem factorFor_index : ∀ t, factorFor (factorIndex t) = some t := by
  decide +kernel

theorem factor_table_eq (t : Fin 14) :
    terms (factorIndex t) = GaleFastSectionDecode.fromRadix 4 (sectionRadix t) := by
  simp only [terms, factorFor_index]

/-- Compare ordered sparse terms, including the exponent at each coordinate. -/
def equalTerms {s : ℕ} : List (Term s) → List (Term s) → Bool
  | [], [] => true
  | a::l,b::r => decide (a.coefficient=b.coefficient) &&
    (decide (∀ i, a.powers i=b.powers i) && equalTerms l r)
  | _,_ => false

theorem equal_of_check {s : ℕ} (l r : List (Term s)) (h : equalTerms l r = true) : l=r := by
  induction l generalizing r with
  | nil => cases r <;> simp_all [equalTerms]
  | cons a l ih =>
    cases r with
    | nil => simp [equalTerms] at h
    | cons b r =>
      simp only [equalTerms,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨hc,he,ht⟩ := h
      have eqn : a=b := by
        cases a
        cases b
        congr 1
        exact funext he
      rw [eqn,ih r ht]


set_option maxRecDepth 64000
set_option maxHeartbeats 24000000

/-- Formula decoding leaves every original ordered list of coefficients unchanged on these rows. -/
theorem original (t : Fin 14) : terms (factorIndex t) = FourSectionData.terms (factorIndex t) := by
  fin_cases t <;> apply equal_of_check <;> decide +kernel

end OMA.MDO4.FourFactoredTable
