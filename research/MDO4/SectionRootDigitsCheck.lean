import MDO4.SectionRootDigits
import MDO4.FourSectionData
import MDO4.SixSectionData

/-! Direct kernel checks of the source-free matching table at four and six active axes. -/
namespace OMA.MDO4.SectionRootDigitsCheck

open SectionPolynomial (Term)
open SectionRootDigits (table)

private def equalTerms {s : ℕ} : List (Term s) → List (Term s) → Bool
  | [], [] => true
  | a::l,b::r => decide (a.coefficient=b.coefficient) &&
    (decide (∀ i, a.powers i=b.powers i) && equalTerms l r)
  | _,_ => false

private theorem equal_of_check {s : ℕ} (l r : List (Term s)) (h : equalTerms l r = true) : l=r := by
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

set_option maxRecDepth 96000 in
set_option maxHeartbeats 0 in
theorem four_zero : table (FourSectionData.axes 0) = FourSectionData.terms 0 :=
  equal_of_check _ _ (by decide +kernel)

set_option maxRecDepth 96000 in
set_option maxHeartbeats 0 in
theorem six_five : table (SixSectionData.axes 5) = SixSectionData.terms 5 :=
  equal_of_check _ _ (by decide +kernel)

end OMA.MDO4.SectionRootDigitsCheck
