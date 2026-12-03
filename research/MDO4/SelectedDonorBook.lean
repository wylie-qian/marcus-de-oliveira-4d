import MDO4.RecursiveSectionCatalog

/-! A divisor catalog requires signs for the selected donor rows. -/
namespace OMA.MDO4.SelectedDonorBook

open RecursiveSectionCatalog (DonorBook)
open SectionFactorBudget (PositiveOnBudget)
open SectionPolynomial (Term value)

variable {s n k : ℕ}

def check (terms : Fin n → List (Term s)) (source : Fin k → Fin n)
    (divisors : Fin k → List (Term s)) (i : Fin k) : Bool :=
  RecursiveFactorValue.check 3 8 (terms (source i)) [divisors i] &&
    decide (0 < value (fun _ : Fin s => (0 : ℤ)) (divisors i))

/-- Verify each stored divisor before using its terms in different conic combinations. -/
def book (axes : Fin n → Fin s ↪ Fin 13) (terms : Fin n → List (Term s))
    (source : Fin k → Fin n) (divisors : Fin k → List (Term s))
    (selected : Finset (Fin n))
    (hselected : ∀ i, source i ∈ selected)
    (hsign : ∀ j ∈ selected, PositiveOnBudget (axes j) (terms j))
    (hchoice : ∀ i, check terms source divisors i = true) : DonorBook s where
  count := k
  get i := ⟨axes (source i), divisors i⟩
  positive i := by
    have h := hchoice i
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact RecursiveFactorValue.positive_divisor _ 8 _ _ (hsign _ (hselected i)) h.1 h.2

end OMA.MDO4.SelectedDonorBook
