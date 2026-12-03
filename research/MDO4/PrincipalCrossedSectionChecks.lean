import MDO4.GaleNumeratorBudget
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GaleNumeratorSectionSixPeelingData
import MDO4.GalePeelingCheck
import MDO4.SectionSupportTable

/-! Local signed numerator checks for any selected six-axis section. -/
namespace OMA.MDO4.PrincipalCrossedSectionChecks

open BudgetSymmetry (BudgetOn)
open GaleNumeratorBudget (SectionIdentity)
open GaleNumeratorSection.Six (boundsCheck identity_of_subset_checks)
open GaleNumeratorSection.Six.Peeling (comparisonCheck)
open SectionFactorBudget (PositiveOnBudget)
open SectionSupportTable (activeSet)
open SixSectionData (axes terms)

private theorem last_weight_zero (i : Fin 2) : GalePeelingCheck.weights i (Fin.last 6) = 0 := by
  fin_cases i <;> decide +kernel

theorem identity (j : Fin 103) (hb : boundsCheck j = true) (hc : ∀ i, comparisonCheck j i = true) :
    SectionIdentity (axes j) (fun x => SectionPolynomial.value x (terms j)) :=
  identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets last_weight_zero j hb hc

theorem closed (j : Fin 103) (hb : boundsCheck j = true) (hc : ∀ i, comparisonCheck j i = true)
    (hp : PositiveOnBudget (axes j) (terms j)) {S : Finset (Fin 13)} (hS : S ⊆ activeSet (axes j)) :
    BudgetOn S :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes j) hS (terms j) (identity j hb hc) hp

end OMA.MDO4.PrincipalCrossedSectionChecks
