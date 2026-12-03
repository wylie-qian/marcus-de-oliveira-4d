import MDO4.PrincipalClosedDonors
import MDO4.FiveSubfaceFourth
import MDO4.CompactOrdinarySigns
import MDO4.GaleNumeratorBudget
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GaleNumeratorSectionSixPeelingData
import MDO4.GalePeelingCheck
import MDO4.SectionSupportTable

/-! The closed principal-free support with axes 3, 4, 7, 8, 9, and 11. -/
namespace OMA.MDO4.PrincipalRow98Cover

open BudgetSymmetry (BudgetOn)
open SectionSupportTable (activeSet)
open SixSectionData (axes terms)
open GaleNumeratorSection.Six (boundsCheck identity_of_subset_checks)
open GaleNumeratorSection.Six.Peeling (comparisonCheck)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds : boundsCheck 98 = true := by decide +kernel

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparison (r : Fin 2) : comparisonCheck 98 r = true := by
  fin_cases r <;> decide +kernel

private theorem identity :
    GaleNumeratorBudget.SectionIdentity (axes 98) (fun x => SectionPolynomial.value x (terms 98)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 98 bounds _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison

/-- All coefficient supports contained in the specified six-axis face satisfy the unitary budget. -/
theorem budget (S : Finset (Fin 13)) (hs : S ⊆ ({3,4,7,8,9,11} : Finset (Fin 13))) : BudgetOn S := by
  have he : activeSet (axes 98) = ({3,4,7,8,9,11} : Finset (Fin 13)) := by decide +kernel
  rw [← he] at hs
  exact GaleNumeratorBudget.budgetOn_of_positive_terms (axes 98) hs (terms 98) identity
    CompactOrdinarySigns.assembly.OMA.MDO4.CompactCheckedStraight3.row98_pos

end OMA.MDO4.PrincipalRow98Cover
