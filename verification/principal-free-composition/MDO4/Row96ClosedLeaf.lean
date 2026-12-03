import MDO4.GaleNumeratorSectionSixBounds
import MDO4.GaleNumeratorSectionSixPeelingComparisons
import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import MDO4.PrincipalPairClosed
import MDO4.Paired96Certified
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GaleNumeratorSectionSixPeelingData
import MDO4.GalePeelingCheck

/-! The exact closed six-axis budget of the fourth many-singleton child. -/
namespace OMA.MDO4.Row96ClosedLeaf

open BudgetSymmetry (BudgetOn)
open SixSectionData (axes terms)
open GaleNumeratorSection.Six (boundsCheck identity_of_subset_checks)
open GaleNumeratorSection.Six.Peeling (comparisonCheck)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds : boundsCheck 96 = true := GaleNumeratorSection.Six.allBounds 96

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparison (r : Fin 2) : comparisonCheck 96 r = true := by
  exact GaleNumeratorSection.Six.Peeling.comparison_checked 96 r

private theorem identity :
    GaleNumeratorBudget.SectionIdentity (axes 96) (fun x => SectionPolynomial.value x (terms 96)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 96 bounds _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison

/-- All ordinary supports inside the row pass its genuine unitary test. -/
theorem budget (S : Finset (Fin 13)) (hs : S ⊆ ({3,4,5,8,9,11} : Finset (Fin 13))) : BudgetOn S := by
  have he : Finset.univ.map (axes 96) = ({3,4,5,8,9,11} : Finset (Fin 13)) := by decide +kernel
  rw [← he] at hs
  exact Paired96Certified.budgetOn identity hs

/-- The statement in the original permutation coordinates of the registry. -/
theorem certified :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 :=
  PrincipalPairClosed.rawClosed_of_budget budget

end OMA.MDO4.Row96ClosedLeaf
