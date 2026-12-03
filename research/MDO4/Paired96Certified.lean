import MDO4.Paired96Signs
import MDO4.Paired96Budget

/-! The entire three-singleton section under its genuine CCF budget. -/
namespace OMA.MDO4.Paired96Certified

open BudgetSymmetry (BudgetOn)
open GaleNumeratorBudget (SectionIdentity)
open SixRow96Radial (axes terms)

/-- Any support contained in the six axes of section 96 passes its genuine unitary budget. -/
theorem budgetOn (hid : SectionIdentity axes (fun y => SectionPolynomial.value y terms))
    {S : Finset (Fin 13)} (hS : S ⊆ Finset.univ.map axes) : BudgetOn S :=
  Paired96Budget.budgetOn_of_charts Paired96Signs.monotone hid hS

end OMA.MDO4.Paired96Certified
