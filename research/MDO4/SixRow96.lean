import MDO4.SixRow96Budget
import MDO4.SixRow96Checks

/-! The three-singleton and three-crossed support passes the canonical unitary budget. -/
namespace OMA.MDO4.SixRow96

/-- Support budget on the six axes of the three-singleton, three-crossed section. -/
theorem budgetOn : BudgetSymmetry.BudgetOn ({3,4,5,8,9,11} : Finset (Fin 13)) :=
  SixRow96Budget.budgetOn_of_checked SixRow96Checks.checked

end OMA.MDO4.SixRow96
