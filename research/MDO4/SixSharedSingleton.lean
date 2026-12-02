import MDO4.SharedSingletonSection
import MDO4.SixKroneckerValue
import MDO4.SharedSingletonSign00
import MDO4.SharedSingletonSign01
import MDO4.SharedSingletonSign02
import MDO4.SharedSingletonSign03
import MDO4.SharedSingletonSign04
import MDO4.SharedSingletonSign05
import MDO4.SharedSingletonSign06
import MDO4.SharedSingletonSign07
import MDO4.SharedSingletonSign08
import MDO4.SharedSingletonSign09
import MDO4.SharedSingletonSign10
import MDO4.SharedSingletonSign11
import MDO4.SharedSingletonSign12
import MDO4.SharedSingletonSign13
import MDO4.SharedSingletonSign14
import MDO4.SharedSingletonSign15
import MDO4.SharedSingletonSign16
import MDO4.SharedSingletonSign17
import MDO4.SharedSingletonSign18
import MDO4.SharedSingletonSign19
import MDO4.SharedSingletonSign20
import MDO4.SharedSingletonSign21
import MDO4.SharedSingletonSign22
import MDO4.SharedSingletonSign23
import MDO4.SharedSingletonSign24
import MDO4.SharedSingletonSign25
import MDO4.SharedSingletonSign26

/-! Strict positivity in the interior of the genuine six-axis support in row 5. -/
namespace OMA.MDO4.SixSharedSingleton

private theorem charts (o sh b) : SharedSingletonChart.Signs o sh b :=
  match o,sh,b with
  | .abc,.smallOne,.low => SharedSingletonSign00.signs
  | .abc,.smallOne,.middle => SharedSingletonSign01.signs
  | .abc,.smallOne,.high => SharedSingletonSign02.signs
  | .abc,.smallTwo,.low => SharedSingletonSign03.signs
  | .abc,.smallTwo,.middle => SharedSingletonSign04.signs
  | .abc,.smallTwo,.high => SharedSingletonSign05.signs
  | .abc,.large,.low => SharedSingletonSign06.signs
  | .abc,.large,.middle => SharedSingletonSign07.signs
  | .abc,.large,.high => SharedSingletonSign08.signs
  | .acb,.smallOne,.low => SharedSingletonSign09.signs
  | .acb,.smallOne,.middle => SharedSingletonSign10.signs
  | .acb,.smallOne,.high => SharedSingletonSign11.signs
  | .acb,.smallTwo,.low => SharedSingletonSign12.signs
  | .acb,.smallTwo,.middle => SharedSingletonSign13.signs
  | .acb,.smallTwo,.high => SharedSingletonSign14.signs
  | .acb,.large,.low => SharedSingletonSign15.signs
  | .acb,.large,.middle => SharedSingletonSign16.signs
  | .acb,.large,.high => SharedSingletonSign17.signs
  | .bac,.smallOne,.low => SharedSingletonSign18.signs
  | .bac,.smallOne,.middle => SharedSingletonSign19.signs
  | .bac,.smallOne,.high => SharedSingletonSign20.signs
  | .bac,.smallTwo,.low => SharedSingletonSign21.signs
  | .bac,.smallTwo,.middle => SharedSingletonSign22.signs
  | .bac,.smallTwo,.high => SharedSingletonSign23.signs
  | .bac,.large,.low => SharedSingletonSign24.signs
  | .bac,.large,.middle => SharedSingletonSign25.signs
  | .bac,.large,.high => SharedSingletonSign26.signs

theorem evaluate_pos (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i)
    (hc : SharedSingletonBudget.Budget U x) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (SixSectionData.terms 5)) :=
  SharedSingletonSection.evaluate_pos_of_charts charts U x hx hc

/-- The shared singleton and the two principal restrictions give the required unitary budget. -/
theorem budgetOn : BudgetSymmetry.BudgetOn (SectionSupportTable.activeSet (SixSectionData.axes 5)) :=
  SectionBudget.budgetOn_of_interior_square (SixSectionData.axes 5) _ (SixKroneckerValue.square 5) evaluate_pos

end OMA.MDO4.SixSharedSingleton
