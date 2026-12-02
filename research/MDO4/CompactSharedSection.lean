import MDO4.SharedSingletonSection
import MDO4.SixKroneckerValue
import MDO4.CompactShared00
import MDO4.CompactShared01
import MDO4.CompactShared02
import MDO4.CompactShared03
import MDO4.CompactShared04
import MDO4.CompactShared05
import MDO4.CompactShared06
import MDO4.CompactShared07
import MDO4.CompactShared08
import MDO4.CompactShared09
import MDO4.CompactShared10
import MDO4.CompactShared11
import MDO4.CompactShared12
import MDO4.CompactShared13
import MDO4.CompactShared14
import MDO4.CompactShared15
import MDO4.CompactShared16
import MDO4.CompactShared17
import MDO4.CompactShared18
import MDO4.CompactShared19
import MDO4.CompactShared20
import MDO4.CompactShared21
import MDO4.CompactShared22
import MDO4.CompactShared23
import MDO4.CompactShared24
import MDO4.CompactShared25
import MDO4.CompactShared26

/-! Strict positivity in the interior of the genuine six-axis support in row 5. -/
namespace OMA.MDO4.CompactSharedSection

private theorem charts (o sh b) : SharedSingletonChart.Signs o sh b :=
  match o,sh,b with
  | .abc,.smallOne,.low => CompactShared00.signs
  | .abc,.smallOne,.middle => CompactShared01.signs
  | .abc,.smallOne,.high => CompactShared02.signs
  | .abc,.smallTwo,.low => CompactShared03.signs
  | .abc,.smallTwo,.middle => CompactShared04.signs
  | .abc,.smallTwo,.high => CompactShared05.signs
  | .abc,.large,.low => CompactShared06.signs
  | .abc,.large,.middle => CompactShared07.signs
  | .abc,.large,.high => CompactShared08.signs
  | .acb,.smallOne,.low => CompactShared09.signs
  | .acb,.smallOne,.middle => CompactShared10.signs
  | .acb,.smallOne,.high => CompactShared11.signs
  | .acb,.smallTwo,.low => CompactShared12.signs
  | .acb,.smallTwo,.middle => CompactShared13.signs
  | .acb,.smallTwo,.high => CompactShared14.signs
  | .acb,.large,.low => CompactShared15.signs
  | .acb,.large,.middle => CompactShared16.signs
  | .acb,.large,.high => CompactShared17.signs
  | .bac,.smallOne,.low => CompactShared18.signs
  | .bac,.smallOne,.middle => CompactShared19.signs
  | .bac,.smallOne,.high => CompactShared20.signs
  | .bac,.smallTwo,.low => CompactShared21.signs
  | .bac,.smallTwo,.middle => CompactShared22.signs
  | .bac,.smallTwo,.high => CompactShared23.signs
  | .bac,.large,.low => CompactShared24.signs
  | .bac,.large,.middle => CompactShared25.signs
  | .bac,.large,.high => CompactShared26.signs

theorem evaluate_pos (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i)
    (hc : SharedSingletonBudget.Budget U x) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (SixSectionData.terms 5)) :=
  SharedSingletonSection.evaluate_pos_of_charts charts U x hx hc

/-- The shared singleton and the two principal restrictions give the required unitary budget. -/
theorem budgetOn : BudgetSymmetry.BudgetOn (SectionSupportTable.activeSet (SixSectionData.axes 5)) :=
  SectionBudget.budgetOn_of_interior_square (SixSectionData.axes 5) _ (SixKroneckerValue.square 5) evaluate_pos

end OMA.MDO4.CompactSharedSection
