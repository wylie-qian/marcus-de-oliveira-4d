import MDO4.GaleNumeratorBudget
import MDO4.GaleNumeratorSectionRow34
import MDO4.CompactCheckedProjected1

/-! The true unitary budget on every supported face of the six-dimensional section 34. -/
namespace OMA.MDO4.GaleRow34Budget

open SixSectionData (axes terms)

/-- The signed height numerator and the projected sign give the budget without
a determinant-square hypothesis, including when some of the six coordinates vanish. -/
theorem budgetOn {S : Finset (Fin 13)} (hS : S ⊆ SectionSupportTable.activeSet (axes 34)) :
    BudgetSymmetry.BudgetOn S :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 34) hS (terms 34)
    GaleNumeratorSection.row34_identity CompactCheckedProjected1.row34_pos

/-- The same conclusion holds after every physical stabilizer relabeling. -/
theorem budgetOn_relabel (r : Fin 24) {S : Finset (Fin 13)}
    (hs : S.map (ContactOrbitData.axis r).toEmbedding ⊆ SectionSupportTable.activeSet (axes 34)) :
    BudgetSymmetry.BudgetOn S :=
  (BudgetSymmetry.budgetOn_map_iff r S).mp (budgetOn hs)

end OMA.MDO4.GaleRow34Budget
