import MDO4.CompactChamberTable
import MDO4.FiveChamberCoordinates

/-! Check the computed remainder on a weakly ordered chamber. -/

namespace OMA.MDO4.CompactChamberOrdered

open SectionExpression (Expr)
open CompactChamberTable (Certificate checkExpression expression_pos)
open FiveChamberCoordinates (ordered replace_value)
open SectionPolynomial (value)

variable {s n : ℕ}

def check (large small : Fin s) (g : Fin n → Expr s) (strict : Fin n → Bool) (c : Certificate s n) : Bool :=
  checkExpression (ordered large small (.table c.sectionTable)) (fun i => ordered large small (g i)) strict c

private theorem ordered_value (large small : Fin s) (hne : large ≠ small) (p : Expr s)
    (x : Fin s → ℝ) :
    (ordered large small p).value (Function.update x large (x large - x small)) = p.value x := by
  rw [ordered, replace_value]
  simp only [Expr.value, FiveChamberCertificate.coordinate_value, Function.update_self,
    Function.update_of_ne hne.symm, sub_add_cancel]
  congr
  funext j
  by_cases h : j = large
  · subst j
    simp
  · simp [Function.update_of_ne h]

/-- The checked sign transfers from the excess coordinate to the original positive budget. -/
theorem section_pos (large small : Fin s) (hne : large ≠ small) (g : Fin n → Expr s)
    (strict : Fin n → Bool) (c : Certificate s n) (h : check large small g strict c = true)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) (horder : x small ≤ x large)
    (hg : ∀ i, 0 ≤ (g i).value x) (hs : ∀ i, strict i = true → 0 < (g i).value x) :
    0 < value x c.sectionTable := by
  let y := Function.update x large (x large - x small)
  have hy (j : Fin s) : 0 ≤ y j := by
    by_cases hj : j = large
    · subst j
      simpa only [y, Function.update_self] using sub_nonneg.mpr horder
    · simpa only [y, Function.update_of_ne hj] using hx j
  have hp := expression_pos _ _ _ c h y hy
    (fun i => (ordered_value large small hne (g i) x).symm ▸ hg i)
    (fun i hi => (ordered_value large small hne (g i) x).symm ▸ hs i hi)
  simpa only [y, ordered_value large small hne, Expr.value] using hp

end OMA.MDO4.CompactChamberOrdered
