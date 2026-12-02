import MDO4.EliminantAxisDegree
import MDO4.SpectralCoefficientBound

/-! Per-variable degree bounds on the integer ordinary block sections. -/

namespace OMA.MDO4.SectionAxisDegrees

open scoped BigOperators
open MvPolynomial EliminantAxisDegree

private abbrev Remaining {s : ℕ} (a : Fin s) := {b : Fin s // b ≠ a}
private abbrev Coefficients {s : ℕ} (a : Fin s) := MvPolynomial (Remaining a) ℤ

private noncomputable def isolate {s : ℕ} (a : Fin s) :
    MvPolynomial (Fin s) ℤ →+* Polynomial (Coefficients a) :=
  (optionEquivLeft ℤ (Remaining a)).toRingEquiv.toRingHom.comp
    (rename (Equiv.optionSubtypeNe a).symm).toRingHom

private theorem isolate_C {s : ℕ} (a : Fin s) (z : ℤ) : isolate a (C z) = Polynomial.C (C z) := by
  change optionEquivLeft ℤ (Remaining a) (rename (Equiv.optionSubtypeNe a).symm (C z)) = _
  rw [rename_C, optionEquivLeft_C]

private theorem isolate_self {s : ℕ} (a : Fin s) : isolate a (X a) = Polynomial.X := by
  change optionEquivLeft ℤ (Remaining a) (rename (Equiv.optionSubtypeNe a).symm (X a)) = _
  rw [rename_X, Equiv.optionSubtypeNe_symm_apply, dif_pos rfl, optionEquivLeft_X_none]

private theorem isolate_other {s : ℕ} (a b : Fin s) (h : b ≠ a) :
    isolate a (X b) = Polynomial.C (X ⟨b, h⟩) := by
  change optionEquivLeft ℤ (Remaining a) (rename (Equiv.optionSubtypeNe a).symm (X b)) = _
  rw [rename_X, Equiv.optionSubtypeNe_symm_apply, dif_neg h, optionEquivLeft_X_some]

private theorem sectionGap_alongAxis {s : ℕ} (axes : Fin s → Fin 13) (a : Fin s) :
    ∃ g : Fin 14 → Coefficients a,
      (isolate a) ∘ SpectralCoefficientBound.sectionGap axes = alongAxis g (axes a) := by
  let e (j : Fin 14) := BlockGapCoordinates.exceptionalInt (SpectralMatching.basisIndex j)
  let w (b : Fin s) (j : Fin 14) := BlockGapCoordinates.ordinaryInt (axes b) (SpectralMatching.basisIndex j)
  let term (b : Fin s) (j : Fin 14) : Coefficients a :=
    if h : b = a then 0 else X (⟨b, h⟩ : Remaining a) * C (w b j)
  let g (j : Fin 14) : Coefficients a := C (e j) + ∑ b : Fin s, term b j
  refine ⟨g, ?_⟩
  funext j
  have hterm (b : Fin s) : isolate a (X b * C (w b j)) = Polynomial.C (term b j) +
      (if b = a then Polynomial.X * Polynomial.C (C (w a j)) else 0) := by
    by_cases h : b = a
    · subst b
      simp [term, isolate_self]
    · simp [term, h, isolate_other a b h, Polynomial.C_mul]
  have hdir : direction (R := Coefficients a) (axes a) j = C (w a j) := by
    change (w a j : Coefficients a) = C (w a j)
    exact (map_intCast (C : ℤ →+* Coefficients a) (w a j)).symm
  change isolate a (C (e j) + ∑ b : Fin s, X b * C (w b j)) =
    Polynomial.C (g j) + Polynomial.X * Polynomial.C (direction (axes a) j)
  simp only [map_add, isolate_C, map_sum, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, g, hdir, add_assoc]

/-- Each variable in an ordinary block section has eliminant degree at most six.
The list of axes may be arbitrary, including repeated directions. -/
theorem eliminant_degreeOf_le_six {s : ℕ} (axes : Fin s → Fin 13) (a : Fin s) :
    degreeOf a (SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes)) ≤ 6 := by
  rw [degreeOf_eq_natDegree]
  change ((isolate a) (SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes))).natDegree ≤ 6
  obtain ⟨g, hg⟩ := sectionGap_alongAxis axes a
  rw [SpectralEliminant.map_eliminant, hg]
  exact eliminant_natDegree_alongAxis g (axes a)

end OMA.MDO4.SectionAxisDegrees
