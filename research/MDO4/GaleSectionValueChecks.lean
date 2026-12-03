import MDO4.FiveSectionData
import MDO4.FourSectionData
import MDO4.GaleEvaluationCorrect
import MDO4.GalePackedNumber
import MDO4.SixSectionData

/-! Kernel comparisons of every stored four-, five- and six-variable section with the signed quartic. -/
namespace OMA.MDO4.GaleSectionValueChecks

open SectionPolynomial (Term)
open GalePackedNumber (pack table_of_scaled wellFormed)
open GaleSectionValue (point scaledEvaluation table)

/-- The decoded signed coefficients and their exact value in the geometric quartic at the radix point. -/
structure CheckedSection {s : ℕ} (axes : Fin s ↪ Fin 13) (terms : List (Term s)) : Prop where
  table_eq : table axes = terms
  exactValue : GaleIndexedGap.ExactValue (GaleIndexedGap.gap axes (point s)) (pack terms)

private def row {n b : ℕ} [NeZero n] (band : Fin b) (offset : Fin 8) : Fin n :=
  Fin.ofNat n (8*band.val+offset.val)

private abbrev Verified {s : ℕ} (axes : Fin s ↪ Fin 13) (terms : List (Term s)) :=
  let v := scaledEvaluation axes (point s)
  wellFormed 0 (4^s) terms = true ∧ v.2 ≠ 0 ∧ v.1 = v.2 * pack terms

private theorem of_bands {s n b : ℕ} [NeZero n] (hn : n ≤ 8*b)
    (axes : Fin n → Fin s ↪ Fin 13) (terms : Fin n → List (Term s))
    (hv : ∀ (band : Fin b) (i : Fin 8), Verified (axes (row band i)) (terms (row band i)))
    (j : Fin n) : CheckedSection (axes j) (terms j) := by
  let band : Fin b := ⟨j.val/8, by omega⟩
  let off : Fin 8 := ⟨j.val%8, Nat.mod_lt _ (by decide)⟩
  have he : row band off = j := by
    apply Fin.ext
    change (8*(j.val/8)+j.val%8)%n = j.val
    rw [show 8*(j.val/8)+j.val%8 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
  have h := hv band off
  rw [he] at h
  exact ⟨table_of_scaled _ _ h.1 h.2.1 h.2.2,
    GaleEvaluationCorrect.exactValue_of_cross (axes j) (point s) (pack (terms j)) h.2.1 h.2.2⟩

set_option Elab.async false
set_option maxRecDepth 96000
set_option maxHeartbeats 0

private theorem four_band (b : Fin 5) : ∀ i : Fin 8,
    Verified (FourSectionData.axes (row b i)) (FourSectionData.terms (row b i)) := by
  fin_cases b <;> decide +kernel

theorem four (j : Fin 40) : CheckedSection (FourSectionData.axes j) (FourSectionData.terms j) :=
  of_bands (b := 5) (by decide) _ _ four_band j

private theorem five_band (b : Fin 10) : ∀ i : Fin 8,
    Verified (FiveSectionData.axes (row b i)) (FiveSectionData.terms (row b i)) := by
  fin_cases b <;> decide +kernel

theorem five (j : Fin 73) : CheckedSection (FiveSectionData.axes j) (FiveSectionData.terms j) :=
  of_bands (b := 10) (by decide) _ _ five_band j

private theorem six_band (b : Fin 13) : ∀ i : Fin 8,
    Verified (SixSectionData.axes (row b i)) (SixSectionData.terms (row b i)) := by
  fin_cases b <;> decide +kernel

theorem six (j : Fin 103) : CheckedSection (SixSectionData.axes j) (SixSectionData.terms j) :=
  of_bands (b := 13) (by decide) _ _ six_band j

end OMA.MDO4.GaleSectionValueChecks
