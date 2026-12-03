import MDO4.CompactSectionArithmetic
import MDO4.CompactSectionSingleton
import MDO4.SixSectionData

/-! Recover a matching square using only the two evaluations and factor bounds for its row. -/
namespace OMA.MDO4.CompactSectionRecovery

open MvPolynomial SectionPolynomial SpectralCoefficientBound SpectralEliminant
open SixSectionData (axes terms)
open CompactSectionMixedBases (place)
open CompactSectionMixedSquare (base38 base40)

def box (j : Fin 103) (i : Fin 6) : ℕ := CompactSectionDegreeOf.degree (axes j i)

def point (j : Fin 103) (b : ℤ) (i : Fin 6) : ℤ := b^(place (box j) i)

def FactorFits (j : Fin 103) : Prop :=
  mass (terms j) ≤ 2^16 ∧ ∀ t ∈ terms j, ∀ i, 2*t.powers i ≤ box j i

instance (j : Fin 103) : Decidable (FactorFits j) := by
  unfold FactorFits
  infer_instance

def Sample (j : Fin 103) (b : ℤ) : Prop :=
  eliminant (MvPolynomial.eval (point j b) ∘ sectionGap (axes j)) =
    -(432:ℤ)*(value (point j b) (terms j))^2

/-- The section of the polynomial gap at integer coordinates is the integral gap. -/
theorem eval_section_gap {s : ℕ} (axes : Fin s → Fin 13) (x : Fin s → ℤ) :
    MvPolynomial.eval x ∘ sectionGap axes = TripleKroneckerValue.gap axes x := by
  funext i
  simp [sectionGap, TripleKroneckerValue.gap, map_sum]

/-- Recover a selected six-axis square from its factor bounds and its two integer values. -/
theorem square_of_samples (j : Fin 103) (hf : FactorFits j)
    (h38 : Sample j base38) (h40 : Sample j base40) :
    eliminant (sectionGap (axes j)) =
      -(432 : MvPolynomial (Fin 6) ℤ)*(polynomial (terms j))^2 := by
  apply CompactSectionMixedSquare.square_of_two (box j) (axes j) (terms j)
  · exact CompactSectionSingleton.eliminant_degreeOf (axes j)
  · exact hf.2
  · exact CompactSectionArithmetic.section_difference_bound (axes j) (polynomial (terms j))
      (PolynomialBounds.mono (majorized_polynomial _) hf.1)
  · exact h38
  · exact h40

end OMA.MDO4.CompactSectionRecovery
