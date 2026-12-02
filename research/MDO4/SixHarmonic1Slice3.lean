import MDO4.HarmonicSection
import MDO4.SixHarmonicPrincipal13
import MDO4.SixHarmonicPrincipal16
import MDO4.SixHarmonicPrincipal17
import MDO4.SixHarmonicPrincipal18
import MDO4.SixHarmonicPrincipal19
import MDO4.SixHarmonicPrincipal3
import MDO4.SixHarmonicPrincipal8

/-! One spectator coefficient of the cleared harmonic section. -/

namespace OMA.MDO4.SixHarmonic1Slice3

open HarmonicSection (Parameters Piece first)
open SectionPolynomial (Term value)

set_option maxRecDepth 48000
set_option maxHeartbeats 20000000

def p : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨2, ![0, 0, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 0, 0, 2]⟩,
  ⟨3, ![0, 0, 0, 1, 0]⟩,
  ⟨4, ![0, 0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 0, 1, 2]⟩,
  ⟨3, ![0, 0, 0, 2, 0]⟩,
  ⟨2, ![0, 0, 0, 2, 1]⟩,
  ⟨1, ![0, 0, 0, 3, 0]⟩,
  ⟨1, ![0, 0, 1, 0, 0]⟩,
  ⟨2, ![0, 0, 1, 0, 1]⟩,
  ⟨1, ![0, 0, 1, 0, 2]⟩,
  ⟨3, ![0, 0, 1, 1, 0]⟩,
  ⟨4, ![0, 0, 1, 1, 1]⟩,
  ⟨1, ![0, 0, 1, 1, 2]⟩,
  ⟨3, ![0, 0, 1, 2, 0]⟩,
  ⟨2, ![0, 0, 1, 2, 1]⟩,
  ⟨1, ![0, 0, 1, 3, 0]⟩,
  ⟨1, ![0, 1, 0, 0, 0]⟩,
  ⟨2, ![0, 1, 0, 0, 1]⟩,
  ⟨1, ![0, 1, 0, 0, 2]⟩,
  ⟨3, ![0, 1, 0, 1, 0]⟩,
  ⟨4, ![0, 1, 0, 1, 1]⟩,
  ⟨1, ![0, 1, 0, 1, 2]⟩,
  ⟨3, ![0, 1, 0, 2, 0]⟩,
  ⟨2, ![0, 1, 0, 2, 1]⟩,
  ⟨1, ![0, 1, 0, 3, 0]⟩,
  ⟨1, ![0, 1, 1, 0, 0]⟩,
  ⟨2, ![0, 1, 1, 0, 1]⟩,
  ⟨1, ![0, 1, 1, 0, 2]⟩,
  ⟨2, ![0, 1, 1, 1, 0]⟩,
  ⟨2, ![0, 1, 1, 1, 1]⟩,
  ⟨1, ![0, 1, 1, 2, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨2, ![1, 0, 0, 0, 1]⟩,
  ⟨1, ![1, 0, 0, 0, 2]⟩,
  ⟨2, ![1, 0, 0, 1, 0]⟩,
  ⟨2, ![1, 0, 0, 1, 1]⟩,
  ⟨1, ![1, 0, 0, 2, 0]⟩,
  ⟨1, ![1, 0, 1, 0, 0]⟩,
  ⟨2, ![1, 0, 1, 0, 1]⟩,
  ⟨1, ![1, 0, 1, 0, 2]⟩,
  ⟨2, ![1, 0, 1, 1, 0]⟩,
  ⟨2, ![1, 0, 1, 1, 1]⟩,
  ⟨1, ![1, 0, 1, 2, 0]⟩,
  ⟨1, ![1, 1, 0, 0, 0]⟩,
  ⟨2, ![1, 1, 0, 0, 1]⟩,
  ⟨1, ![1, 1, 0, 0, 2]⟩,
  ⟨2, ![1, 1, 0, 1, 0]⟩,
  ⟨2, ![1, 1, 0, 1, 1]⟩,
  ⟨1, ![1, 1, 0, 2, 0]⟩]

private def low : Fin 13 → List (Term 3) := ![SixHarmonicPrincipal13.p41, SixHarmonicPrincipal16.p48, SixHarmonicPrincipal16.p49, SixHarmonicPrincipal16.p50, SixHarmonicPrincipal17.p51, SixHarmonicPrincipal17.p52, SixHarmonicPrincipal17.p53, SixHarmonicPrincipal18.p54, SixHarmonicPrincipal18.p55, SixHarmonicPrincipal18.p56, SixHarmonicPrincipal19.p57, SixHarmonicPrincipal3.p9, SixHarmonicPrincipal8.p25]

private def weights : List (Piece 13) := [
  ⟨⟨1, ![0, 0, 3, 0, 2]⟩, 0, 11⟩,
  ⟨⟨2, ![0, 0, 2, 1, 1]⟩, 1, 11⟩,
  ⟨⟨1, ![0, 0, 2, 1, 2]⟩, 0, 1⟩,
  ⟨⟨1, ![0, 0, 2, 1, 3]⟩, 1, 12⟩,
  ⟨⟨1, ![0, 0, 1, 2, 0]⟩, 2, 11⟩,
  ⟨⟨2, ![0, 0, 1, 2, 1]⟩, 1, 2⟩,
  ⟨⟨1, ![0, 0, 1, 2, 2]⟩, 0, 3⟩,
  ⟨⟨2, ![0, 0, 1, 2, 3]⟩, 1, 4⟩,
  ⟨⟨1, ![0, 0, 1, 2, 4]⟩, 2, 0⟩,
  ⟨⟨1, ![0, 0, 0, 3, 0]⟩, 2, 5⟩,
  ⟨⟨1, ![0, 0, 0, 3, 1]⟩, 1, 6⟩,
  ⟨⟨1, ![0, 0, 0, 3, 2]⟩, 0, 7⟩,
  ⟨⟨1, ![0, 0, 0, 3, 3]⟩, 1, 8⟩,
  ⟨⟨1, ![0, 0, 0, 3, 4]⟩, 2, 9⟩,
  ⟨⟨1, ![0, 0, 0, 3, 5]⟩, 3, 10⟩]

private theorem identity_checked : HarmonicSection.check 5 3 2 p low weights = true := by
  decide +kernel

theorem sign (x z : Fin 5 → ℝ) (hz : Parameters x z)
    (cover : ∃ c y, (∀ k, 0 ≤ y k) ∧ ProjectiveSection.Represents (PrincipalCharts.three c) (z ∘ first) y) :
    0 ≤ value x p := by
  have hg (i : Fin 13) : 0 ≤ value (z ∘ first) (low i) := by
    fin_cases i
    · exact SixHarmonicPrincipal13.p41_nonneg _ cover
    · exact SixHarmonicPrincipal16.p48_nonneg _ cover
    · exact SixHarmonicPrincipal16.p49_nonneg _ cover
    · exact SixHarmonicPrincipal16.p50_nonneg _ cover
    · exact SixHarmonicPrincipal17.p51_nonneg _ cover
    · exact SixHarmonicPrincipal17.p52_nonneg _ cover
    · exact SixHarmonicPrincipal17.p53_nonneg _ cover
    · exact SixHarmonicPrincipal18.p54_nonneg _ cover
    · exact SixHarmonicPrincipal18.p55_nonneg _ cover
    · exact SixHarmonicPrincipal18.p56_nonneg _ cover
    · exact SixHarmonicPrincipal19.p57_nonneg _ cover
    · exact SixHarmonicPrincipal3.p9_nonneg _ cover
    · exact SixHarmonicPrincipal8.p25_nonneg _ cover
  have h := HarmonicSection.sign_of_check 5 3 2 p low weights identity_checked x z hz hg
  exact h.1

end OMA.MDO4.SixHarmonic1Slice3
