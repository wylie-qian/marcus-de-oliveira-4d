import MDO4.HarmonicSection
import MDO4.SixHarmonicPrincipal10
import MDO4.SixHarmonicPrincipal5
import MDO4.SixHarmonicPrincipal6
import MDO4.SixHarmonicPrincipal7
import MDO4.SixHarmonicPrincipal8
import MDO4.SixHarmonicPrincipal9
import MDO4.SixPrincipal0Part0
import MDO4.SixPrincipal0Part1
import MDO4.SixPrincipal7Part3

/-! One spectator coefficient of the cleared harmonic section. -/

namespace OMA.MDO4.SixHarmonic1Slice1

open HarmonicSection (Parameters Piece first)
open SectionPolynomial (Term value)

set_option maxRecDepth 48000
set_option maxHeartbeats 20000000

def p : List (Term 5) := [
  ⟨3, ![0, 0, 0, 0, 0]⟩,
  ⟨6, ![0, 0, 0, 0, 1]⟩,
  ⟨3, ![0, 0, 0, 0, 2]⟩,
  ⟨9, ![0, 0, 0, 1, 0]⟩,
  ⟨12, ![0, 0, 0, 1, 1]⟩,
  ⟨3, ![0, 0, 0, 1, 2]⟩,
  ⟨9, ![0, 0, 0, 2, 0]⟩,
  ⟨6, ![0, 0, 0, 2, 1]⟩,
  ⟨3, ![0, 0, 0, 3, 0]⟩,
  ⟨3, ![0, 0, 1, 0, 0]⟩,
  ⟨6, ![0, 0, 1, 0, 1]⟩,
  ⟨3, ![0, 0, 1, 0, 2]⟩,
  ⟨9, ![0, 0, 1, 1, 0]⟩,
  ⟨10, ![0, 0, 1, 1, 1]⟩,
  ⟨1, ![0, 0, 1, 1, 2]⟩,
  ⟨9, ![0, 0, 1, 2, 0]⟩,
  ⟨2, ![0, 0, 1, 2, 1]⟩,
  ⟨-2, ![0, 0, 1, 2, 2]⟩,
  ⟨3, ![0, 0, 1, 3, 0]⟩,
  ⟨-2, ![0, 0, 1, 3, 1]⟩,
  ⟨2, ![0, 0, 2, 0, 1]⟩,
  ⟨2, ![0, 0, 2, 0, 2]⟩,
  ⟨4, ![0, 0, 2, 1, 1]⟩,
  ⟨2, ![0, 0, 2, 1, 2]⟩,
  ⟨2, ![0, 0, 2, 2, 1]⟩,
  ⟨3, ![0, 1, 0, 0, 0]⟩,
  ⟨6, ![0, 1, 0, 0, 1]⟩,
  ⟨3, ![0, 1, 0, 0, 2]⟩,
  ⟨9, ![0, 1, 0, 1, 0]⟩,
  ⟨12, ![0, 1, 0, 1, 1]⟩,
  ⟨3, ![0, 1, 0, 1, 2]⟩,
  ⟨9, ![0, 1, 0, 2, 0]⟩,
  ⟨6, ![0, 1, 0, 2, 1]⟩,
  ⟨3, ![0, 1, 0, 3, 0]⟩,
  ⟨1, ![0, 1, 1, 0, 0]⟩,
  ⟨2, ![0, 1, 1, 0, 1]⟩,
  ⟨1, ![0, 1, 1, 0, 2]⟩,
  ⟨4, ![0, 1, 1, 1, 0]⟩,
  ⟨4, ![0, 1, 1, 1, 1]⟩,
  ⟨5, ![0, 1, 1, 2, 0]⟩,
  ⟨2, ![0, 1, 1, 2, 1]⟩,
  ⟨2, ![0, 1, 1, 3, 0]⟩,
  ⟨-2, ![0, 1, 2, 0, 0]⟩,
  ⟨2, ![0, 1, 2, 0, 2]⟩,
  ⟨-4, ![0, 1, 2, 1, 0]⟩,
  ⟨1, ![0, 1, 2, 1, 1]⟩,
  ⟨1, ![0, 1, 2, 1, 2]⟩,
  ⟨-2, ![0, 1, 2, 2, 0]⟩,
  ⟨1, ![0, 1, 2, 2, 1]⟩,
  ⟨-2, ![0, 2, 1, 0, 0]⟩,
  ⟨-4, ![0, 2, 1, 0, 1]⟩,
  ⟨-2, ![0, 2, 1, 0, 2]⟩,
  ⟨-4, ![0, 2, 1, 1, 0]⟩,
  ⟨-4, ![0, 2, 1, 1, 1]⟩,
  ⟨-2, ![0, 2, 1, 2, 0]⟩,
  ⟨-2, ![0, 2, 2, 0, 0]⟩,
  ⟨-2, ![0, 2, 2, 0, 1]⟩,
  ⟨-3, ![0, 2, 2, 1, 0]⟩,
  ⟨-1, ![0, 2, 2, 1, 1]⟩,
  ⟨-1, ![0, 2, 2, 2, 0]⟩,
  ⟨3, ![1, 0, 0, 0, 0]⟩,
  ⟨6, ![1, 0, 0, 0, 1]⟩,
  ⟨3, ![1, 0, 0, 0, 2]⟩,
  ⟨8, ![1, 0, 0, 1, 0]⟩,
  ⟨10, ![1, 0, 0, 1, 1]⟩,
  ⟨2, ![1, 0, 0, 1, 2]⟩,
  ⟨7, ![1, 0, 0, 2, 0]⟩,
  ⟨4, ![1, 0, 0, 2, 1]⟩,
  ⟨2, ![1, 0, 0, 3, 0]⟩,
  ⟨1, ![1, 0, 1, 0, 0]⟩,
  ⟨2, ![1, 0, 1, 0, 1]⟩,
  ⟨1, ![1, 0, 1, 0, 2]⟩,
  ⟨4, ![1, 0, 1, 1, 0]⟩,
  ⟨4, ![1, 0, 1, 1, 1]⟩,
  ⟨5, ![1, 0, 1, 2, 0]⟩,
  ⟨2, ![1, 0, 1, 2, 1]⟩,
  ⟨2, ![1, 0, 1, 3, 0]⟩,
  ⟨-2, ![1, 0, 2, 0, 0]⟩,
  ⟨2, ![1, 0, 2, 0, 2]⟩,
  ⟨-4, ![1, 0, 2, 1, 0]⟩,
  ⟨2, ![1, 0, 2, 1, 1]⟩,
  ⟨2, ![1, 0, 2, 1, 2]⟩,
  ⟨-2, ![1, 0, 2, 2, 0]⟩,
  ⟨2, ![1, 0, 2, 2, 1]⟩,
  ⟨1, ![1, 1, 0, 0, 0]⟩,
  ⟨2, ![1, 1, 0, 0, 1]⟩,
  ⟨1, ![1, 1, 0, 0, 2]⟩,
  ⟨4, ![1, 1, 0, 1, 0]⟩,
  ⟨6, ![1, 1, 0, 1, 1]⟩,
  ⟨2, ![1, 1, 0, 1, 2]⟩,
  ⟨5, ![1, 1, 0, 2, 0]⟩,
  ⟨4, ![1, 1, 0, 2, 1]⟩,
  ⟨2, ![1, 1, 0, 3, 0]⟩,
  ⟨2, ![1, 1, 1, 1, 0]⟩,
  ⟨3, ![1, 1, 1, 1, 1]⟩,
  ⟨1, ![1, 1, 1, 1, 2]⟩,
  ⟨2, ![1, 1, 1, 2, 0]⟩,
  ⟨1, ![1, 1, 1, 2, 1]⟩,
  ⟨-1, ![1, 1, 2, 0, 0]⟩,
  ⟨1, ![1, 1, 2, 0, 2]⟩,
  ⟨-2, ![1, 1, 2, 1, 0]⟩,
  ⟨1, ![1, 1, 2, 1, 1]⟩,
  ⟨1, ![1, 1, 2, 1, 2]⟩,
  ⟨-1, ![1, 1, 2, 2, 0]⟩,
  ⟨-2, ![1, 2, 0, 0, 0]⟩,
  ⟨-4, ![1, 2, 0, 0, 1]⟩,
  ⟨-2, ![1, 2, 0, 0, 2]⟩,
  ⟨-4, ![1, 2, 0, 1, 0]⟩,
  ⟨-4, ![1, 2, 0, 1, 1]⟩,
  ⟨-2, ![1, 2, 0, 2, 0]⟩,
  ⟨-1, ![1, 2, 1, 0, 0]⟩,
  ⟨-2, ![1, 2, 1, 0, 1]⟩,
  ⟨-1, ![1, 2, 1, 0, 2]⟩,
  ⟨-2, ![1, 2, 1, 1, 0]⟩,
  ⟨-2, ![1, 2, 1, 1, 1]⟩,
  ⟨-1, ![1, 2, 1, 2, 0]⟩,
  ⟨1, ![1, 2, 2, 0, 0]⟩,
  ⟨-1, ![1, 2, 2, 0, 2]⟩,
  ⟨-2, ![1, 2, 2, 1, 1]⟩,
  ⟨-2, ![2, 0, 1, 0, 0]⟩,
  ⟨-4, ![2, 0, 1, 0, 1]⟩,
  ⟨-2, ![2, 0, 1, 0, 2]⟩,
  ⟨-4, ![2, 0, 1, 1, 0]⟩,
  ⟨-4, ![2, 0, 1, 1, 1]⟩,
  ⟨-2, ![2, 0, 1, 2, 0]⟩,
  ⟨-2, ![2, 0, 2, 0, 0]⟩,
  ⟨-2, ![2, 0, 2, 0, 1]⟩,
  ⟨-4, ![2, 0, 2, 1, 0]⟩,
  ⟨-2, ![2, 0, 2, 1, 1]⟩,
  ⟨-2, ![2, 0, 2, 2, 0]⟩,
  ⟨-2, ![2, 1, 0, 0, 0]⟩,
  ⟨-4, ![2, 1, 0, 0, 1]⟩,
  ⟨-2, ![2, 1, 0, 0, 2]⟩,
  ⟨-4, ![2, 1, 0, 1, 0]⟩,
  ⟨-4, ![2, 1, 0, 1, 1]⟩,
  ⟨-2, ![2, 1, 0, 2, 0]⟩,
  ⟨-1, ![2, 1, 1, 0, 0]⟩,
  ⟨-2, ![2, 1, 1, 0, 1]⟩,
  ⟨-1, ![2, 1, 1, 0, 2]⟩,
  ⟨-4, ![2, 1, 1, 1, 0]⟩,
  ⟨-4, ![2, 1, 1, 1, 1]⟩,
  ⟨-3, ![2, 1, 1, 2, 0]⟩,
  ⟨1, ![2, 1, 2, 0, 0]⟩,
  ⟨-1, ![2, 1, 2, 0, 2]⟩,
  ⟨1, ![2, 1, 2, 1, 0]⟩,
  ⟨-1, ![2, 1, 2, 1, 1]⟩,
  ⟨-2, ![2, 2, 0, 0, 0]⟩,
  ⟨-4, ![2, 2, 0, 0, 1]⟩,
  ⟨-2, ![2, 2, 0, 0, 2]⟩,
  ⟨-4, ![2, 2, 0, 1, 0]⟩,
  ⟨-4, ![2, 2, 0, 1, 1]⟩,
  ⟨-2, ![2, 2, 0, 2, 0]⟩,
  ⟨1, ![2, 2, 1, 0, 0]⟩,
  ⟨2, ![2, 2, 1, 0, 1]⟩,
  ⟨1, ![2, 2, 1, 0, 2]⟩,
  ⟨1, ![2, 2, 1, 1, 0]⟩,
  ⟨1, ![2, 2, 1, 1, 1]⟩,
  ⟨3, ![2, 2, 2, 0, 0]⟩,
  ⟨2, ![2, 2, 2, 0, 1]⟩,
  ⟨-1, ![2, 2, 2, 0, 2]⟩,
  ⟨4, ![2, 2, 2, 1, 0]⟩]

private def low : Fin 21 → List (Term 3) := ![SixHarmonicPrincipal10.p30, SixHarmonicPrincipal10.p31, SixHarmonicPrincipal5.p16, SixHarmonicPrincipal5.p17, SixHarmonicPrincipal6.p18, SixHarmonicPrincipal6.p19, SixHarmonicPrincipal6.p20, SixHarmonicPrincipal7.p21, SixHarmonicPrincipal7.p22, SixHarmonicPrincipal7.p23, SixHarmonicPrincipal8.p24, SixHarmonicPrincipal8.p25, SixHarmonicPrincipal8.p26, SixHarmonicPrincipal9.p27, SixHarmonicPrincipal9.p28, SixHarmonicPrincipal9.p29, SixPrincipal0Part0.p1, SixPrincipal0Part0.p3, SixPrincipal0Part1.p4, SixPrincipal7Part3.p12, SixPrincipal7Part3.p15]

private def weights : List (Piece 21) := [
  ⟨⟨1, ![0, 0, 4, 0, 2]⟩, 0, 16⟩,
  ⟨⟨2, ![0, 0, 3, 1, 1]⟩, 1, 19⟩,
  ⟨⟨1, ![0, 0, 3, 1, 2]⟩, 0, 2⟩,
  ⟨⟨1, ![0, 0, 3, 1, 3]⟩, 1, 17⟩,
  ⟨⟨1, ![0, 0, 2, 2, 0]⟩, 2, 20⟩,
  ⟨⟨1, ![0, 0, 2, 2, 1]⟩, 1, 3⟩,
  ⟨⟨1, ![0, 0, 2, 2, 2]⟩, 0, 4⟩,
  ⟨⟨1, ![0, 0, 2, 2, 3]⟩, 1, 5⟩,
  ⟨⟨1, ![0, 0, 2, 2, 4]⟩, 2, 18⟩,
  ⟨⟨1, ![0, 0, 1, 3, 0]⟩, 2, 6⟩,
  ⟨⟨1, ![0, 0, 1, 3, 1]⟩, 1, 7⟩,
  ⟨⟨1, ![0, 0, 1, 3, 2]⟩, 0, 8⟩,
  ⟨⟨1, ![0, 0, 1, 3, 3]⟩, 1, 9⟩,
  ⟨⟨1, ![0, 0, 1, 3, 4]⟩, 2, 10⟩,
  ⟨⟨1, ![0, 0, 1, 3, 5]⟩, 3, 11⟩,
  ⟨⟨1, ![0, 0, 1, 4, 0]⟩, 2, 12⟩,
  ⟨⟨1, ![0, 0, 1, 4, 1]⟩, 1, 13⟩,
  ⟨⟨1, ![0, 0, 1, 4, 2]⟩, 0, 14⟩,
  ⟨⟨1, ![0, 0, 1, 4, 3]⟩, 1, 15⟩,
  ⟨⟨1, ![0, 0, 1, 4, 4]⟩, 2, 0⟩,
  ⟨⟨1, ![0, 0, 1, 4, 5]⟩, 3, 1⟩]

private theorem identity_checked : HarmonicSection.check 6 4 2 p low weights = true := by
  decide +kernel

theorem sign (x z : Fin 5 → ℝ) (hz : Parameters x z)
    (cover : ∃ c y, (∀ k, 0 ≤ y k) ∧ ProjectiveSection.Represents (PrincipalCharts.three c) (z ∘ first) y) :
    0 ≤ value x p := by
  have hg (i : Fin 21) : 0 ≤ value (z ∘ first) (low i) := by
    fin_cases i
    · exact SixHarmonicPrincipal10.p30_nonneg _ cover
    · exact SixHarmonicPrincipal10.p31_nonneg _ cover
    · exact SixHarmonicPrincipal5.p16_nonneg _ cover
    · exact SixHarmonicPrincipal5.p17_nonneg _ cover
    · exact SixHarmonicPrincipal6.p18_nonneg _ cover
    · exact SixHarmonicPrincipal6.p19_nonneg _ cover
    · exact SixHarmonicPrincipal6.p20_nonneg _ cover
    · exact SixHarmonicPrincipal7.p21_nonneg _ cover
    · exact SixHarmonicPrincipal7.p22_nonneg _ cover
    · exact SixHarmonicPrincipal7.p23_nonneg _ cover
    · exact SixHarmonicPrincipal8.p24_nonneg _ cover
    · exact SixHarmonicPrincipal8.p25_nonneg _ cover
    · exact SixHarmonicPrincipal8.p26_nonneg _ cover
    · exact SixHarmonicPrincipal9.p27_nonneg _ cover
    · exact SixHarmonicPrincipal9.p28_nonneg _ cover
    · exact SixHarmonicPrincipal9.p29_nonneg _ cover
    · exact SixPrincipal0Part0.p1_nonneg _ cover
    · exact SixPrincipal0Part0.p3_nonneg _ cover
    · exact SixPrincipal0Part1.p4_nonneg _ cover
    · exact SixPrincipal7Part3.p12_nonneg _ cover
    · exact SixPrincipal7Part3.p15_nonneg _ cover
  have h := HarmonicSection.sign_of_check 6 4 2 p low weights identity_checked x z hz hg
  exact h.1

end OMA.MDO4.SixHarmonic1Slice1
