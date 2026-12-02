import MDO4.HarmonicSection
import MDO4.SixHarmonicPrincipal24
import MDO4.SixHarmonicPrincipal25
import MDO4.SixHarmonicPrincipal26
import MDO4.SixHarmonicPrincipal27
import MDO4.SixHarmonicPrincipal28
import MDO4.SixHarmonicPrincipal3
import MDO4.SixHarmonicPrincipal5
import MDO4.SixPrincipal7Part0
import MDO4.SixPrincipal7Part1
import MDO4.SixPrincipal7Part2
import MDO4.SixPrincipal7Part5

/-! One spectator coefficient of the cleared harmonic section. -/

namespace OMA.MDO4.SixHarmonic6Slice2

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
  ⟨3, ![0, 0, 1, 1, 1]⟩,
  ⟨3, ![0, 0, 1, 2, 0]⟩,
  ⟨-1, ![0, 0, 1, 2, 2]⟩,
  ⟨1, ![0, 0, 1, 3, 0]⟩,
  ⟨-1, ![0, 0, 1, 3, 1]⟩,
  ⟨1, ![0, 0, 2, 0, 1]⟩,
  ⟨1, ![0, 0, 2, 0, 2]⟩,
  ⟨2, ![0, 0, 2, 1, 1]⟩,
  ⟨1, ![0, 0, 2, 1, 2]⟩,
  ⟨1, ![0, 0, 2, 2, 1]⟩,
  ⟨1, ![0, 1, 0, 0, 0]⟩,
  ⟨2, ![0, 1, 0, 0, 1]⟩,
  ⟨1, ![0, 1, 0, 0, 2]⟩,
  ⟨3, ![0, 1, 0, 1, 0]⟩,
  ⟨4, ![0, 1, 0, 1, 1]⟩,
  ⟨1, ![0, 1, 0, 1, 2]⟩,
  ⟨3, ![0, 1, 0, 2, 0]⟩,
  ⟨2, ![0, 1, 0, 2, 1]⟩,
  ⟨1, ![0, 1, 0, 3, 0]⟩,
  ⟨1, ![0, 1, 1, 1, 0]⟩,
  ⟨1, ![0, 1, 1, 1, 1]⟩,
  ⟨2, ![0, 1, 1, 2, 0]⟩,
  ⟨1, ![0, 1, 1, 2, 1]⟩,
  ⟨1, ![0, 1, 1, 3, 0]⟩,
  ⟨-1, ![0, 1, 2, 0, 0]⟩,
  ⟨1, ![0, 1, 2, 0, 2]⟩,
  ⟨-2, ![0, 1, 2, 1, 0]⟩,
  ⟨1, ![0, 1, 2, 1, 1]⟩,
  ⟨1, ![0, 1, 2, 1, 2]⟩,
  ⟨-1, ![0, 1, 2, 2, 0]⟩,
  ⟨1, ![0, 1, 2, 2, 1]⟩,
  ⟨-1, ![0, 2, 1, 0, 0]⟩,
  ⟨-2, ![0, 2, 1, 0, 1]⟩,
  ⟨-1, ![0, 2, 1, 0, 2]⟩,
  ⟨-2, ![0, 2, 1, 1, 0]⟩,
  ⟨-2, ![0, 2, 1, 1, 1]⟩,
  ⟨-1, ![0, 2, 1, 2, 0]⟩,
  ⟨-1, ![0, 2, 2, 0, 0]⟩,
  ⟨-1, ![0, 2, 2, 0, 1]⟩,
  ⟨-2, ![0, 2, 2, 1, 0]⟩,
  ⟨-1, ![0, 2, 2, 1, 1]⟩,
  ⟨-1, ![0, 2, 2, 2, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨2, ![1, 0, 0, 0, 1]⟩,
  ⟨1, ![1, 0, 0, 0, 2]⟩,
  ⟨3, ![1, 0, 0, 1, 0]⟩,
  ⟨4, ![1, 0, 0, 1, 1]⟩,
  ⟨1, ![1, 0, 0, 1, 2]⟩,
  ⟨3, ![1, 0, 0, 2, 0]⟩,
  ⟨2, ![1, 0, 0, 2, 1]⟩,
  ⟨1, ![1, 0, 0, 3, 0]⟩,
  ⟨-1, ![1, 0, 1, 0, 1]⟩,
  ⟨-1, ![1, 0, 1, 0, 2]⟩,
  ⟨1, ![1, 0, 1, 1, 0]⟩,
  ⟨-1, ![1, 0, 1, 1, 1]⟩,
  ⟨-1, ![1, 0, 1, 1, 2]⟩,
  ⟨2, ![1, 0, 1, 2, 0]⟩,
  ⟨1, ![1, 0, 1, 3, 0]⟩,
  ⟨-1, ![1, 0, 2, 0, 0]⟩,
  ⟨-1, ![1, 0, 2, 0, 1]⟩,
  ⟨-2, ![1, 0, 2, 1, 0]⟩,
  ⟨-1, ![1, 0, 2, 1, 1]⟩,
  ⟨-1, ![1, 0, 2, 2, 0]⟩,
  ⟨1, ![1, 1, 0, 1, 0]⟩,
  ⟨2, ![1, 1, 0, 1, 1]⟩,
  ⟨1, ![1, 1, 0, 1, 2]⟩,
  ⟨2, ![1, 1, 0, 2, 0]⟩,
  ⟨2, ![1, 1, 0, 2, 1]⟩,
  ⟨1, ![1, 1, 0, 3, 0]⟩,
  ⟨-1, ![1, 1, 1, 1, 1]⟩,
  ⟨-1, ![1, 1, 1, 1, 2]⟩,
  ⟨-1, ![1, 1, 1, 2, 1]⟩,
  ⟨-1, ![1, 1, 2, 1, 0]⟩,
  ⟨-1, ![1, 1, 2, 2, 0]⟩,
  ⟨-1, ![1, 2, 0, 0, 0]⟩,
  ⟨-2, ![1, 2, 0, 0, 1]⟩,
  ⟨-1, ![1, 2, 0, 0, 2]⟩,
  ⟨-2, ![1, 2, 0, 1, 0]⟩,
  ⟨-2, ![1, 2, 0, 1, 1]⟩,
  ⟨-1, ![1, 2, 0, 2, 0]⟩,
  ⟨1, ![1, 2, 1, 0, 1]⟩,
  ⟨1, ![1, 2, 1, 0, 2]⟩,
  ⟨-1, ![1, 2, 1, 1, 0]⟩,
  ⟨-1, ![1, 2, 1, 2, 0]⟩,
  ⟨1, ![1, 2, 2, 0, 0]⟩,
  ⟨1, ![1, 2, 2, 0, 1]⟩,
  ⟨1, ![1, 2, 2, 1, 0]⟩,
  ⟨1, ![1, 2, 2, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 0]⟩,
  ⟨2, ![2, 0, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 2]⟩,
  ⟨2, ![2, 0, 0, 1, 0]⟩,
  ⟨2, ![2, 0, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 2, 0]⟩,
  ⟨1, ![2, 0, 1, 0, 0]⟩,
  ⟨1, ![2, 0, 1, 0, 1]⟩,
  ⟨2, ![2, 0, 1, 1, 0]⟩,
  ⟨1, ![2, 0, 1, 1, 1]⟩,
  ⟨1, ![2, 0, 1, 2, 0]⟩,
  ⟨1, ![2, 1, 0, 0, 0]⟩,
  ⟨2, ![2, 1, 0, 0, 1]⟩,
  ⟨1, ![2, 1, 0, 0, 2]⟩,
  ⟨2, ![2, 1, 0, 1, 0]⟩,
  ⟨2, ![2, 1, 0, 1, 1]⟩,
  ⟨1, ![2, 1, 0, 2, 0]⟩,
  ⟨1, ![2, 1, 1, 1, 0]⟩,
  ⟨1, ![2, 1, 1, 1, 1]⟩,
  ⟨1, ![2, 1, 1, 2, 0]⟩,
  ⟨-1, ![2, 1, 2, 0, 0]⟩,
  ⟨-1, ![2, 1, 2, 1, 0]⟩,
  ⟨-1, ![2, 2, 1, 0, 0]⟩,
  ⟨-1, ![2, 2, 1, 0, 1]⟩,
  ⟨-1, ![2, 2, 1, 1, 0]⟩,
  ⟨-1, ![2, 2, 2, 0, 0]⟩,
  ⟨-1, ![2, 2, 2, 1, 0]⟩]

private def low : Fin 21 → List (Term 3) := ![SixHarmonicPrincipal24.p72, SixHarmonicPrincipal24.p73, SixHarmonicPrincipal24.p74, SixHarmonicPrincipal25.p75, SixHarmonicPrincipal25.p76, SixHarmonicPrincipal25.p77, SixHarmonicPrincipal26.p78, SixHarmonicPrincipal26.p79, SixHarmonicPrincipal26.p80, SixHarmonicPrincipal27.p81, SixHarmonicPrincipal27.p82, SixHarmonicPrincipal27.p83, SixHarmonicPrincipal28.p84, SixHarmonicPrincipal28.p85, SixHarmonicPrincipal3.p9, SixHarmonicPrincipal5.p15, SixPrincipal7Part0.p2, SixPrincipal7Part1.p5, SixPrincipal7Part2.p8, SixPrincipal7Part2.p11, SixPrincipal7Part5.p20]

private def weights : List (Piece 21) := [
  ⟨⟨1, ![0, 0, 4, 0, 2]⟩, 0, 16⟩,
  ⟨⟨1, ![0, 0, 3, 1, 1]⟩, 1, 17⟩,
  ⟨⟨1, ![0, 0, 3, 1, 2]⟩, 0, 0⟩,
  ⟨⟨1, ![0, 0, 3, 1, 3]⟩, 1, 19⟩,
  ⟨⟨1, ![0, 0, 2, 2, 0]⟩, 2, 18⟩,
  ⟨⟨1, ![0, 0, 2, 2, 1]⟩, 1, 1⟩,
  ⟨⟨1, ![0, 0, 2, 2, 2]⟩, 0, 2⟩,
  ⟨⟨1, ![0, 0, 2, 2, 3]⟩, 1, 3⟩,
  ⟨⟨1, ![0, 0, 2, 2, 4]⟩, 2, 20⟩,
  ⟨⟨1, ![0, 0, 1, 3, 0]⟩, 2, 4⟩,
  ⟨⟨1, ![0, 0, 1, 3, 1]⟩, 1, 5⟩,
  ⟨⟨1, ![0, 0, 1, 3, 2]⟩, 0, 6⟩,
  ⟨⟨1, ![0, 0, 1, 3, 3]⟩, 1, 7⟩,
  ⟨⟨1, ![0, 0, 1, 3, 4]⟩, 2, 8⟩,
  ⟨⟨1, ![0, 0, 1, 3, 5]⟩, 3, 14⟩,
  ⟨⟨1, ![0, 0, 1, 4, 0]⟩, 2, 9⟩,
  ⟨⟨1, ![0, 0, 1, 4, 1]⟩, 1, 10⟩,
  ⟨⟨1, ![0, 0, 1, 4, 2]⟩, 0, 11⟩,
  ⟨⟨1, ![0, 0, 1, 4, 3]⟩, 1, 12⟩,
  ⟨⟨1, ![0, 0, 1, 4, 4]⟩, 2, 13⟩,
  ⟨⟨1, ![0, 0, 1, 4, 5]⟩, 3, 15⟩]

private theorem identity_checked : HarmonicSection.check 6 4 2 p low weights = true := by
  decide +kernel

theorem sign (x z : Fin 5 → ℝ) (hz : Parameters x z)
    (cover : ∃ c y, (∀ k, 0 ≤ y k) ∧ ProjectiveSection.Represents (PrincipalCharts.three c) (z ∘ first) y) :
    0 ≤ value x p := by
  have hg (i : Fin 21) : 0 ≤ value (z ∘ first) (low i) := by
    fin_cases i
    · exact SixHarmonicPrincipal24.p72_nonneg _ cover
    · exact SixHarmonicPrincipal24.p73_nonneg _ cover
    · exact SixHarmonicPrincipal24.p74_nonneg _ cover
    · exact SixHarmonicPrincipal25.p75_nonneg _ cover
    · exact SixHarmonicPrincipal25.p76_nonneg _ cover
    · exact SixHarmonicPrincipal25.p77_nonneg _ cover
    · exact SixHarmonicPrincipal26.p78_nonneg _ cover
    · exact SixHarmonicPrincipal26.p79_nonneg _ cover
    · exact SixHarmonicPrincipal26.p80_nonneg _ cover
    · exact SixHarmonicPrincipal27.p81_nonneg _ cover
    · exact SixHarmonicPrincipal27.p82_nonneg _ cover
    · exact SixHarmonicPrincipal27.p83_nonneg _ cover
    · exact SixHarmonicPrincipal28.p84_nonneg _ cover
    · exact SixHarmonicPrincipal28.p85_nonneg _ cover
    · exact SixHarmonicPrincipal3.p9_nonneg _ cover
    · exact SixHarmonicPrincipal5.p15_nonneg _ cover
    · exact SixPrincipal7Part0.p2_nonneg _ cover
    · exact SixPrincipal7Part1.p5_nonneg _ cover
    · exact SixPrincipal7Part2.p8_nonneg _ cover
    · exact SixPrincipal7Part2.p11_nonneg _ cover
    · exact SixPrincipal7Part5.p20_nonneg _ cover
  have h := HarmonicSection.sign_of_check 6 4 2 p low weights identity_checked x z hz hg
  exact h.1

end OMA.MDO4.SixHarmonic6Slice2
