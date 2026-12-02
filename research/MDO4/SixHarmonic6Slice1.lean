import MDO4.HarmonicSection
import MDO4.SixHarmonicPrincipal19
import MDO4.SixHarmonicPrincipal20
import MDO4.SixHarmonicPrincipal21
import MDO4.SixHarmonicPrincipal22
import MDO4.SixHarmonicPrincipal23
import MDO4.SixHarmonicPrincipal3
import MDO4.SixHarmonicPrincipal5
import MDO4.SixPrincipal7Part0
import MDO4.SixPrincipal7Part1
import MDO4.SixPrincipal7Part2
import MDO4.SixPrincipal7Part4

/-! One spectator coefficient of the cleared harmonic section. -/

namespace OMA.MDO4.SixHarmonic6Slice1

open HarmonicSection (Parameters Piece first)
open SectionPolynomial (Term value)

set_option maxRecDepth 48000
set_option maxHeartbeats 20000000

def p : List (Term 5) := [
  ⟨2, ![0, 0, 0, 0, 0]⟩,
  ⟨4, ![0, 0, 0, 0, 1]⟩,
  ⟨2, ![0, 0, 0, 0, 2]⟩,
  ⟨6, ![0, 0, 0, 1, 0]⟩,
  ⟨8, ![0, 0, 0, 1, 1]⟩,
  ⟨2, ![0, 0, 0, 1, 2]⟩,
  ⟨6, ![0, 0, 0, 2, 0]⟩,
  ⟨4, ![0, 0, 0, 2, 1]⟩,
  ⟨2, ![0, 0, 0, 3, 0]⟩,
  ⟨2, ![0, 0, 1, 0, 0]⟩,
  ⟨4, ![0, 0, 1, 0, 1]⟩,
  ⟨2, ![0, 0, 1, 0, 2]⟩,
  ⟨6, ![0, 0, 1, 1, 0]⟩,
  ⟨6, ![0, 0, 1, 1, 1]⟩,
  ⟨6, ![0, 0, 1, 2, 0]⟩,
  ⟨-2, ![0, 0, 1, 2, 2]⟩,
  ⟨2, ![0, 0, 1, 3, 0]⟩,
  ⟨-2, ![0, 0, 1, 3, 1]⟩,
  ⟨2, ![0, 0, 2, 0, 1]⟩,
  ⟨2, ![0, 0, 2, 0, 2]⟩,
  ⟨4, ![0, 0, 2, 1, 1]⟩,
  ⟨2, ![0, 0, 2, 1, 2]⟩,
  ⟨2, ![0, 0, 2, 2, 1]⟩,
  ⟨2, ![0, 1, 0, 0, 0]⟩,
  ⟨4, ![0, 1, 0, 0, 1]⟩,
  ⟨2, ![0, 1, 0, 0, 2]⟩,
  ⟨6, ![0, 1, 0, 1, 0]⟩,
  ⟨8, ![0, 1, 0, 1, 1]⟩,
  ⟨2, ![0, 1, 0, 1, 2]⟩,
  ⟨6, ![0, 1, 0, 2, 0]⟩,
  ⟨4, ![0, 1, 0, 2, 1]⟩,
  ⟨2, ![0, 1, 0, 3, 0]⟩,
  ⟨2, ![0, 1, 1, 1, 0]⟩,
  ⟨2, ![0, 1, 1, 1, 1]⟩,
  ⟨4, ![0, 1, 1, 2, 0]⟩,
  ⟨2, ![0, 1, 1, 2, 1]⟩,
  ⟨2, ![0, 1, 1, 3, 0]⟩,
  ⟨-2, ![0, 1, 2, 0, 0]⟩,
  ⟨2, ![0, 1, 2, 0, 2]⟩,
  ⟨-4, ![0, 1, 2, 1, 0]⟩,
  ⟨2, ![0, 1, 2, 1, 1]⟩,
  ⟨2, ![0, 1, 2, 1, 2]⟩,
  ⟨-2, ![0, 1, 2, 2, 0]⟩,
  ⟨2, ![0, 1, 2, 2, 1]⟩,
  ⟨-2, ![0, 2, 1, 0, 0]⟩,
  ⟨-4, ![0, 2, 1, 0, 1]⟩,
  ⟨-2, ![0, 2, 1, 0, 2]⟩,
  ⟨-4, ![0, 2, 1, 1, 0]⟩,
  ⟨-4, ![0, 2, 1, 1, 1]⟩,
  ⟨-2, ![0, 2, 1, 2, 0]⟩,
  ⟨-2, ![0, 2, 2, 0, 0]⟩,
  ⟨-2, ![0, 2, 2, 0, 1]⟩,
  ⟨-4, ![0, 2, 2, 1, 0]⟩,
  ⟨-2, ![0, 2, 2, 1, 1]⟩,
  ⟨-2, ![0, 2, 2, 2, 0]⟩,
  ⟨2, ![1, 0, 0, 0, 0]⟩,
  ⟨4, ![1, 0, 0, 0, 1]⟩,
  ⟨2, ![1, 0, 0, 0, 2]⟩,
  ⟨6, ![1, 0, 0, 1, 0]⟩,
  ⟨8, ![1, 0, 0, 1, 1]⟩,
  ⟨2, ![1, 0, 0, 1, 2]⟩,
  ⟨6, ![1, 0, 0, 2, 0]⟩,
  ⟨4, ![1, 0, 0, 2, 1]⟩,
  ⟨2, ![1, 0, 0, 3, 0]⟩,
  ⟨-1, ![1, 0, 1, 0, 1]⟩,
  ⟨-1, ![1, 0, 1, 0, 2]⟩,
  ⟨2, ![1, 0, 1, 1, 0]⟩,
  ⟨-1, ![1, 0, 1, 1, 2]⟩,
  ⟨4, ![1, 0, 1, 2, 0]⟩,
  ⟨1, ![1, 0, 1, 2, 1]⟩,
  ⟨2, ![1, 0, 1, 3, 0]⟩,
  ⟨-2, ![1, 0, 2, 0, 0]⟩,
  ⟨-1, ![1, 0, 2, 0, 1]⟩,
  ⟨1, ![1, 0, 2, 0, 2]⟩,
  ⟨-4, ![1, 0, 2, 1, 0]⟩,
  ⟨1, ![1, 0, 2, 1, 2]⟩,
  ⟨-2, ![1, 0, 2, 2, 0]⟩,
  ⟨1, ![1, 0, 2, 2, 1]⟩,
  ⟨2, ![1, 1, 0, 1, 0]⟩,
  ⟨4, ![1, 1, 0, 1, 1]⟩,
  ⟨2, ![1, 1, 0, 1, 2]⟩,
  ⟨4, ![1, 1, 0, 2, 0]⟩,
  ⟨4, ![1, 1, 0, 2, 1]⟩,
  ⟨2, ![1, 1, 0, 3, 0]⟩,
  ⟨-1, ![1, 1, 1, 1, 1]⟩,
  ⟨-1, ![1, 1, 1, 1, 2]⟩,
  ⟨-1, ![1, 1, 1, 2, 1]⟩,
  ⟨-2, ![1, 1, 2, 1, 0]⟩,
  ⟨1, ![1, 1, 2, 1, 2]⟩,
  ⟨-2, ![1, 1, 2, 2, 0]⟩,
  ⟨-2, ![1, 2, 0, 0, 0]⟩,
  ⟨-4, ![1, 2, 0, 0, 1]⟩,
  ⟨-2, ![1, 2, 0, 0, 2]⟩,
  ⟨-4, ![1, 2, 0, 1, 0]⟩,
  ⟨-4, ![1, 2, 0, 1, 1]⟩,
  ⟨-2, ![1, 2, 0, 2, 0]⟩,
  ⟨1, ![1, 2, 1, 0, 1]⟩,
  ⟨1, ![1, 2, 1, 0, 2]⟩,
  ⟨-2, ![1, 2, 1, 1, 0]⟩,
  ⟨-1, ![1, 2, 1, 1, 1]⟩,
  ⟨-2, ![1, 2, 1, 2, 0]⟩,
  ⟨2, ![1, 2, 2, 0, 0]⟩,
  ⟨1, ![1, 2, 2, 0, 1]⟩,
  ⟨-1, ![1, 2, 2, 0, 2]⟩,
  ⟨2, ![1, 2, 2, 1, 0]⟩,
  ⟨1, ![2, 0, 0, 0, 0]⟩,
  ⟨2, ![2, 0, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 2]⟩,
  ⟨2, ![2, 0, 0, 1, 0]⟩,
  ⟨2, ![2, 0, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 2, 0]⟩,
  ⟨-1, ![2, 0, 1, 0, 1]⟩,
  ⟨-1, ![2, 0, 1, 0, 2]⟩,
  ⟨-1, ![2, 0, 1, 1, 1]⟩,
  ⟨-1, ![2, 0, 2, 0, 0]⟩,
  ⟨-1, ![2, 0, 2, 0, 1]⟩,
  ⟨-2, ![2, 0, 2, 1, 0]⟩,
  ⟨-1, ![2, 0, 2, 1, 1]⟩,
  ⟨-1, ![2, 0, 2, 2, 0]⟩,
  ⟨-1, ![2, 1, 2, 1, 1]⟩,
  ⟨-1, ![2, 2, 0, 0, 0]⟩,
  ⟨-2, ![2, 2, 0, 0, 1]⟩,
  ⟨-1, ![2, 2, 0, 0, 2]⟩,
  ⟨-2, ![2, 2, 0, 1, 0]⟩,
  ⟨-2, ![2, 2, 0, 1, 1]⟩,
  ⟨-1, ![2, 2, 0, 2, 0]⟩,
  ⟨1, ![2, 2, 1, 0, 1]⟩,
  ⟨1, ![2, 2, 1, 0, 2]⟩,
  ⟨1, ![2, 2, 1, 1, 1]⟩,
  ⟨1, ![2, 2, 2, 0, 0]⟩,
  ⟨1, ![2, 2, 2, 0, 1]⟩,
  ⟨2, ![2, 2, 2, 1, 0]⟩]

private def low : Fin 21 → List (Term 3) := ![SixHarmonicPrincipal19.p58, SixHarmonicPrincipal19.p59, SixHarmonicPrincipal20.p60, SixHarmonicPrincipal20.p61, SixHarmonicPrincipal20.p62, SixHarmonicPrincipal21.p63, SixHarmonicPrincipal21.p64, SixHarmonicPrincipal21.p65, SixHarmonicPrincipal22.p66, SixHarmonicPrincipal22.p67, SixHarmonicPrincipal22.p68, SixHarmonicPrincipal23.p69, SixHarmonicPrincipal23.p70, SixHarmonicPrincipal23.p71, SixHarmonicPrincipal3.p9, SixHarmonicPrincipal5.p15, SixPrincipal7Part0.p1, SixPrincipal7Part1.p4, SixPrincipal7Part1.p7, SixPrincipal7Part2.p10, SixPrincipal7Part4.p19]

private def weights : List (Piece 21) := [
  ⟨⟨1, ![0, 0, 4, 0, 2]⟩, 0, 16⟩,
  ⟨⟨1, ![0, 0, 3, 1, 1]⟩, 1, 17⟩,
  ⟨⟨1, ![0, 0, 3, 1, 2]⟩, 0, 0⟩,
  ⟨⟨2, ![0, 0, 3, 1, 3]⟩, 1, 19⟩,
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
  ⟨⟨2, ![0, 0, 1, 3, 5]⟩, 3, 14⟩,
  ⟨⟨1, ![0, 0, 1, 4, 0]⟩, 2, 9⟩,
  ⟨⟨1, ![0, 0, 1, 4, 1]⟩, 1, 10⟩,
  ⟨⟨1, ![0, 0, 1, 4, 2]⟩, 0, 11⟩,
  ⟨⟨1, ![0, 0, 1, 4, 3]⟩, 1, 12⟩,
  ⟨⟨1, ![0, 0, 1, 4, 4]⟩, 2, 13⟩,
  ⟨⟨2, ![0, 0, 1, 4, 5]⟩, 3, 15⟩]

private theorem identity_checked : HarmonicSection.check 6 4 2 p low weights = true := by
  decide +kernel

theorem sign (x z : Fin 5 → ℝ) (hz : Parameters x z)
    (cover : ∃ c y, (∀ k, 0 ≤ y k) ∧ ProjectiveSection.Represents (PrincipalCharts.three c) (z ∘ first) y) :
    0 ≤ value x p := by
  have hg (i : Fin 21) : 0 ≤ value (z ∘ first) (low i) := by
    fin_cases i
    · exact SixHarmonicPrincipal19.p58_nonneg _ cover
    · exact SixHarmonicPrincipal19.p59_nonneg _ cover
    · exact SixHarmonicPrincipal20.p60_nonneg _ cover
    · exact SixHarmonicPrincipal20.p61_nonneg _ cover
    · exact SixHarmonicPrincipal20.p62_nonneg _ cover
    · exact SixHarmonicPrincipal21.p63_nonneg _ cover
    · exact SixHarmonicPrincipal21.p64_nonneg _ cover
    · exact SixHarmonicPrincipal21.p65_nonneg _ cover
    · exact SixHarmonicPrincipal22.p66_nonneg _ cover
    · exact SixHarmonicPrincipal22.p67_nonneg _ cover
    · exact SixHarmonicPrincipal22.p68_nonneg _ cover
    · exact SixHarmonicPrincipal23.p69_nonneg _ cover
    · exact SixHarmonicPrincipal23.p70_nonneg _ cover
    · exact SixHarmonicPrincipal23.p71_nonneg _ cover
    · exact SixHarmonicPrincipal3.p9_nonneg _ cover
    · exact SixHarmonicPrincipal5.p15_nonneg _ cover
    · exact SixPrincipal7Part0.p1_nonneg _ cover
    · exact SixPrincipal7Part1.p4_nonneg _ cover
    · exact SixPrincipal7Part1.p7_nonneg _ cover
    · exact SixPrincipal7Part2.p10_nonneg _ cover
    · exact SixPrincipal7Part4.p19_nonneg _ cover
  have h := HarmonicSection.sign_of_check 6 4 2 p low weights identity_checked x z hz hg
  exact h.1

end OMA.MDO4.SixHarmonic6Slice1
