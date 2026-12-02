import MDO4.HarmonicSection
import MDO4.SixHarmonicPrincipal10
import MDO4.SixHarmonicPrincipal11
import MDO4.SixHarmonicPrincipal12
import MDO4.SixHarmonicPrincipal13
import MDO4.SixHarmonicPrincipal14
import MDO4.SixHarmonicPrincipal15
import MDO4.SixPrincipal0Part0
import MDO4.SixPrincipal0Part1
import MDO4.SixPrincipal7Part5
import MDO4.SixPrincipal7Part6

/-! One spectator coefficient of the cleared harmonic section. -/

namespace OMA.MDO4.SixHarmonic1Slice2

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
  ⟨11, ![0, 0, 1, 1, 1]⟩,
  ⟨2, ![0, 0, 1, 1, 2]⟩,
  ⟨9, ![0, 0, 1, 2, 0]⟩,
  ⟨4, ![0, 0, 1, 2, 1]⟩,
  ⟨-1, ![0, 0, 1, 2, 2]⟩,
  ⟨3, ![0, 0, 1, 3, 0]⟩,
  ⟨-1, ![0, 0, 1, 3, 1]⟩,
  ⟨1, ![0, 0, 2, 0, 1]⟩,
  ⟨1, ![0, 0, 2, 0, 2]⟩,
  ⟨2, ![0, 0, 2, 1, 1]⟩,
  ⟨1, ![0, 0, 2, 1, 2]⟩,
  ⟨1, ![0, 0, 2, 2, 1]⟩,
  ⟨3, ![0, 1, 0, 0, 0]⟩,
  ⟨6, ![0, 1, 0, 0, 1]⟩,
  ⟨3, ![0, 1, 0, 0, 2]⟩,
  ⟨9, ![0, 1, 0, 1, 0]⟩,
  ⟨12, ![0, 1, 0, 1, 1]⟩,
  ⟨3, ![0, 1, 0, 1, 2]⟩,
  ⟨9, ![0, 1, 0, 2, 0]⟩,
  ⟨6, ![0, 1, 0, 2, 1]⟩,
  ⟨3, ![0, 1, 0, 3, 0]⟩,
  ⟨2, ![0, 1, 1, 0, 0]⟩,
  ⟨4, ![0, 1, 1, 0, 1]⟩,
  ⟨2, ![0, 1, 1, 0, 2]⟩,
  ⟨5, ![0, 1, 1, 1, 0]⟩,
  ⟨5, ![0, 1, 1, 1, 1]⟩,
  ⟨4, ![0, 1, 1, 2, 0]⟩,
  ⟨1, ![0, 1, 1, 2, 1]⟩,
  ⟨1, ![0, 1, 1, 3, 0]⟩,
  ⟨-1, ![0, 1, 2, 0, 0]⟩,
  ⟨1, ![0, 1, 2, 0, 2]⟩,
  ⟨-2, ![0, 1, 2, 1, 0]⟩,
  ⟨-1, ![0, 1, 2, 2, 0]⟩,
  ⟨-1, ![0, 2, 1, 0, 0]⟩,
  ⟨-2, ![0, 2, 1, 0, 1]⟩,
  ⟨-1, ![0, 2, 1, 0, 2]⟩,
  ⟨-2, ![0, 2, 1, 1, 0]⟩,
  ⟨-2, ![0, 2, 1, 1, 1]⟩,
  ⟨-1, ![0, 2, 1, 2, 0]⟩,
  ⟨-1, ![0, 2, 2, 0, 0]⟩,
  ⟨-1, ![0, 2, 2, 0, 1]⟩,
  ⟨-1, ![0, 2, 2, 1, 0]⟩,
  ⟨3, ![1, 0, 0, 0, 0]⟩,
  ⟨6, ![1, 0, 0, 0, 1]⟩,
  ⟨3, ![1, 0, 0, 0, 2]⟩,
  ⟨7, ![1, 0, 0, 1, 0]⟩,
  ⟨8, ![1, 0, 0, 1, 1]⟩,
  ⟨1, ![1, 0, 0, 1, 2]⟩,
  ⟨5, ![1, 0, 0, 2, 0]⟩,
  ⟨2, ![1, 0, 0, 2, 1]⟩,
  ⟨1, ![1, 0, 0, 3, 0]⟩,
  ⟨2, ![1, 0, 1, 0, 0]⟩,
  ⟨4, ![1, 0, 1, 0, 1]⟩,
  ⟨2, ![1, 0, 1, 0, 2]⟩,
  ⟨5, ![1, 0, 1, 1, 0]⟩,
  ⟨5, ![1, 0, 1, 1, 1]⟩,
  ⟨4, ![1, 0, 1, 2, 0]⟩,
  ⟨1, ![1, 0, 1, 2, 1]⟩,
  ⟨1, ![1, 0, 1, 3, 0]⟩,
  ⟨-1, ![1, 0, 2, 0, 0]⟩,
  ⟨1, ![1, 0, 2, 0, 2]⟩,
  ⟨-2, ![1, 0, 2, 1, 0]⟩,
  ⟨1, ![1, 0, 2, 1, 1]⟩,
  ⟨1, ![1, 0, 2, 1, 2]⟩,
  ⟨-1, ![1, 0, 2, 2, 0]⟩,
  ⟨1, ![1, 0, 2, 2, 1]⟩,
  ⟨2, ![1, 1, 0, 0, 0]⟩,
  ⟨4, ![1, 1, 0, 0, 1]⟩,
  ⟨2, ![1, 1, 0, 0, 2]⟩,
  ⟨5, ![1, 1, 0, 1, 0]⟩,
  ⟨6, ![1, 1, 0, 1, 1]⟩,
  ⟨1, ![1, 1, 0, 1, 2]⟩,
  ⟨4, ![1, 1, 0, 2, 0]⟩,
  ⟨2, ![1, 1, 0, 2, 1]⟩,
  ⟨1, ![1, 1, 0, 3, 0]⟩,
  ⟨2, ![1, 1, 1, 1, 0]⟩,
  ⟨3, ![1, 1, 1, 1, 1]⟩,
  ⟨1, ![1, 1, 1, 1, 2]⟩,
  ⟨2, ![1, 1, 1, 2, 0]⟩,
  ⟨1, ![1, 1, 1, 2, 1]⟩,
  ⟨-1, ![1, 1, 2, 0, 0]⟩,
  ⟨1, ![1, 1, 2, 0, 2]⟩,
  ⟨-1, ![1, 1, 2, 1, 0]⟩,
  ⟨1, ![1, 1, 2, 1, 1]⟩,
  ⟨-1, ![1, 2, 0, 0, 0]⟩,
  ⟨-2, ![1, 2, 0, 0, 1]⟩,
  ⟨-1, ![1, 2, 0, 0, 2]⟩,
  ⟨-2, ![1, 2, 0, 1, 0]⟩,
  ⟨-2, ![1, 2, 0, 1, 1]⟩,
  ⟨-1, ![1, 2, 0, 2, 0]⟩,
  ⟨-1, ![1, 2, 1, 0, 0]⟩,
  ⟨-2, ![1, 2, 1, 0, 1]⟩,
  ⟨-1, ![1, 2, 1, 0, 2]⟩,
  ⟨-1, ![1, 2, 1, 1, 0]⟩,
  ⟨-1, ![1, 2, 1, 1, 1]⟩,
  ⟨-1, ![2, 0, 1, 0, 0]⟩,
  ⟨-2, ![2, 0, 1, 0, 1]⟩,
  ⟨-1, ![2, 0, 1, 0, 2]⟩,
  ⟨-2, ![2, 0, 1, 1, 0]⟩,
  ⟨-2, ![2, 0, 1, 1, 1]⟩,
  ⟨-1, ![2, 0, 1, 2, 0]⟩,
  ⟨-1, ![2, 0, 2, 0, 0]⟩,
  ⟨-1, ![2, 0, 2, 0, 1]⟩,
  ⟨-2, ![2, 0, 2, 1, 0]⟩,
  ⟨-1, ![2, 0, 2, 1, 1]⟩,
  ⟨-1, ![2, 0, 2, 2, 0]⟩,
  ⟨-1, ![2, 1, 0, 0, 0]⟩,
  ⟨-2, ![2, 1, 0, 0, 1]⟩,
  ⟨-1, ![2, 1, 0, 0, 2]⟩,
  ⟨-2, ![2, 1, 0, 1, 0]⟩,
  ⟨-2, ![2, 1, 0, 1, 1]⟩,
  ⟨-1, ![2, 1, 0, 2, 0]⟩,
  ⟨-1, ![2, 1, 1, 0, 0]⟩,
  ⟨-2, ![2, 1, 1, 0, 1]⟩,
  ⟨-1, ![2, 1, 1, 0, 2]⟩,
  ⟨-3, ![2, 1, 1, 1, 0]⟩,
  ⟨-3, ![2, 1, 1, 1, 1]⟩,
  ⟨-2, ![2, 1, 1, 2, 0]⟩,
  ⟨-1, ![2, 2, 0, 0, 0]⟩,
  ⟨-2, ![2, 2, 0, 0, 1]⟩,
  ⟨-1, ![2, 2, 0, 0, 2]⟩,
  ⟨-2, ![2, 2, 0, 1, 0]⟩,
  ⟨-2, ![2, 2, 0, 1, 1]⟩,
  ⟨-1, ![2, 2, 0, 2, 0]⟩]

private def low : Fin 21 → List (Term 3) := ![SixHarmonicPrincipal10.p32, SixHarmonicPrincipal11.p33, SixHarmonicPrincipal11.p34, SixHarmonicPrincipal11.p35, SixHarmonicPrincipal12.p36, SixHarmonicPrincipal12.p37, SixHarmonicPrincipal12.p38, SixHarmonicPrincipal13.p39, SixHarmonicPrincipal13.p40, SixHarmonicPrincipal13.p41, SixHarmonicPrincipal14.p42, SixHarmonicPrincipal14.p43, SixHarmonicPrincipal14.p44, SixHarmonicPrincipal15.p45, SixHarmonicPrincipal15.p46, SixHarmonicPrincipal15.p47, SixPrincipal0Part0.p2, SixPrincipal0Part1.p4, SixPrincipal0Part1.p5, SixPrincipal7Part5.p21, SixPrincipal7Part6.p24]

private def weights : List (Piece 21) := [
  ⟨⟨1, ![0, 0, 4, 0, 2]⟩, 0, 16⟩,
  ⟨⟨1, ![0, 0, 3, 1, 1]⟩, 1, 19⟩,
  ⟨⟨1, ![0, 0, 3, 1, 2]⟩, 0, 0⟩,
  ⟨⟨1, ![0, 0, 3, 1, 3]⟩, 1, 17⟩,
  ⟨⟨1, ![0, 0, 2, 2, 0]⟩, 2, 20⟩,
  ⟨⟨1, ![0, 0, 2, 2, 1]⟩, 1, 1⟩,
  ⟨⟨1, ![0, 0, 2, 2, 2]⟩, 0, 2⟩,
  ⟨⟨1, ![0, 0, 2, 2, 3]⟩, 1, 3⟩,
  ⟨⟨1, ![0, 0, 2, 2, 4]⟩, 2, 18⟩,
  ⟨⟨1, ![0, 0, 1, 3, 0]⟩, 2, 4⟩,
  ⟨⟨1, ![0, 0, 1, 3, 1]⟩, 1, 5⟩,
  ⟨⟨1, ![0, 0, 1, 3, 2]⟩, 0, 6⟩,
  ⟨⟨1, ![0, 0, 1, 3, 3]⟩, 1, 7⟩,
  ⟨⟨1, ![0, 0, 1, 3, 4]⟩, 2, 8⟩,
  ⟨⟨1, ![0, 0, 1, 3, 5]⟩, 3, 9⟩,
  ⟨⟨1, ![0, 0, 1, 4, 0]⟩, 2, 10⟩,
  ⟨⟨1, ![0, 0, 1, 4, 1]⟩, 1, 11⟩,
  ⟨⟨1, ![0, 0, 1, 4, 2]⟩, 0, 12⟩,
  ⟨⟨1, ![0, 0, 1, 4, 3]⟩, 1, 13⟩,
  ⟨⟨1, ![0, 0, 1, 4, 4]⟩, 2, 14⟩,
  ⟨⟨1, ![0, 0, 1, 4, 5]⟩, 3, 15⟩]

private theorem identity_checked : HarmonicSection.check 6 4 2 p low weights = true := by
  decide +kernel

theorem sign (x z : Fin 5 → ℝ) (hz : Parameters x z)
    (cover : ∃ c y, (∀ k, 0 ≤ y k) ∧ ProjectiveSection.Represents (PrincipalCharts.three c) (z ∘ first) y) :
    0 ≤ value x p := by
  have hg (i : Fin 21) : 0 ≤ value (z ∘ first) (low i) := by
    fin_cases i
    · exact SixHarmonicPrincipal10.p32_nonneg _ cover
    · exact SixHarmonicPrincipal11.p33_nonneg _ cover
    · exact SixHarmonicPrincipal11.p34_nonneg _ cover
    · exact SixHarmonicPrincipal11.p35_nonneg _ cover
    · exact SixHarmonicPrincipal12.p36_nonneg _ cover
    · exact SixHarmonicPrincipal12.p37_nonneg _ cover
    · exact SixHarmonicPrincipal12.p38_nonneg _ cover
    · exact SixHarmonicPrincipal13.p39_nonneg _ cover
    · exact SixHarmonicPrincipal13.p40_nonneg _ cover
    · exact SixHarmonicPrincipal13.p41_nonneg _ cover
    · exact SixHarmonicPrincipal14.p42_nonneg _ cover
    · exact SixHarmonicPrincipal14.p43_nonneg _ cover
    · exact SixHarmonicPrincipal14.p44_nonneg _ cover
    · exact SixHarmonicPrincipal15.p45_nonneg _ cover
    · exact SixHarmonicPrincipal15.p46_nonneg _ cover
    · exact SixHarmonicPrincipal15.p47_nonneg _ cover
    · exact SixPrincipal0Part0.p2_nonneg _ cover
    · exact SixPrincipal0Part1.p4_nonneg _ cover
    · exact SixPrincipal0Part1.p5_nonneg _ cover
    · exact SixPrincipal7Part5.p21_nonneg _ cover
    · exact SixPrincipal7Part6.p24_nonneg _ cover
  have h := HarmonicSection.sign_of_check 6 4 2 p low weights identity_checked x z hz hg
  exact h.1

end OMA.MDO4.SixHarmonic1Slice2
