import MDO4.HarmonicSection
import MDO4.SixHarmonicPrincipal0
import MDO4.SixHarmonicPrincipal1
import MDO4.SixHarmonicPrincipal2
import MDO4.SixHarmonicPrincipal3
import MDO4.SixHarmonicPrincipal4
import MDO4.SixHarmonicPrincipal5
import MDO4.SixPrincipal0Part0
import MDO4.SixPrincipal7Part0
import MDO4.SixPrincipal7Part1

/-! One spectator coefficient of the cleared harmonic section. -/

namespace OMA.MDO4.SixHarmonic1Slice0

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
  ⟨1, ![1, 0, 1, 1, 0]⟩,
  ⟨1, ![1, 0, 1, 1, 1]⟩,
  ⟨2, ![1, 0, 1, 2, 0]⟩,
  ⟨1, ![1, 0, 1, 2, 1]⟩,
  ⟨1, ![1, 0, 1, 3, 0]⟩,
  ⟨-1, ![1, 0, 2, 0, 0]⟩,
  ⟨1, ![1, 0, 2, 0, 2]⟩,
  ⟨-2, ![1, 0, 2, 1, 0]⟩,
  ⟨1, ![1, 0, 2, 1, 1]⟩,
  ⟨1, ![1, 0, 2, 1, 2]⟩,
  ⟨-1, ![1, 0, 2, 2, 0]⟩,
  ⟨1, ![1, 0, 2, 2, 1]⟩,
  ⟨1, ![1, 1, 0, 1, 0]⟩,
  ⟨2, ![1, 1, 0, 1, 1]⟩,
  ⟨1, ![1, 1, 0, 1, 2]⟩,
  ⟨2, ![1, 1, 0, 2, 0]⟩,
  ⟨2, ![1, 1, 0, 2, 1]⟩,
  ⟨1, ![1, 1, 0, 3, 0]⟩,
  ⟨-1, ![1, 1, 2, 1, 0]⟩,
  ⟨1, ![1, 1, 2, 1, 2]⟩,
  ⟨-1, ![1, 1, 2, 2, 0]⟩,
  ⟨-1, ![1, 2, 0, 0, 0]⟩,
  ⟨-2, ![1, 2, 0, 0, 1]⟩,
  ⟨-1, ![1, 2, 0, 0, 2]⟩,
  ⟨-2, ![1, 2, 0, 1, 0]⟩,
  ⟨-2, ![1, 2, 0, 1, 1]⟩,
  ⟨-1, ![1, 2, 0, 2, 0]⟩,
  ⟨-1, ![1, 2, 1, 1, 0]⟩,
  ⟨-1, ![1, 2, 1, 1, 1]⟩,
  ⟨-1, ![1, 2, 1, 2, 0]⟩,
  ⟨1, ![1, 2, 2, 0, 0]⟩,
  ⟨-1, ![1, 2, 2, 0, 2]⟩,
  ⟨1, ![1, 2, 2, 1, 0]⟩,
  ⟨-1, ![1, 2, 2, 1, 1]⟩,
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
  ⟨-1, ![2, 1, 1, 1, 0]⟩,
  ⟨-1, ![2, 1, 1, 1, 1]⟩,
  ⟨-1, ![2, 1, 1, 2, 0]⟩,
  ⟨1, ![2, 1, 2, 0, 0]⟩,
  ⟨-1, ![2, 1, 2, 0, 2]⟩,
  ⟨1, ![2, 1, 2, 1, 0]⟩,
  ⟨-1, ![2, 1, 2, 1, 1]⟩,
  ⟨-1, ![2, 2, 0, 0, 0]⟩,
  ⟨-2, ![2, 2, 0, 0, 1]⟩,
  ⟨-1, ![2, 2, 0, 0, 2]⟩,
  ⟨-2, ![2, 2, 0, 1, 0]⟩,
  ⟨-2, ![2, 2, 0, 1, 1]⟩,
  ⟨-1, ![2, 2, 0, 2, 0]⟩,
  ⟨1, ![2, 2, 1, 0, 0]⟩,
  ⟨2, ![2, 2, 1, 0, 1]⟩,
  ⟨1, ![2, 2, 1, 0, 2]⟩,
  ⟨1, ![2, 2, 1, 1, 0]⟩,
  ⟨1, ![2, 2, 1, 1, 1]⟩,
  ⟨2, ![2, 2, 2, 0, 0]⟩,
  ⟨1, ![2, 2, 2, 0, 1]⟩,
  ⟨-1, ![2, 2, 2, 0, 2]⟩,
  ⟨3, ![2, 2, 2, 1, 0]⟩]

private def low : Fin 21 → List (Term 3) := ![SixHarmonicPrincipal0.p0, SixHarmonicPrincipal0.p1, SixHarmonicPrincipal0.p2, SixHarmonicPrincipal1.p3, SixHarmonicPrincipal1.p4, SixHarmonicPrincipal1.p5, SixHarmonicPrincipal2.p6, SixHarmonicPrincipal2.p7, SixHarmonicPrincipal2.p8, SixHarmonicPrincipal3.p9, SixHarmonicPrincipal3.p10, SixHarmonicPrincipal3.p11, SixHarmonicPrincipal4.p12, SixHarmonicPrincipal4.p13, SixHarmonicPrincipal4.p14, SixHarmonicPrincipal5.p15, SixPrincipal0Part0.p0, SixPrincipal0Part0.p1, SixPrincipal0Part0.p2, SixPrincipal7Part0.p3, SixPrincipal7Part1.p6]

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
    0 < value x p := by
  have hg (i : Fin 21) : 0 ≤ value (z ∘ first) (low i) := by
    fin_cases i
    · exact SixHarmonicPrincipal0.p0_nonneg _ cover
    · exact SixHarmonicPrincipal0.p1_nonneg _ cover
    · exact SixHarmonicPrincipal0.p2_nonneg _ cover
    · exact SixHarmonicPrincipal1.p3_nonneg _ cover
    · exact SixHarmonicPrincipal1.p4_nonneg _ cover
    · exact SixHarmonicPrincipal1.p5_nonneg _ cover
    · exact SixHarmonicPrincipal2.p6_nonneg _ cover
    · exact SixHarmonicPrincipal2.p7_nonneg _ cover
    · exact SixHarmonicPrincipal2.p8_nonneg _ cover
    · exact SixHarmonicPrincipal3.p9_nonneg _ cover
    · exact SixHarmonicPrincipal3.p10_nonneg _ cover
    · exact SixHarmonicPrincipal3.p11_nonneg _ cover
    · exact SixHarmonicPrincipal4.p12_nonneg _ cover
    · exact SixHarmonicPrincipal4.p13_nonneg _ cover
    · exact SixHarmonicPrincipal4.p14_nonneg _ cover
    · exact SixHarmonicPrincipal5.p15_nonneg _ cover
    · exact (SixPrincipal0Part0.p0_pos _ cover).le
    · exact SixPrincipal0Part0.p1_nonneg _ cover
    · exact SixPrincipal0Part0.p2_nonneg _ cover
    · exact SixPrincipal7Part0.p3_nonneg _ cover
    · exact SixPrincipal7Part1.p6_nonneg _ cover
  have h := HarmonicSection.sign_of_check 6 4 2 p low weights identity_checked x z hz hg
  obtain ⟨w,hw,hi⟩ : ∃ w ∈ weights, w.index = 16 := by decide +kernel
  apply h.2 ⟨w,hw,?_⟩
  rw [hi]
  exact SixPrincipal0Part0.p0_pos _ cover

end OMA.MDO4.SixHarmonic1Slice0
