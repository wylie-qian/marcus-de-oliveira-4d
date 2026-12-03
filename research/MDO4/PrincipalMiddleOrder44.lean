import MDO4.FiveChamberCoordinates
import MDO4.FiveSectionData
import MDO4.FourSectionData
import MDO4.RecursiveSectionCatalog
import MDO4.SectionDominance

/-! Two scalar four-axis signs and their two five-axis consequences. -/
namespace OMA.MDO4.PrincipalMiddleFactorSigns

open scoped BigOperators Matrix
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open SpectralOrbit (Unitary4)
open SectionFactorBudget (PositiveOnBudget)
open SectionPolynomial (Term value polynomial)
open FiveChamberCosts (joint)

noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 0

private abbrev cost (U : Unitary4) := ordinaryCost (weight U)
private abbrev limit (U : Unitary4) := -expectation (weight U) exceptional

private def part17 (a b d : ℝ) : ℝ := (1+a)*(1+b+d)+a^2*d-a*b*d

private def formula17 (a b c d : ℝ) : ℝ :=
  (1+b)*(1+c)^2*(1+b+d)*(part17 a b d+c*(1+a)*(1+b+d))

private def formula37 (a b c d : ℝ) : ℝ :=
  (1+b)*((1+a)*(1+b)+c*(1+b+d)+d)*((1+a+c)*FiveChamberCosts.crossed d a b+a*(1+a)*c*d)

private theorem powersFour (a b c d : ℕ) :
    let p : Fin 4 → ℕ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.elim0 : Fin 0 → ℕ))))
    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d := ⟨rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem value17 (x : Fin 4 → ℝ) :
    value x (FourSectionData.terms 17) = formula17 (x 0) (x 1) (x 2) (x 3) := by
  unfold formula17 part17
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_four, powersFour]
  ring

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem value37 (x : Fin 4 → ℝ) :
    value x (FourSectionData.terms 37) = formula37 (x 0) (x 1) (x 2) (x 3) := by
  unfold formula37 FiveChamberCosts.crossed
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_four, powersFour]
  ring

theorem row17_pos : PositiveOnBudget (FourSectionData.axes 17) (FourSectionData.terms 17) := by
  intro U x hx h
  rw [Fin.sum_univ_four] at h
  change x 0*cost U 0+x 1*cost U 3+x 2*cost U 5+x 3*cost U 9 < limit U at h
  have ha := hx 0
  have hb := hx 1
  have hc := hx 2
  have hd := hx 3
  have hg := FiveChamberCosts.dcf_nonneg U ha hb hd
    (by linarith only [h,mul_nonneg hc (ordinaryCost_nonneg U 5)])
  have hp : 0 < part17 (x 0) (x 1) (x 3) := by
    rw [show part17 (x 0) (x 1) (x 3) =
      1+x 0+x 0*x 1+x 0*x 3+(x 0)^2*x 3+joint (x 0) (x 1) (x 3) from by
        unfold part17 joint
        ring]
    exact add_pos_of_pos_of_nonneg (by positivity) hg
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, value17]
  unfold formula17
  positivity

theorem row37_pos : PositiveOnBudget (FourSectionData.axes 37) (FourSectionData.terms 37) := by
  intro U x hx h
  rw [Fin.sum_univ_four] at h
  change x 0*cost U 3+x 1*cost U 4+x 2*cost U 7+x 3*cost U 9 < limit U at h
  have ha := hx 0
  have hb := hx 1
  have hc := hx 2
  have hd := hx 3
  have hp := FiveChamberCosts.ccf_pos U hd ha hb
    (by linarith only [h,mul_nonneg hc (ordinaryCost_nonneg U 7)])
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, value37]
  unfold formula37
  positivity

theorem row31_pos : PositiveOnBudget (FiveSectionData.axes 31) (FiveSectionData.terms 31) := by
  intro U x hx h
  exact SectionDominance.evaluate_pos_of_check U 2 (Equiv.swap 1 2) 16
    (FiveSectionData.axes 31) (FourSectionData.axes 17) (by decide +kernel) 1 (by decide)
    [(1,2),(2,1)] _ _ (by decide +kernel) row17_pos x hx h

namespace Order44

open SectionExpression (Expr)
open FiveChamberCertificate (Certificate coordinate coordinate_value)
open FiveChamberGenerators FiveChamberCoordinates
open FiveSectionData (axes terms)
open SectionEmbedding (liftTable)

private def divisor105 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 1]⟩,
    ⟨1, ![0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0]⟩,
    ⟨2, ![1, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 1, 1]⟩,
    ⟨2, ![1, 1, 0, 0]⟩,
    ⟨-1, ![1, 1, 0, 1]⟩,
    ⟨1, ![1, 1, 1, 0]⟩,
    ⟨-1, ![1, 1, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 0]⟩,
    ⟨1, ![2, 0, 1, 1]⟩,
    ⟨1, ![2, 1, 0, 0]⟩,
    ⟨-1, ![2, 1, 0, 1]⟩]

private def quotient105 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 1]⟩,
    ⟨2, ![0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 1]⟩,
    ⟨2, ![0, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 1, 1]⟩,
    ⟨1, ![0, 2, 0, 0]⟩,
    ⟨1, ![0, 2, 1, 0]⟩,
    ⟨1, ![1, 0, 0, 0]⟩,
    ⟨2, ![1, 1, 0, 0]⟩,
    ⟨1, ![1, 2, 0, 0]⟩]

private theorem divisor105_pos : PositiveOnBudget (FourSectionData.axes 37) divisor105 :=
  SectionFactorBudget.positive_factor _ (FourSectionData.terms 37) _ quotient105
    row37_pos (by decide +kernel) (by decide +kernel)

private def costMap44_9 : Fin 3 ↪ Fin 5 := ⟨![0, 1, 3], by decide +kernel⟩

private def generator44_9 : Expr 5 := dcf costMap44_9

private def costMap44_104 : Fin 3 ↪ Fin 5 := ⟨![4, 1, 2], by decide +kernel⟩

private def generator44_104 : Expr 5 := crossed costMap44_104

private def faceMap44_105 : Fin 4 → Fin 5 := ![1, 2, 3, 4]

private def generator44_105 : Expr 5 := .table (liftTable faceMap44_105 divisor105)

private def generator44_106 : Expr 5 := differenceSquare 0 2 (1) (1)

private def generator44_107 : Expr 5 := differenceSquare 0 4 (1) (1)

private def generator44_108 : Expr 5 := differenceSquare 1 4 (1) (1)

private def generators44_0 : Fin 6 → Expr 5 := ![generator44_9, generator44_104, generator44_105, generator44_106, generator44_107, generator44_108]
private def strict44_0 : Fin 6 → Bool := ![false, true, true, false, false, false]
private def certificate44_0 : List (Certificate 5 6) := [
  ⟨[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 0]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 0]⟩],
   []⟩,
  ⟨[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 1]⟩,
    ⟨2, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 1]⟩,
    ⟨2, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0, 0]⟩,
    ⟨1, ![0, 0, 2, 1, 0]⟩,
    ⟨2, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 1]⟩,
    ⟨1, ![0, 1, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 1, 1]⟩,
    ⟨4, ![0, 1, 1, 0, 0]⟩,
    ⟨2, ![0, 1, 1, 1, 0]⟩,
    ⟨2, ![0, 1, 2, 0, 0]⟩,
    ⟨-1, ![0, 1, 2, 0, 1]⟩,
    ⟨1, ![0, 1, 2, 1, 0]⟩,
    ⟨-1, ![0, 1, 2, 1, 1]⟩,
    ⟨1, ![0, 2, 0, 0, 0]⟩,
    ⟨1, ![0, 2, 0, 1, 1]⟩,
    ⟨2, ![0, 2, 1, 0, 0]⟩,
    ⟨-1, ![0, 2, 1, 0, 1]⟩,
    ⟨1, ![0, 2, 1, 1, 1]⟩,
    ⟨1, ![0, 2, 2, 0, 0]⟩,
    ⟨-1, ![0, 2, 2, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 0, 1, 1]⟩,
    ⟨2, ![1, 0, 1, 0, 0]⟩,
    ⟨1, ![1, 0, 1, 0, 1]⟩,
    ⟨2, ![1, 0, 1, 1, 0]⟩,
    ⟨1, ![1, 0, 1, 1, 1]⟩,
    ⟨1, ![1, 0, 2, 0, 0]⟩,
    ⟨1, ![1, 0, 2, 1, 0]⟩,
    ⟨2, ![1, 1, 0, 0, 0]⟩,
    ⟨1, ![1, 1, 0, 0, 1]⟩,
    ⟨-1, ![1, 1, 0, 1, 1]⟩,
    ⟨4, ![1, 1, 1, 0, 0]⟩,
    ⟨1, ![1, 1, 1, 0, 1]⟩,
    ⟨1, ![1, 1, 1, 1, 0]⟩,
    ⟨-1, ![1, 1, 1, 1, 1]⟩,
    ⟨2, ![1, 1, 2, 0, 0]⟩,
    ⟨1, ![1, 1, 2, 1, 0]⟩,
    ⟨1, ![1, 2, 0, 0, 0]⟩,
    ⟨-1, ![1, 2, 0, 1, 0]⟩,
    ⟨2, ![1, 2, 1, 0, 0]⟩,
    ⟨-1, ![1, 2, 1, 1, 0]⟩,
    ⟨1, ![1, 2, 2, 0, 0]⟩,
    ⟨1, ![2, 0, 0, 1, 0]⟩,
    ⟨1, ![2, 0, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 1, 1, 0]⟩,
    ⟨1, ![2, 1, 0, 1, 0]⟩,
    ⟨1, ![2, 1, 1, 1, 0]⟩],
   [⟨34, ![0, 0, 0, 0, 0]⟩,
    ⟨4, ![0, 0, 0, 0, 1]⟩,
    ⟨2, ![0, 1, 0, 0, 0]⟩],
   [⟨34, ![0, 0, 0, 0, 0]⟩,
    ⟨38, ![0, 0, 0, 0, 1]⟩,
    ⟨4, ![0, 0, 0, 0, 2]⟩,
    ⟨34, ![0, 0, 0, 1, 0]⟩,
    ⟨38, ![0, 0, 0, 1, 1]⟩,
    ⟨4, ![0, 0, 0, 1, 2]⟩,
    ⟨38, ![0, 0, 1, 0, 0]⟩,
    ⟨8, ![0, 0, 1, 0, 1]⟩,
    ⟨36, ![0, 0, 1, 1, 0]⟩,
    ⟨4, ![0, 0, 2, 0, 0]⟩,
    ⟨2, ![0, 0, 2, 1, 0]⟩,
    ⟨104, ![0, 1, 0, 0, 0]⟩,
    ⟨82, ![0, 1, 0, 0, 1]⟩,
    ⟨8, ![0, 1, 0, 0, 2]⟩,
    ⟨70, ![0, 1, 0, 1, 0]⟩,
    ⟨78, ![0, 1, 0, 1, 1]⟩,
    ⟨8, ![0, 1, 0, 1, 2]⟩,
    ⟨150, ![0, 1, 1, 0, 0]⟩,
    ⟨18, ![0, 1, 1, 0, 1]⟩,
    ⟨108, ![0, 1, 1, 1, 0]⟩,
    ⟨20, ![0, 1, 1, 1, 1]⟩,
    ⟨46, ![0, 1, 2, 0, 0]⟩,
    ⟨38, ![0, 1, 2, 1, 0]⟩,
    ⟨108, ![0, 2, 0, 0, 0]⟩,
    ⟨50, ![0, 2, 0, 0, 1]⟩,
    ⟨4, ![0, 2, 0, 0, 2]⟩,
    ⟨38, ![0, 2, 0, 1, 0]⟩,
    ⟨42, ![0, 2, 0, 1, 1]⟩,
    ⟨4, ![0, 2, 0, 1, 2]⟩,
    ⟨188, ![0, 2, 1, 0, 0]⟩,
    ⟨22, ![0, 2, 1, 0, 1]⟩,
    ⟨76, ![0, 2, 1, 1, 0]⟩,
    ⟨80, ![0, 2, 2, 0, 0]⟩,
    ⟨38, ![0, 2, 2, 1, 0]⟩,
    ⟨2, ![0, 2, 2, 1, 1]⟩,
    ⟨40, ![0, 3, 0, 0, 0]⟩,
    ⟨6, ![0, 3, 0, 0, 1]⟩,
    ⟨2, ![0, 3, 0, 1, 0]⟩,
    ⟨80, ![0, 3, 1, 0, 0]⟩,
    ⟨8, ![0, 3, 1, 0, 1]⟩,
    ⟨40, ![0, 3, 2, 0, 0]⟩,
    ⟨2, ![0, 3, 2, 0, 1]⟩,
    ⟨2, ![0, 3, 2, 1, 0]⟩,
    ⟨2, ![0, 4, 0, 0, 0]⟩,
    ⟨4, ![0, 4, 1, 0, 0]⟩,
    ⟨2, ![0, 4, 2, 0, 0]⟩,
    ⟨34, ![1, 0, 0, 0, 0]⟩,
    ⟨38, ![1, 0, 0, 0, 1]⟩,
    ⟨4, ![1, 0, 0, 0, 2]⟩,
    ⟨34, ![1, 0, 0, 1, 0]⟩,
    ⟨34, ![1, 0, 0, 1, 1]⟩,
    ⟨68, ![1, 0, 1, 0, 0]⟩,
    ⟨42, ![1, 0, 1, 0, 1]⟩,
    ⟨4, ![1, 0, 1, 0, 2]⟩,
    ⟨68, ![1, 0, 1, 1, 0]⟩,
    ⟨38, ![1, 0, 1, 1, 1]⟩,
    ⟨1, ![1, 0, 1, 1, 2]⟩,
    ⟨34, ![1, 0, 2, 0, 0]⟩,
    ⟨4, ![1, 0, 2, 0, 1]⟩,
    ⟨34, ![1, 0, 2, 1, 0]⟩,
    ⟨4, ![1, 0, 2, 1, 1]⟩,
    ⟨70, ![1, 1, 0, 0, 0]⟩,
    ⟨44, ![1, 1, 0, 0, 1]⟩,
    ⟨4, ![1, 1, 0, 0, 2]⟩,
    ⟨70, ![1, 1, 0, 1, 0]⟩,
    ⟨40, ![1, 1, 0, 1, 1]⟩,
    ⟨4, ![1, 1, 0, 1, 2]⟩,
    ⟨140, ![1, 1, 1, 0, 0]⟩,
    ⟨52, ![1, 1, 1, 0, 1]⟩,
    ⟨4, ![1, 1, 1, 0, 2]⟩,
    ⟨106, ![1, 1, 1, 1, 0]⟩,
    ⟨70, ![1, 1, 2, 0, 0]⟩,
    ⟨8, ![1, 1, 2, 0, 1]⟩,
    ⟨36, ![1, 1, 2, 1, 0]⟩,
    ⟨4, ![1, 1, 2, 1, 1]⟩,
    ⟨38, ![1, 2, 0, 0, 0]⟩,
    ⟨6, ![1, 2, 0, 0, 1]⟩,
    ⟨38, ![1, 2, 0, 1, 0]⟩,
    ⟨2, ![1, 2, 0, 1, 1]⟩,
    ⟨76, ![1, 2, 1, 0, 0]⟩,
    ⟨10, ![1, 2, 1, 0, 1]⟩,
    ⟨29, ![1, 2, 1, 1, 0]⟩,
    ⟨2, ![1, 2, 1, 1, 1]⟩,
    ⟨38, ![1, 2, 2, 0, 0]⟩,
    ⟨4, ![1, 2, 2, 0, 1]⟩,
    ⟨2, ![1, 2, 2, 1, 0]⟩,
    ⟨2, ![1, 3, 0, 0, 0]⟩,
    ⟨2, ![1, 3, 0, 1, 0]⟩,
    ⟨4, ![1, 3, 1, 0, 0]⟩,
    ⟨2, ![1, 3, 1, 1, 0]⟩,
    ⟨2, ![1, 3, 2, 0, 0]⟩,
    ⟨34, ![2, 0, 0, 1, 0]⟩,
    ⟨38, ![2, 0, 0, 1, 1]⟩,
    ⟨4, ![2, 0, 0, 1, 2]⟩,
    ⟨34, ![2, 0, 1, 1, 0]⟩,
    ⟨4, ![2, 0, 1, 1, 1]⟩,
    ⟨36, ![2, 1, 0, 1, 0]⟩,
    ⟨4, ![2, 1, 0, 1, 1]⟩,
    ⟨32, ![2, 1, 1, 1, 0]⟩,
    ⟨4, ![2, 1, 1, 1, 1]⟩,
    ⟨2, ![2, 2, 0, 1, 0]⟩,
    ⟨2, ![2, 2, 1, 1, 0]⟩],
   [⟨⟨2, ![0, 0, 1, 0, 0]⟩, 1⟩,
    ⟨⟨4, ![0, 0, 1, 0, 1]⟩, 1⟩,
    ⟨⟨4, ![0, 0, 1, 1, 0]⟩, 1⟩,
    ⟨⟨4, ![0, 0, 1, 1, 1]⟩, 1⟩,
    ⟨⟨4, ![0, 1, 1, 0, 1]⟩, 1⟩,
    ⟨⟨4, ![1, 0, 0, 1, 1]⟩, 1⟩,
    ⟨⟨28, ![0, 0, 1, 0, 0]⟩, 2⟩,
    ⟨⟨2, ![0, 1, 0, 1, 1]⟩, 3⟩,
    ⟨⟨4, ![0, 1, 1, 1, 0]⟩, 4⟩,
    ⟨⟨3, ![1, 0, 1, 1, 0]⟩, 5⟩,
    ⟨⟨6, ![0, 0, 1, 0, 1]⟩, 0⟩]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem row44_0 (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes 44 i)) < -expectation (weight U) exceptional)
    (horder : x 1 ≤ x 0) : 0 < SectionBudget.evaluate x (polynomial (terms 44)) := by
  have h9 : 0 ≤ (generator44_9).value x :=
    dcf_nonneg U (axes 44) 0 costMap44_9 (by decide +kernel) x hx hc
  have h104 : 0 < (generator44_104).value x :=
    ccf_pos U (axes 44) 2 costMap44_104 (by decide +kernel) x hx hc
  have h105 : 0 < (generator44_105).value x :=
    lift_pos U 3 (FourSectionData.axes 37) (axes 44) faceMap44_105
      (by decide +kernel) (by decide +kernel) divisor105 divisor105_pos x hx hc
  have h106 : 0 ≤ (generator44_106).value x :=
    differenceSquare_nonneg x 0 2 (1) (1)
  have h107 : 0 ≤ (generator44_107).value x :=
    differenceSquare_nonneg x 0 4 (1) (1)
  have h108 : 0 ≤ (generator44_108).value x :=
    differenceSquare_nonneg x 1 4 (1) (1)
  have hg (i : Fin 6) : 0 ≤ (generators44_0 i).value x := by
    fin_cases i
    · exact h9
    · exact h104.le
    · exact h105.le
    · exact h106
    · exact h107
    · exact h108
  have hs (i : Fin 6) (hi : strict44_0 i = true) : 0 < (generators44_0 i).value x := by
    fin_cases i
    · change false = true at hi
      cases hi
    · exact h104
    · exact h105
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact ordered_product_pos 0 1 (by decide) 4 generators44_0 strict44_0 _ certificate44_0
    (by decide +kernel) (by decide +kernel) x hx horder hg hs

private def generators44_1 : Fin 3 → Expr 5 := ![generator44_9, generator44_104, generator44_105]
private def strict44_1 : Fin 3 → Bool := ![false, true, true]
private def certificate44_1 : List (Certificate 5 3) := [
  ⟨[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 0]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 1, 0, 0]⟩],
   []⟩,
  ⟨[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 1]⟩,
    ⟨2, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 1]⟩,
    ⟨2, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0, 0]⟩,
    ⟨1, ![0, 0, 2, 1, 0]⟩,
    ⟨2, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 1]⟩,
    ⟨1, ![0, 1, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 1, 1]⟩,
    ⟨4, ![0, 1, 1, 0, 0]⟩,
    ⟨2, ![0, 1, 1, 1, 0]⟩,
    ⟨2, ![0, 1, 2, 0, 0]⟩,
    ⟨-1, ![0, 1, 2, 0, 1]⟩,
    ⟨1, ![0, 1, 2, 1, 0]⟩,
    ⟨-1, ![0, 1, 2, 1, 1]⟩,
    ⟨1, ![0, 2, 0, 0, 0]⟩,
    ⟨1, ![0, 2, 0, 1, 1]⟩,
    ⟨2, ![0, 2, 1, 0, 0]⟩,
    ⟨-1, ![0, 2, 1, 0, 1]⟩,
    ⟨1, ![0, 2, 1, 1, 1]⟩,
    ⟨1, ![0, 2, 2, 0, 0]⟩,
    ⟨-1, ![0, 2, 2, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 0, 1, 1]⟩,
    ⟨2, ![1, 0, 1, 0, 0]⟩,
    ⟨1, ![1, 0, 1, 0, 1]⟩,
    ⟨2, ![1, 0, 1, 1, 0]⟩,
    ⟨1, ![1, 0, 1, 1, 1]⟩,
    ⟨1, ![1, 0, 2, 0, 0]⟩,
    ⟨1, ![1, 0, 2, 1, 0]⟩,
    ⟨2, ![1, 1, 0, 0, 0]⟩,
    ⟨1, ![1, 1, 0, 0, 1]⟩,
    ⟨-1, ![1, 1, 0, 1, 1]⟩,
    ⟨4, ![1, 1, 1, 0, 0]⟩,
    ⟨1, ![1, 1, 1, 0, 1]⟩,
    ⟨1, ![1, 1, 1, 1, 0]⟩,
    ⟨-1, ![1, 1, 1, 1, 1]⟩,
    ⟨2, ![1, 1, 2, 0, 0]⟩,
    ⟨1, ![1, 1, 2, 1, 0]⟩,
    ⟨1, ![1, 2, 0, 0, 0]⟩,
    ⟨-1, ![1, 2, 0, 1, 0]⟩,
    ⟨2, ![1, 2, 1, 0, 0]⟩,
    ⟨-1, ![1, 2, 1, 1, 0]⟩,
    ⟨1, ![1, 2, 2, 0, 0]⟩,
    ⟨1, ![2, 0, 0, 1, 0]⟩,
    ⟨1, ![2, 0, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 1, 1, 0]⟩,
    ⟨1, ![2, 1, 0, 1, 0]⟩,
    ⟨1, ![2, 1, 1, 1, 0]⟩],
   [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩],
   [⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨1, ![0, 0, 0, 2, 1]⟩,
    ⟨1, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 2, 0]⟩,
    ⟨2, ![0, 1, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 1, 1]⟩,
    ⟨1, ![0, 1, 0, 2, 1]⟩,
    ⟨2, ![0, 1, 1, 1, 0]⟩,
    ⟨1, ![0, 2, 0, 2, 1]⟩,
    ⟨1, ![0, 2, 1, 2, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 1]⟩,
    ⟨4, ![1, 0, 0, 1, 0]⟩,
    ⟨3, ![1, 0, 0, 1, 1]⟩,
    ⟨2, ![1, 0, 0, 2, 0]⟩,
    ⟨2, ![1, 0, 0, 2, 1]⟩,
    ⟨2, ![1, 0, 1, 0, 0]⟩,
    ⟨1, ![1, 0, 1, 0, 1]⟩,
    ⟨6, ![1, 0, 1, 1, 0]⟩,
    ⟨2, ![1, 0, 1, 1, 1]⟩,
    ⟨3, ![1, 0, 1, 2, 0]⟩,
    ⟨1, ![1, 0, 1, 2, 1]⟩,
    ⟨1, ![1, 0, 2, 0, 0]⟩,
    ⟨2, ![1, 0, 2, 1, 0]⟩,
    ⟨1, ![1, 0, 2, 2, 0]⟩,
    ⟨2, ![1, 1, 0, 0, 0]⟩,
    ⟨1, ![1, 1, 0, 0, 1]⟩,
    ⟨3, ![1, 1, 0, 1, 0]⟩,
    ⟨1, ![1, 1, 0, 2, 1]⟩,
    ⟨4, ![1, 1, 1, 0, 0]⟩,
    ⟨1, ![1, 1, 1, 0, 1]⟩,
    ⟨6, ![1, 1, 1, 1, 0]⟩,
    ⟨1, ![1, 1, 1, 2, 0]⟩,
    ⟨1, ![1, 1, 1, 2, 1]⟩,
    ⟨2, ![1, 1, 2, 0, 0]⟩,
    ⟨3, ![1, 1, 2, 1, 0]⟩,
    ⟨1, ![1, 1, 2, 2, 0]⟩,
    ⟨1, ![1, 2, 0, 0, 0]⟩,
    ⟨2, ![1, 2, 1, 0, 0]⟩,
    ⟨1, ![1, 2, 1, 1, 0]⟩,
    ⟨1, ![1, 2, 2, 0, 0]⟩,
    ⟨1, ![1, 2, 2, 1, 0]⟩,
    ⟨2, ![2, 0, 0, 0, 0]⟩,
    ⟨1, ![2, 0, 0, 0, 1]⟩,
    ⟨4, ![2, 0, 0, 1, 0]⟩,
    ⟨1, ![2, 0, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 2, 0]⟩,
    ⟨1, ![2, 0, 0, 2, 1]⟩,
    ⟨4, ![2, 0, 1, 0, 0]⟩,
    ⟨1, ![2, 0, 1, 0, 1]⟩,
    ⟨7, ![2, 0, 1, 1, 0]⟩,
    ⟨2, ![2, 0, 1, 2, 0]⟩,
    ⟨2, ![2, 0, 2, 0, 0]⟩,
    ⟨3, ![2, 0, 2, 1, 0]⟩,
    ⟨1, ![2, 0, 2, 2, 0]⟩,
    ⟨2, ![2, 1, 0, 0, 0]⟩,
    ⟨1, ![2, 1, 0, 1, 0]⟩,
    ⟨4, ![2, 1, 1, 0, 0]⟩,
    ⟨3, ![2, 1, 1, 1, 0]⟩,
    ⟨2, ![2, 1, 2, 0, 0]⟩,
    ⟨2, ![2, 1, 2, 1, 0]⟩,
    ⟨1, ![3, 0, 0, 0, 0]⟩,
    ⟨1, ![3, 0, 0, 1, 0]⟩,
    ⟨2, ![3, 0, 1, 0, 0]⟩,
    ⟨2, ![3, 0, 1, 1, 0]⟩,
    ⟨1, ![3, 0, 2, 0, 0]⟩,
    ⟨1, ![3, 0, 2, 1, 0]⟩],
   [⟨⟨1, ![0, 0, 1, 0, 0]⟩, 1⟩,
    ⟨⟨2, ![0, 0, 1, 1, 0]⟩, 1⟩,
    ⟨⟨1, ![0, 0, 1, 2, 0]⟩, 1⟩,
    ⟨⟨1, ![0, 1, 1, 0, 0]⟩, 1⟩,
    ⟨⟨1, ![0, 1, 1, 1, 0]⟩, 1⟩,
    ⟨⟨1, ![1, 0, 1, 0, 0]⟩, 1⟩,
    ⟨⟨1, ![1, 0, 1, 1, 0]⟩, 1⟩,
    ⟨⟨1, ![0, 0, 0, 0, 0]⟩, 2⟩,
    ⟨⟨1, ![0, 1, 0, 1, 0]⟩, 0⟩,
    ⟨⟨1, ![0, 1, 1, 1, 0]⟩, 0⟩]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem row44_1 (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes 44 i)) < -expectation (weight U) exceptional)
    (horder : x 0 ≤ x 1) : 0 < SectionBudget.evaluate x (polynomial (terms 44)) := by
  have h9 : 0 ≤ (generator44_9).value x :=
    dcf_nonneg U (axes 44) 0 costMap44_9 (by decide +kernel) x hx hc
  have h104 : 0 < (generator44_104).value x :=
    ccf_pos U (axes 44) 2 costMap44_104 (by decide +kernel) x hx hc
  have h105 : 0 < (generator44_105).value x :=
    lift_pos U 3 (FourSectionData.axes 37) (axes 44) faceMap44_105
      (by decide +kernel) (by decide +kernel) divisor105 divisor105_pos x hx hc
  have hg (i : Fin 3) : 0 ≤ (generators44_1 i).value x := by
    fin_cases i
    · exact h9
    · exact h104.le
    · exact h105.le
  have hs (i : Fin 3) (hi : strict44_1 i = true) : 0 < (generators44_1 i).value x := by
    fin_cases i
    · change false = true at hi
      cases hi
    · exact h104
    · exact h105
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact ordered_product_pos 1 0 (by decide) 3 generators44_1 strict44_1 _ certificate44_1
    (by decide +kernel) (by decide +kernel) x hx horder hg hs

theorem row44_pos : PositiveOnBudget (axes 44) (terms 44) := by
  intro U x hx hc
  rcases le_total (x 1) (x 0) with h | h
  · exact row44_0 U x hx hc h
  · exact row44_1 U x hx hc h

end Order44

end
end OMA.MDO4.PrincipalMiddleFactorSigns
