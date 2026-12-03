import MDO4.PrincipalPairClosed
import MDO4.GaleNumeratorBudget
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck
import MDO4.CompactBudgetCosts
import MDO4.CompactProjectedCosts
import MDO4.TripleSectionData
import MDO4.FourSectionData
import MDO4.FiveSectionData

/-! Closed section 45 with six cone decompositions and two explicit spectral signs. -/
namespace OMA.MDO4.TwoPrincipalProjected45

open scoped BigOperators Matrix
open SixSectionData (axes terms)
open SectionPolynomial (Term)
open SectionExpression (Expr)
open SectionFactorBudget (PositiveOnBudget)
open CompactChamberTable (Certificate constTable)
open FiveChamberCertificate (constant coordinate sub constant_value coordinate_value sub_value)
open CheckedGenerator CompactBudgetCosts
open CompactProjectedCosts (projectionSpec projection_proof)

set_option maxRecDepth 140000
set_option maxHeartbeats 160000000

private def spectral {s : ℕ} (a b c d : Expr s) : Expr s :=
  let one := constant 1
  let cd := Expr.mul c d
  let delta := Expr.add (.mul (.add one c) (.add one d)) (.mul a (sub one cd))
  let surplus := Expr.add (.mul (.add one a) (.add c d)) (.mul (.mul (constant 2) (sub one a)) cd)
  .add (.mul (sub one (.mul a b)) delta) (.mul a surplus)

private theorem spectral_pos {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hslack : 0 < 1-a*b) (hcross : 0 < (1+c)*(1+d)+a*(1-c*d)) :
    0 < (1-a*b)*((1+c)*(1+d)+a*(1-c*d)) + a*((1+a)*(c+d)+2*(1-a)*(c*d)) := by
  apply add_pos_of_pos_of_nonneg (mul_pos hslack hcross)
  apply mul_nonneg ha
  by_cases hle : a ≤ 1
  · exact add_nonneg (mul_nonneg (by linarith only [ha]) (add_nonneg hc hd))
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)) (mul_nonneg hc hd))
  by_cases H : 2*(1+a) ≤ (a-1)*(c+d)
  · nlinarith only [H,hcross]
  have ht := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge H)) (add_nonneg hc hd)
  have sq := mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hle))) (sq_nonneg (c-d))
  nlinarith only [ht,sq]

def divisor1 : List (Term 3) := [⟨1, ![0, 0, 0]⟩,
    ⟨1, ![0, 0, 1]⟩,
    ⟨1, ![1, 0, 0]⟩,
    ⟨1, ![1, 0, 1]⟩,
    ⟨-1, ![1, 1, 0]⟩,
    ⟨-1, ![1, 1, 1]⟩,
    ⟨1, ![2, 0, 1]⟩,
    ⟨-1, ![2, 1, 0]⟩]

private def donorGenerators1 : Fin 1 → Spec 3 :=
  ![.slack 0 1]

private def donorCertificate1 : Certificate 3 1 :=
  ⟨divisor1, [⟨1, ![0,0,0]⟩],
   ![[⟨1, ![0,0,0]⟩, ⟨1, ![0,0,1]⟩, ⟨1, ![1,0,0]⟩]], [], 0, ![2,1,1], 32⟩

private theorem donorChecked1 : check (TripleSectionData.axes 3) donorGenerators1 donorCertificate1 = true := by
  decide +kernel

private theorem divisor1_pos : PositiveOnBudget (TripleSectionData.axes 3) divisor1 :=
  section_pos (TripleSectionData.axes 3) donorGenerators1 donorCertificate1 donorChecked1
    True.intro

def divisor21 : List (Term 3) := [⟨1, ![0, 0, 0]⟩,
    ⟨1, ![0, 0, 1]⟩,
    ⟨1, ![1, 0, 0]⟩,
    ⟨1, ![1, 0, 1]⟩,
    ⟨-1, ![1, 1, 0]⟩,
    ⟨-1, ![1, 1, 1]⟩,
    ⟨1, ![2, 0, 1]⟩,
    ⟨-1, ![2, 1, 0]⟩]

private def donorGenerators21 : Fin 1 → Spec 3 :=
  ![.slack 0 1]

private def donorCertificate21 : Certificate 3 1 :=
  ⟨divisor21, [⟨1, ![0,0,0]⟩],
   ![[⟨1, ![0,0,0]⟩, ⟨1, ![0,0,1]⟩, ⟨1, ![1,0,0]⟩]], [], 0, ![2,1,1], 32⟩

private theorem donorChecked21 : check (TripleSectionData.axes 3) donorGenerators21 donorCertificate21 = true := by
  decide +kernel

private theorem divisor21_pos : PositiveOnBudget (TripleSectionData.axes 3) divisor21 :=
  section_pos (TripleSectionData.axes 3) donorGenerators21 donorCertificate21 donorChecked21
    True.intro

def divisor86 : List (Term 3) := [⟨1, ![0, 0, 0]⟩,
    ⟨1, ![0, 0, 1]⟩,
    ⟨1, ![0, 1, 0]⟩,
    ⟨1, ![0, 1, 1]⟩,
    ⟨1, ![1, 0, 0]⟩,
    ⟨1, ![1, 0, 1]⟩,
    ⟨1, ![1, 1, 0]⟩,
    ⟨1, ![1, 1, 1]⟩,
    ⟨1, ![2, 0, 1]⟩,
    ⟨1, ![2, 1, 0]⟩,
    ⟨-2, ![2, 1, 1]⟩]

private theorem divisor86_pos : PositiveOnBudget (TripleSectionData.axes 13) divisor86 := by
  intro U x hx hc
  let embed : Fin 3 ↪ Fin 3 := ⟨![0,1,2], by decide +kernel⟩
  have cross := FiveChamberGenerators.dff_pos U (TripleSectionData.axes 13) 0 embed (by decide +kernel) x hx hc
  rw [FiveChamberGenerators.crossed_value] at cross
  change 0 < (1+x 1)*(1+x 2)+x 0*(1-x 1*x 2) at cross
  have h := spectral_pos (b:=0) (hx 0) (hx 1) (hx 2) (by simp) cross
  have eq := SectionExpression.value_eq_of_check 3 (.table divisor86)
    (spectral (coordinate 0) (constant 0) (coordinate 1) (coordinate 2)) (by decide +kernel) x
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  change SectionPolynomial.value x divisor86 = _ at eq
  rw [eq]
  simpa only [spectral, sub_value, Expr.value, constant_value, coordinate_value, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero] using h

def divisor124 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 1]⟩,
    ⟨1, ![0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 1]⟩,
    ⟨1, ![0, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 1, 1]⟩,
    ⟨1, ![0, 2, 0, 1]⟩,
    ⟨1, ![0, 2, 1, 1]⟩,
    ⟨1, ![1, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 1, 1]⟩,
    ⟨-1, ![1, 1, 1, 1]⟩,
    ⟨-1, ![1, 2, 0, 0]⟩,
    ⟨1, ![1, 2, 0, 1]⟩,
    ⟨-1, ![1, 2, 1, 0]⟩,
    ⟨1, ![2, 0, 1, 0]⟩,
    ⟨1, ![2, 0, 1, 1]⟩,
    ⟨-1, ![2, 1, 0, 0]⟩,
    ⟨-1, ![2, 1, 0, 1]⟩,
    ⟨1, ![2, 1, 1, 0]⟩,
    ⟨-1, ![2, 2, 0, 0]⟩]

private def donorGenerators124 : Fin 2 → Spec 4 :=
  ![.slack 0 1,.square 0 1 1 1]

private def donorCertificate124 : Certificate 4 2 :=
  ⟨divisor124, [⟨2, ![0,0,0,0]⟩],
   ![[⟨2, ![0,0,0,0]⟩, ⟨2, ![0,1,0,0]⟩, ⟨2, ![0,1,1,0]⟩, ⟨2, ![1,0,0,0]⟩, ⟨2, ![1,0,0,1]⟩, ⟨2, ![1,1,0,0]⟩],[⟨1, ![0,0,1,1]⟩]], [], 0, ![2,2,1,1], 32⟩

private theorem donorChecked124 : check (FourSectionData.axes 11) donorGenerators124 donorCertificate124 = true := by
  decide +kernel

private theorem divisor124_pos : PositiveOnBudget (FourSectionData.axes 11) divisor124 :=
  section_pos (FourSectionData.axes 11) donorGenerators124 donorCertificate124 donorChecked124
    True.intro

def divisor159 : List (Term 3) := [⟨1, ![0, 0, 0]⟩,
    ⟨1, ![0, 0, 1]⟩,
    ⟨1, ![1, 0, 0]⟩,
    ⟨1, ![1, 0, 1]⟩,
    ⟨-1, ![1, 1, 0]⟩,
    ⟨-1, ![1, 1, 1]⟩,
    ⟨1, ![2, 0, 1]⟩,
    ⟨-1, ![2, 1, 0]⟩]

private def donorGenerators159 : Fin 1 → Spec 3 :=
  ![.slack 0 1]

private def donorCertificate159 : Certificate 3 1 :=
  ⟨divisor159, [⟨1, ![0,0,0]⟩],
   ![[⟨1, ![0,0,0]⟩, ⟨1, ![0,0,1]⟩, ⟨1, ![1,0,0]⟩]], [], 0, ![2,1,1], 32⟩

private theorem donorChecked159 : check (TripleSectionData.axes 3) donorGenerators159 donorCertificate159 = true := by
  decide +kernel

private theorem divisor159_pos : PositiveOnBudget (TripleSectionData.axes 3) divisor159 :=
  section_pos (TripleSectionData.axes 3) donorGenerators159 donorCertificate159 donorChecked159
    True.intro

def divisor160 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 1]⟩,
    ⟨1, ![1, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 1, 1]⟩,
    ⟨-1, ![1, 1, 0, 0]⟩,
    ⟨-1, ![1, 1, 0, 1]⟩,
    ⟨-1, ![1, 1, 1, 0]⟩,
    ⟨-1, ![1, 1, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 1, 0]⟩,
    ⟨-2, ![2, 0, 1, 1]⟩,
    ⟨-1, ![2, 1, 0, 0]⟩,
    ⟨1, ![2, 1, 1, 1]⟩]

private theorem divisor160_pos : PositiveOnBudget (FourSectionData.axes 10) divisor160 := by
  intro U x hx hc
  let embed : Fin 3 ↪ Fin 4 := ⟨![0,2,3], by decide +kernel⟩
  have cross := FiveChamberGenerators.dff_pos U (FourSectionData.axes 10) 0 embed (by decide +kernel) x hx hc
  rw [FiveChamberGenerators.crossed_value] at cross
  change 0 < (1+x 2)*(1+x 3)+x 0*(1-x 2*x 3) at cross
  have slack0 := FiveChamberGenerators.slack_pos U (FourSectionData.axes 10) 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) x hx hc
  have slack : 0 < 1 - x 0 * x 1 := by
    simpa only [FiveChamberGenerators.slack, sub_value, Expr.value, constant_value, coordinate_value,
      Int.cast_one] using slack0
  have h := spectral_pos (b:=(x 1)) (hx 0) (hx 2) (hx 3) slack cross
  have eq := SectionExpression.value_eq_of_check 3 (.table divisor160)
    (spectral (coordinate 0) (coordinate 1) (coordinate 2) (coordinate 3)) (by decide +kernel) x
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  change SectionPolynomial.value x divisor160 = _ at eq
  rw [eq]
  simpa only [spectral, sub_value, Expr.value, constant_value, coordinate_value, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero] using h

def divisor161 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨2, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 0, 2]⟩,
    ⟨2, ![0, 0, 0, 1, 0]⟩,
    ⟨4, ![0, 0, 0, 1, 1]⟩,
    ⟨2, ![0, 0, 0, 1, 2]⟩,
    ⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨2, ![0, 0, 0, 2, 1]⟩,
    ⟨1, ![0, 0, 0, 2, 2]⟩,
    ⟨2, ![0, 0, 1, 0, 0]⟩,
    ⟨4, ![0, 0, 1, 0, 1]⟩,
    ⟨2, ![0, 0, 1, 0, 2]⟩,
    ⟨4, ![0, 0, 1, 1, 0]⟩,
    ⟨8, ![0, 0, 1, 1, 1]⟩,
    ⟨4, ![0, 0, 1, 1, 2]⟩,
    ⟨2, ![0, 0, 1, 2, 0]⟩,
    ⟨4, ![0, 0, 1, 2, 1]⟩,
    ⟨2, ![0, 0, 1, 2, 2]⟩,
    ⟨1, ![0, 0, 2, 0, 0]⟩,
    ⟨2, ![0, 0, 2, 0, 1]⟩,
    ⟨1, ![0, 0, 2, 0, 2]⟩,
    ⟨2, ![0, 0, 2, 1, 0]⟩,
    ⟨4, ![0, 0, 2, 1, 1]⟩,
    ⟨2, ![0, 0, 2, 1, 2]⟩,
    ⟨1, ![0, 0, 2, 2, 0]⟩,
    ⟨2, ![0, 0, 2, 2, 1]⟩,
    ⟨1, ![0, 0, 2, 2, 2]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨2, ![1, 0, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 2]⟩,
    ⟨2, ![1, 0, 0, 1, 0]⟩,
    ⟨4, ![1, 0, 0, 1, 1]⟩,
    ⟨2, ![1, 0, 0, 1, 2]⟩,
    ⟨1, ![1, 0, 0, 2, 0]⟩,
    ⟨2, ![1, 0, 0, 2, 1]⟩,
    ⟨1, ![1, 0, 0, 2, 2]⟩,
    ⟨2, ![1, 0, 1, 0, 0]⟩,
    ⟨4, ![1, 0, 1, 0, 1]⟩,
    ⟨2, ![1, 0, 1, 0, 2]⟩,
    ⟨4, ![1, 0, 1, 1, 0]⟩,
    ⟨10, ![1, 0, 1, 1, 1]⟩,
    ⟨6, ![1, 0, 1, 1, 2]⟩,
    ⟨2, ![1, 0, 1, 2, 0]⟩,
    ⟨6, ![1, 0, 1, 2, 1]⟩,
    ⟨4, ![1, 0, 1, 2, 2]⟩,
    ⟨1, ![1, 0, 2, 0, 0]⟩,
    ⟨2, ![1, 0, 2, 0, 1]⟩,
    ⟨1, ![1, 0, 2, 0, 2]⟩,
    ⟨2, ![1, 0, 2, 1, 0]⟩,
    ⟨6, ![1, 0, 2, 1, 1]⟩,
    ⟨4, ![1, 0, 2, 1, 2]⟩,
    ⟨1, ![1, 0, 2, 2, 0]⟩,
    ⟨4, ![1, 0, 2, 2, 1]⟩,
    ⟨3, ![1, 0, 2, 2, 2]⟩,
    ⟨-1, ![1, 1, 0, 0, 0]⟩,
    ⟨-2, ![1, 1, 0, 0, 1]⟩,
    ⟨-1, ![1, 1, 0, 0, 2]⟩,
    ⟨-2, ![1, 1, 0, 1, 0]⟩,
    ⟨-4, ![1, 1, 0, 1, 1]⟩,
    ⟨-2, ![1, 1, 0, 1, 2]⟩,
    ⟨-1, ![1, 1, 0, 2, 0]⟩,
    ⟨-2, ![1, 1, 0, 2, 1]⟩,
    ⟨-1, ![1, 1, 0, 2, 2]⟩,
    ⟨-2, ![1, 1, 1, 0, 0]⟩,
    ⟨-4, ![1, 1, 1, 0, 1]⟩,
    ⟨-2, ![1, 1, 1, 0, 2]⟩,
    ⟨-4, ![1, 1, 1, 1, 0]⟩,
    ⟨-8, ![1, 1, 1, 1, 1]⟩,
    ⟨-4, ![1, 1, 1, 1, 2]⟩,
    ⟨-2, ![1, 1, 1, 2, 0]⟩,
    ⟨-4, ![1, 1, 1, 2, 1]⟩,
    ⟨-2, ![1, 1, 1, 2, 2]⟩,
    ⟨-1, ![1, 1, 2, 0, 0]⟩,
    ⟨-2, ![1, 1, 2, 0, 1]⟩,
    ⟨-1, ![1, 1, 2, 0, 2]⟩,
    ⟨-2, ![1, 1, 2, 1, 0]⟩,
    ⟨-4, ![1, 1, 2, 1, 1]⟩,
    ⟨-2, ![1, 1, 2, 1, 2]⟩,
    ⟨-1, ![1, 1, 2, 2, 0]⟩,
    ⟨-2, ![1, 1, 2, 2, 1]⟩,
    ⟨-1, ![1, 1, 2, 2, 2]⟩,
    ⟨1, ![2, 0, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 0, 0, 2]⟩,
    ⟨1, ![2, 0, 0, 1, 0]⟩,
    ⟨-1, ![2, 0, 0, 1, 2]⟩,
    ⟨1, ![2, 0, 0, 2, 0]⟩,
    ⟨-1, ![2, 0, 0, 2, 1]⟩,
    ⟨-2, ![2, 0, 0, 2, 2]⟩,
    ⟨2, ![2, 0, 1, 0, 1]⟩,
    ⟨2, ![2, 0, 1, 0, 2]⟩,
    ⟨2, ![2, 0, 1, 1, 0]⟩,
    ⟨1, ![2, 0, 1, 1, 1]⟩,
    ⟨-1, ![2, 0, 1, 1, 2]⟩,
    ⟨2, ![2, 0, 1, 2, 0]⟩,
    ⟨-1, ![2, 0, 1, 2, 1]⟩,
    ⟨-3, ![2, 0, 1, 2, 2]⟩,
    ⟨1, ![2, 0, 2, 0, 1]⟩,
    ⟨1, ![2, 0, 2, 0, 2]⟩,
    ⟨1, ![2, 0, 2, 1, 0]⟩,
    ⟨1, ![2, 0, 2, 1, 1]⟩,
    ⟨1, ![2, 0, 2, 2, 0]⟩,
    ⟨-1, ![2, 1, 0, 0, 0]⟩,
    ⟨-1, ![2, 1, 0, 0, 1]⟩,
    ⟨-1, ![2, 1, 0, 1, 0]⟩,
    ⟨1, ![2, 1, 0, 1, 2]⟩,
    ⟨1, ![2, 1, 0, 2, 1]⟩,
    ⟨1, ![2, 1, 0, 2, 2]⟩,
    ⟨-2, ![2, 1, 1, 0, 0]⟩,
    ⟨-2, ![2, 1, 1, 0, 1]⟩,
    ⟨-2, ![2, 1, 1, 1, 0]⟩,
    ⟨-1, ![2, 1, 1, 1, 1]⟩,
    ⟨1, ![2, 1, 1, 1, 2]⟩,
    ⟨1, ![2, 1, 1, 2, 1]⟩,
    ⟨1, ![2, 1, 1, 2, 2]⟩,
    ⟨-1, ![2, 1, 2, 0, 0]⟩,
    ⟨-1, ![2, 1, 2, 0, 1]⟩,
    ⟨-1, ![2, 1, 2, 1, 0]⟩,
    ⟨-1, ![2, 1, 2, 1, 1]⟩]

private def donorGenerators161 : Fin 4 → Spec 5 :=
  ![.dff 0 ![0,3,4],.slack 0 1,.product (.slack 0 1) (.dff 0 ![0,3,4]),.square 3 4 1 1]

private def donorCertificate161 : Certificate 5 4 :=
  ⟨divisor161, [⟨1, ![0,0,0,0,0]⟩],
   ![[⟨1, ![1,0,0,0,1]⟩, ⟨1, ![1,0,0,1,0]⟩, ⟨2, ![1,0,0,1,1]⟩, ⟨2, ![1,0,1,0,1]⟩, ⟨2, ![1,0,1,1,0]⟩, ⟨5, ![1,0,1,1,1]⟩],[⟨1, ![1,0,1,1,1]⟩, ⟨1, ![1,0,1,1,2]⟩, ⟨1, ![1,0,1,2,1]⟩, ⟨1, ![1,0,1,2,2]⟩, ⟨1, ![1,0,2,1,1]⟩, ⟨1, ![1,0,2,1,2]⟩, ⟨1, ![1,0,2,2,1]⟩, ⟨1, ![1,0,2,2,2]⟩],[⟨1, ![0,0,0,0,0]⟩, ⟨1, ![0,0,0,0,1]⟩, ⟨1, ![0,0,0,1,0]⟩, ⟨1, ![0,0,0,1,1]⟩, ⟨2, ![0,0,1,0,0]⟩, ⟨2, ![0,0,1,0,1]⟩, ⟨2, ![0,0,1,1,0]⟩, ⟨2, ![0,0,1,1,1]⟩, ⟨1, ![0,0,2,0,0]⟩, ⟨1, ![0,0,2,0,1]⟩, ⟨1, ![0,0,2,1,0]⟩, ⟨1, ![0,0,2,1,1]⟩],[⟨1, ![2,0,0,0,0]⟩, ⟨2, ![2,0,1,0,0]⟩]], [], 0, ![2,1,2,2,2], 32⟩

private theorem donorChecked161 : check (FiveSectionData.axes 23) donorGenerators161 donorCertificate161 = true := by
  decide +kernel

private theorem divisor161_pos : PositiveOnBudget (FiveSectionData.axes 23) divisor161 :=
  section_pos (FiveSectionData.axes 23) donorGenerators161 donorCertificate161 donorChecked161
    ⟨⟨True.intro, True.intro⟩, True.intro⟩

def divisor163 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 1]⟩,
    ⟨1, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 1]⟩,
    ⟨1, ![0, 1, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 1, 1]⟩,
    ⟨1, ![0, 1, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 1]⟩,
    ⟨1, ![0, 1, 1, 1, 0]⟩,
    ⟨1, ![0, 2, 0, 0, 1]⟩,
    ⟨1, ![0, 2, 0, 1, 1]⟩,
    ⟨1, ![0, 2, 1, 0, 1]⟩,
    ⟨1, ![0, 2, 1, 1, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 0, 1, 1]⟩,
    ⟨1, ![1, 0, 1, 0, 0]⟩,
    ⟨1, ![1, 0, 1, 0, 1]⟩,
    ⟨1, ![1, 0, 1, 1, 0]⟩,
    ⟨-1, ![1, 1, 0, 1, 1]⟩,
    ⟨-2, ![1, 1, 1, 1, 1]⟩,
    ⟨-1, ![1, 2, 0, 0, 0]⟩,
    ⟨1, ![1, 2, 0, 0, 1]⟩,
    ⟨-1, ![1, 2, 0, 1, 0]⟩,
    ⟨-1, ![1, 2, 1, 0, 0]⟩,
    ⟨1, ![1, 2, 1, 0, 1]⟩,
    ⟨-1, ![1, 2, 1, 1, 0]⟩,
    ⟨1, ![2, 0, 0, 1, 0]⟩,
    ⟨1, ![2, 0, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 1, 1, 0]⟩,
    ⟨1, ![2, 0, 1, 1, 1]⟩,
    ⟨-1, ![2, 1, 0, 0, 0]⟩,
    ⟨-1, ![2, 1, 0, 0, 1]⟩,
    ⟨1, ![2, 1, 0, 1, 0]⟩,
    ⟨-1, ![2, 1, 1, 0, 0]⟩,
    ⟨-1, ![2, 1, 1, 0, 1]⟩,
    ⟨1, ![2, 1, 1, 1, 0]⟩,
    ⟨-1, ![2, 2, 0, 0, 0]⟩,
    ⟨-1, ![2, 2, 1, 0, 0]⟩]

private def donorGenerators163 : Fin 2 → Spec 5 :=
  ![.slack 0 1,.square 0 1 1 1]

private def donorCertificate163 : Certificate 5 2 :=
  ⟨divisor163, [⟨2, ![0,0,0,0,0]⟩],
   ![[⟨2, ![0,0,0,0,0]⟩, ⟨2, ![0,0,1,0,0]⟩, ⟨2, ![0,1,0,0,0]⟩, ⟨2, ![0,1,0,1,0]⟩, ⟨2, ![0,1,1,0,0]⟩, ⟨2, ![0,1,1,1,0]⟩, ⟨2, ![1,0,0,0,0]⟩, ⟨2, ![1,0,0,0,1]⟩, ⟨2, ![1,0,1,0,0]⟩, ⟨2, ![1,0,1,0,1]⟩, ⟨2, ![1,1,0,0,0]⟩, ⟨2, ![1,1,1,0,0]⟩],[⟨1, ![0,0,0,1,1]⟩, ⟨2, ![0,0,1,1,1]⟩]], [], 0, ![2,2,1,1,1], 32⟩

private theorem donorChecked163 : check (FiveSectionData.axes 25) donorGenerators163 donorCertificate163 = true := by
  decide +kernel

private theorem divisor163_pos : PositiveOnBudget (FiveSectionData.axes 25) divisor163 :=
  section_pos (FiveSectionData.axes 25) donorGenerators163 donorCertificate163 donorChecked163
    True.intro

private def donor2 : Donor 3 := ⟨TripleSectionData.axes 3, divisor1⟩

private def donor3 : Donor 3 := ⟨TripleSectionData.axes 3, divisor21⟩

private def donor7 : Donor 4 := ⟨FourSectionData.axes 11, divisor124⟩

private def donor11 : Donor 3 := ⟨TripleSectionData.axes 13, divisor86⟩

private def donor12 : Donor 3 := ⟨TripleSectionData.axes 3, divisor159⟩

private def donor13 : Donor 4 := ⟨FourSectionData.axes 10, divisor160⟩

private def donor14 : Donor 5 := ⟨FiveSectionData.axes 23, divisor161⟩

private def donor15 : Donor 5 := ⟨FiveSectionData.axes 25, divisor163⟩

private def source45_86 : Spec 6 := .lift 0 ![0, 3, 4] donor11

private def generators45 : Fin 21 → Spec 6 := ![.slack 1 0,
    .lift 0 ![0, 1, 3] donor2,
    .square 0 1 (1) (1),
    .square 1 3 (1) (1),
    .lift 2 ![1, 0, 5] donor3,
    source45_86,
    .square 0 3 (1) (1),
    .square 3 4 (1) (1),
    .dff 0 ![0, 3, 4],
    .lift 0 ![0, 1, 3, 5] donor7,
    .square 0 2 (1) (1),
    .square 1 2 (1) (1),
    .square 2 3 (1) (1),
    .lift 16 ![0, 1, 4] donor12,
    .lift 0 ![0, 1, 3, 4] donor13,
    .lift 0 ![0, 1, 2, 3, 4] donor14,
    .lift 2 ![1, 0, 2, 5, 4] donor15,
    .square 0 4 (1) (1),
    .square 1 4 (1) (1),
    .square 2 4 (1) (1),
    projectionSpec (axes 45) 0 1 2 source45_86]

private def certificate45 : Certificate 6 21 :=
  ⟨terms 45,
   [⟨374971784, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨14046596, ![0, 1, 0, 0, 0, 0]⟩,
    ⟨86719648, ![1, 0, 0, 0, 0, 0]⟩],
   ![[⟨24799876, ![0, 1, 0, 1, 1, 1]⟩,
    ⟨522613066, ![0, 1, 0, 1, 2, 1]⟩,
    ⟨380647512, ![0, 1, 0, 2, 1, 1]⟩,
    ⟨631307746, ![0, 1, 0, 2, 2, 1]⟩,
    ⟨310118496, ![0, 1, 1, 2, 1, 1]⟩,
    ⟨72673052, ![0, 1, 2, 2, 1, 1]⟩,
    ⟨14046596, ![0, 2, 0, 0, 1, 1]⟩,
    ⟨14046596, ![0, 2, 0, 0, 2, 1]⟩,
    ⟨14046596, ![0, 2, 0, 1, 0, 1]⟩,
    ⟨14046596, ![0, 2, 0, 1, 2, 1]⟩,
    ⟨14046596, ![0, 2, 0, 2, 0, 1]⟩,
    ⟨119103612, ![0, 2, 0, 2, 1, 1]⟩,
    ⟨14046596, ![0, 2, 0, 2, 2, 1]⟩,
    ⟨11106976, ![0, 2, 1, 0, 1, 1]⟩,
    ⟨16393444, ![0, 2, 1, 0, 2, 1]⟩,
    ⟨28093192, ![0, 2, 1, 1, 0, 1]⟩,
    ⟨67293360, ![0, 2, 1, 1, 1, 1]⟩,
    ⟨39200168, ![0, 2, 1, 1, 2, 1]⟩,
    ⟨28093192, ![0, 2, 1, 2, 0, 1]⟩,
    ⟨14046596, ![0, 2, 1, 2, 1, 1]⟩,
    ⟨28093192, ![0, 2, 1, 2, 2, 1]⟩,
    ⟨2440072, ![0, 2, 2, 1, 0, 1]⟩,
    ⟨2440072, ![0, 2, 2, 1, 1, 1]⟩,
    ⟨14046596, ![0, 2, 2, 2, 1, 1]⟩,
    ⟨191372052, ![1, 0, 0, 0, 0, 1]⟩,
    ⟨40486930, ![1, 0, 0, 0, 0, 2]⟩,
    ⟨86719648, ![1, 0, 0, 2, 1, 2]⟩,
    ⟨661216670, ![1, 0, 1, 0, 0, 1]⟩,
    ⟨40132538, ![1, 0, 1, 0, 0, 2]⟩,
    ⟨173439296, ![1, 0, 1, 1, 2, 2]⟩,
    ⟨30533264, ![1, 0, 1, 2, 1, 2]⟩,
    ⟨316345328, ![1, 0, 2, 0, 0, 1]⟩,
    ⟨276645612, ![1, 0, 2, 0, 1, 1]⟩,
    ⟨173439296, ![1, 0, 2, 1, 1, 2]⟩,
    ⟨173439296, ![1, 0, 2, 1, 2, 1]⟩,
    ⟨59122952, ![1, 1, 0, 1, 0, 1]⟩,
    ⟨89174848, ![1, 1, 0, 1, 2, 1]⟩,
    ⟨172516054, ![1, 1, 0, 2, 2, 1]⟩,
    ⟨23433988, ![1, 1, 1, 1, 2, 1]⟩,
    ⟨107934504, ![1, 1, 1, 2, 1, 1]⟩,
    ⟨424279832, ![1, 1, 1, 2, 2, 1]⟩,
    ⟨28093192, ![1, 1, 2, 1, 0, 1]⟩,
    ⟨112372768, ![1, 1, 2, 1, 1, 1]⟩,
    ⟨86719648, ![1, 1, 2, 2, 1, 1]⟩,
    ⟨28186874, ![1, 2, 0, 0, 1, 1]⟩,
    ⟨14046596, ![1, 2, 0, 1, 0, 1]⟩,
    ⟨14046596, ![1, 2, 0, 1, 1, 1]⟩,
    ⟨59172781, ![1, 2, 1, 0, 0, 1]⟩,
    ⟨40894318, ![1, 2, 1, 0, 1, 1]⟩,
    ⟨28093192, ![1, 2, 1, 1, 0, 1]⟩,
    ⟨14046596, ![1, 2, 1, 1, 1, 1]⟩,
    ⟨35116490, ![1, 2, 2, 0, 0, 1]⟩,
    ⟨2440072, ![1, 2, 2, 1, 0, 1]⟩,
    ⟨14046596, ![2, 0, 0, 0, 1, 2]⟩,
    ⟨14046596, ![2, 0, 0, 1, 0, 2]⟩,
    ⟨21679912, ![2, 0, 1, 0, 1, 2]⟩,
    ⟨71453016, ![2, 0, 1, 1, 0, 2]⟩,
    ⟨14046596, ![2, 0, 2, 1, 0, 1]⟩,
    ⟨201532488, ![2, 0, 2, 1, 1, 1]⟩,
    ⟨3858880, ![2, 1, 0, 0, 0, 1]⟩,
    ⟨99733572, ![2, 1, 0, 1, 1, 1]⟩,
    ⟨28093192, ![2, 1, 1, 0, 0, 1]⟩,
    ⟨41665674, ![2, 1, 1, 1, 0, 1]⟩,
    ⟨28093192, ![2, 1, 2, 0, 0, 1]⟩,
    ⟨14046596, ![2, 1, 2, 1, 0, 1]⟩],
   [⟨14046596, ![0, 0, 0, 0, 1, 2]⟩,
    ⟨7633316, ![0, 0, 1, 0, 1, 2]⟩,
    ⟨72673052, ![0, 0, 2, 1, 0, 2]⟩,
    ⟨328079510, ![0, 1, 0, 1, 1, 1]⟩,
    ⟨8698786, ![0, 1, 0, 1, 2, 1]⟩,
    ⟨126419364, ![0, 1, 1, 1, 1, 1]⟩,
    ⟨78552292, ![0, 1, 1, 1, 2, 1]⟩,
    ⟨72673052, ![1, 0, 0, 1, 0, 2]⟩,
    ⟨50519026, ![1, 0, 1, 0, 1, 1]⟩,
    ⟨58626456, ![1, 0, 1, 1, 0, 2]⟩,
    ⟨28093192, ![1, 0, 2, 0, 0, 2]⟩,
    ⟨58626456, ![1, 0, 2, 0, 1, 1]⟩,
    ⟨14046596, ![1, 0, 2, 1, 0, 2]⟩,
    ⟨75113124, ![1, 1, 0, 1, 0, 1]⟩,
    ⟨55686836, ![1, 1, 1, 1, 0, 1]⟩,
    ⟨14140278, ![2, 1, 0, 0, 0, 1]⟩,
    ⟨17999158, ![2, 1, 0, 0, 1, 1]⟩,
    ⟨17999158, ![2, 1, 0, 1, 0, 1]⟩,
    ⟨29787342, ![2, 1, 1, 0, 0, 1]⟩],
   [⟨39753873, ![0, 0, 0, 0, 2, 1]⟩,
    ⟨68146339, ![0, 0, 0, 1, 0, 2]⟩,
    ⟨13123478, ![0, 0, 1, 0, 1, 1]⟩,
    ⟨71275820, ![0, 0, 1, 0, 1, 2]⟩,
    ⟨288862154, ![0, 0, 1, 0, 2, 1]⟩,
    ⟨35726508, ![0, 0, 1, 0, 2, 2]⟩,
    ⟨1220036, ![0, 0, 1, 1, 0, 1]⟩,
    ⟨59145508, ![0, 0, 1, 2, 0, 1]⟩,
    ⟨15266632, ![0, 0, 1, 2, 0, 2]⟩,
    ⟨303518768, ![0, 0, 2, 0, 1, 1]⟩,
    ⟨70232980, ![0, 0, 2, 0, 1, 2]⟩,
    ⟨374971784, ![0, 0, 2, 0, 2, 1]⟩,
    ⟨50383122, ![0, 0, 2, 1, 0, 2]⟩,
    ⟨24391792, ![0, 0, 2, 1, 1, 2]⟩,
    ⟨346878592, ![0, 0, 2, 1, 2, 1]⟩,
    ⟨27462528, ![0, 0, 2, 2, 0, 1]⟩,
    ⟨56186384, ![0, 1, 0, 1, 1, 1]⟩,
    ⟨14046596, ![0, 1, 0, 2, 0, 1]⟩,
    ⟨28093192, ![0, 1, 0, 2, 1, 1]⟩,
    ⟨14046596, ![0, 1, 1, 0, 2, 2]⟩,
    ⟨56186384, ![0, 1, 1, 1, 2, 1]⟩,
    ⟨56186384, ![0, 1, 1, 2, 1, 1]⟩,
    ⟨14046596, ![0, 1, 2, 0, 1, 2]⟩,
    ⟨14046596, ![0, 1, 2, 0, 2, 1]⟩,
    ⟨14494577, ![1, 0, 0, 1, 0, 2]⟩,
    ⟨10839956, ![1, 0, 1, 0, 2, 1]⟩,
    ⟨21679912, ![1, 0, 1, 0, 2, 2]⟩,
    ⟨85748218, ![1, 0, 1, 1, 1, 1]⟩,
    ⟨28093192, ![1, 0, 2, 0, 1, 2]⟩,
    ⟨86719648, ![1, 0, 2, 0, 2, 1]⟩,
    ⟨257718872, ![1, 0, 2, 1, 1, 1]⟩,
    ⟨105057016, ![1, 1, 0, 2, 1, 1]⟩,
    ⟨5286468, ![1, 1, 1, 0, 2, 1]⟩,
    ⟨14140278, ![2, 1, 0, 0, 1, 1]⟩,
    ⟨29787342, ![2, 1, 1, 0, 1, 1]⟩],
   [⟨112805590, ![1, 0, 1, 0, 0, 2]⟩,
    ⟨35735579, ![1, 0, 1, 0, 1, 2]⟩,
    ⟨40627298, ![2, 0, 2, 0, 1, 1]⟩,
    ⟨31079589, ![2, 1, 1, 0, 0, 1]⟩,
    ⟨21069894, ![2, 1, 2, 0, 0, 1]⟩],
   [⟨209628944, ![0, 0, 0, 2, 0, 1]⟩,
    ⟨145346104, ![0, 0, 0, 2, 1, 1]⟩,
    ⟨287214032, ![0, 0, 1, 2, 0, 1]⟩,
    ⟨118514240, ![0, 0, 2, 2, 0, 1]⟩,
    ⟨56186384, ![0, 1, 0, 1, 1, 1]⟩,
    ⟨28093192, ![0, 1, 0, 1, 2, 1]⟩,
    ⟨28093192, ![0, 1, 0, 2, 1, 1]⟩,
    ⟨14046596, ![0, 1, 0, 2, 2, 1]⟩,
    ⟨42139788, ![0, 1, 1, 2, 1, 1]⟩,
    ⟨14046596, ![0, 1, 2, 2, 0, 1]⟩,
    ⟨23332770, ![1, 0, 0, 0, 0, 1]⟩,
    ⟨86719648, ![1, 0, 0, 1, 2, 1]⟩,
    ⟨28093192, ![1, 0, 0, 2, 2, 1]⟩,
    ⟨72673052, ![1, 0, 1, 0, 0, 1]⟩,
    ⟨42139788, ![1, 0, 2, 0, 0, 1]⟩,
    ⟨14046596, ![1, 1, 0, 0, 0, 1]⟩,
    ⟨43359824, ![2, 0, 1, 1, 0, 1]⟩,
    ⟨72673052, ![2, 0, 2, 1, 0, 1]⟩],
   [⟨38341712, ![0, 0, 1, 1, 1, 1]⟩,
    ⟨25538792, ![1, 0, 0, 1, 0, 1]⟩,
    ⟨130079472, ![1, 0, 0, 1, 1, 1]⟩,
    ⟨173439296, ![1, 0, 1, 1, 1, 1]⟩],
   [⟨24742216, ![1, 1, 0, 0, 2, 1]⟩],
   [⟨37896186, ![3, 1, 1, 0, 0, 1]⟩],
   [⟨221595812, ![1, 0, 0, 0, 1, 1]⟩,
    ⟨678529240, ![1, 0, 0, 1, 1, 1]⟩],
   [⟨64576596, ![0, 0, 0, 1, 0, 1]⟩,
    ⟨230663784, ![0, 0, 1, 1, 0, 1]⟩,
    ⟨2440072, ![0, 0, 1, 1, 1, 1]⟩,
    ⟨83018248, ![0, 0, 2, 1, 0, 1]⟩],
   [⟨2533754, ![1, 2, 0, 1, 0, 1]⟩,
    ⟨17999158, ![2, 2, 0, 0, 1, 1]⟩],
   [⟨109932696, ![1, 0, 0, 0, 1, 1]⟩,
    ⟨22750237, ![1, 0, 0, 1, 0, 2]⟩],
   [⟨2440072, ![2, 2, 0, 0, 0, 1]⟩],
   [⟨13813848, ![0, 0, 0, 1, 0, 2]⟩,
    ⟨336805204, ![0, 0, 1, 0, 1, 1]⟩,
    ⟨59280270, ![0, 0, 1, 1, 0, 2]⟩,
    ⟨32069066, ![0, 1, 0, 1, 1, 1]⟩,
    ⟨6378788, ![0, 1, 1, 1, 1, 1]⟩,
    ⟨219018252, ![0, 1, 1, 2, 1, 1]⟩,
    ⟨11606524, ![0, 2, 2, 1, 0, 1]⟩,
    ⟨21679912, ![1, 0, 0, 0, 0, 1]⟩,
    ⟨7633316, ![1, 0, 0, 0, 1, 2]⟩,
    ⟨111718954, ![1, 0, 1, 0, 0, 1]⟩,
    ⟨28093192, ![1, 0, 1, 0, 0, 2]⟩,
    ⟨7633316, ![1, 1, 0, 0, 1, 1]⟩,
    ⟨61519066, ![1, 1, 0, 1, 1, 1]⟩,
    ⟨124200232, ![1, 1, 1, 1, 1, 1]⟩,
    ⟨2939620, ![1, 2, 1, 1, 1, 1]⟩],
   [⟨147507734, ![0, 0, 0, 0, 0, 1]⟩,
    ⟨23332770, ![0, 0, 0, 0, 0, 2]⟩,
    ⟨134371484, ![0, 0, 0, 0, 1, 1]⟩,
    ⟨38923476, ![0, 0, 0, 1, 0, 1]⟩,
    ⟨31594518, ![0, 0, 0, 1, 1, 1]⟩,
    ⟨16486668, ![0, 0, 1, 0, 0, 2]⟩,
    ⟨327242680, ![0, 0, 1, 1, 1, 1]⟩,
    ⟨27169950, ![0, 1, 0, 1, 1, 1]⟩,
    ⟨250840536, ![0, 1, 1, 1, 1, 1]⟩,
    ⟨2939620, ![0, 2, 1, 0, 1, 1]⟩,
    ⟨50899458, ![1, 0, 0, 0, 0, 1]⟩,
    ⟨108399560, ![1, 0, 0, 0, 1, 1]⟩,
    ⟨64861610, ![1, 0, 0, 1, 0, 1]⟩,
    ⟨60026192, ![1, 0, 1, 0, 0, 1]⟩,
    ⟨86719648, ![1, 0, 1, 0, 1, 1]⟩,
    ⟨130079472, ![1, 0, 1, 1, 0, 1]⟩,
    ⟨114812840, ![1, 0, 2, 0, 0, 1]⟩,
    ⟨9333170, ![1, 1, 0, 0, 0, 1]⟩,
    ⟨2939620, ![1, 1, 1, 1, 0, 1]⟩],
   [⟨374971784, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨389018380, ![0, 1, 0, 0, 0, 0]⟩,
    ⟨14046596, ![0, 2, 0, 0, 0, 0]⟩,
    ⟨86719648, ![1, 0, 0, 0, 0, 0]⟩,
    ⟨86719648, ![1, 1, 0, 0, 0, 0]⟩],
   [⟨287819314, ![0, 0, 0, 0, 0, 1]⟩,
    ⟨339245276, ![0, 0, 0, 0, 1, 1]⟩,
    ⟨267592186, ![0, 0, 0, 1, 0, 1]⟩,
    ⟨346878592, ![0, 0, 0, 1, 1, 1]⟩,
    ⟨304738804, ![0, 0, 1, 0, 0, 1]⟩,
    ⟨322486800, ![0, 0, 1, 1, 0, 1]⟩,
    ⟨86719648, ![0, 0, 1, 2, 0, 1]⟩,
    ⟨86719648, ![1, 0, 0, 0, 0, 1]⟩,
    ⟨65039736, ![1, 0, 0, 0, 1, 1]⟩,
    ⟨58626456, ![1, 0, 1, 0, 0, 1]⟩],
   [⟨14046596, ![0, 2, 2, 2, 0, 1]⟩,
    ⟨65039736, ![1, 0, 0, 2, 0, 1]⟩,
    ⟨17999158, ![1, 2, 0, 2, 0, 1]⟩],
   [⟨4994472, ![2, 0, 0, 0, 0, 1]⟩,
    ⟨4447322, ![2, 0, 1, 0, 0, 1]⟩],
   [⟨28093192, ![2, 1, 0, 2, 0, 2]⟩],
   [⟨13192050, ![0, 0, 0, 0, 0, 1]⟩,
    ⟨32233118, ![0, 0, 0, 0, 1, 1]⟩,
    ⟨83198978, ![0, 0, 0, 1, 1, 1]⟩,
    ⟨73893088, ![0, 0, 1, 0, 1, 1]⟩,
    ⟨37480584, ![0, 0, 1, 1, 1, 1]⟩,
    ⟨2939620, ![0, 1, 1, 1, 1, 1]⟩,
    ⟨14140278, ![1, 0, 0, 0, 0, 1]⟩,
    ⟨17999158, ![1, 0, 0, 1, 0, 1]⟩,
    ⟨29787342, ![1, 0, 1, 0, 0, 1]⟩]],
   [],
   0, ![4, 3, 2, 2, 2, 2], 40⟩

private theorem checked45 : check (axes 45) generators45 certificate45 = true := by
  decide +kernel

theorem row45_pos : PositiveOnBudget (axes 45) (terms 45) :=
  section_pos (axes 45) generators45 certificate45 checked45 ⟨divisor1_pos, divisor21_pos, divisor86_pos, divisor124_pos, divisor159_pos, divisor160_pos, divisor161_pos, divisor163_pos, projection_proof (axes 45) 0 1 2 source45_86 (by decide +kernel) (divisor86_pos), True.intro⟩

open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds : boundsCheck 45 = true := by decide +kernel

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 45) (terms 45) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identityOn :
    GaleNumeratorBudget.SectionIdentity (axes 45) (fun x => SectionPolynomial.value x (terms 45)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 45 bounds _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparisons

theorem closed : PrincipalPairClosed.RawClosed {0,1,7,9,10,11} := by
  apply PrincipalPairClosed.rawClosed_of_budget
  intro S hs
  have e : (Finset.univ.map (axes 45)) = ({0,1,7,9,10,11} : Finset (Fin 13)) := by decide +kernel
  exact GaleNumeratorBudget.budgetOn_of_positive_terms (axes 45) (e.symm ▸ hs) (terms 45)
    identityOn row45_pos

end OMA.MDO4.TwoPrincipalProjected45
