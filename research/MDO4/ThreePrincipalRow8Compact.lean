import MDO4.FiveGraphPrincipal
import MDO4.SixSectionData
import MDO4.SectionCombination
import MDO4.PrincipalPairClosed
import MDO4.GaleNumeratorBudget
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck
import MDO4.CompactPrincipalSigns
import MDO4.ThreePrincipalCrossed

/-! The section-8 budget from the computed coefficient signs of both principal charts. -/

/- Principal polynomial signs on the original projective charts. -/
namespace OMA.MDO4.Row8ComputedSmall0

open SectionPolynomial (Term value)
open ProjectiveSection (Represents)
open ThreePrincipalCrossed (small)

def p0 : List (Term 3) := [⟨2, ![0, 0, 0]⟩, ⟨2, ![0, 0, 1]⟩, ⟨2, ![0, 1, 0]⟩, ⟨-2, ![0, 1, 2]⟩, ⟨-2, ![0, 2, 1]⟩, ⟨-2, ![0, 2, 2]⟩, ⟨2, ![1, 0, 0]⟩, ⟨-2, ![1, 0, 2]⟩, ⟨-2, ![1, 2, 0]⟩, ⟨2, ![1, 2, 2]⟩, ⟨1, ![2, 0, 0]⟩, ⟨-1, ![2, 0, 2]⟩, ⟨-1, ![2, 2, 0]⟩, ⟨1, ![2, 2, 2]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem checked0 (c : Fin 6) :
    CompactPrincipalSigns.check 6 19 0 (fun _ => 8) (small c) p0 = true := by
  fin_cases c <;> decide +kernel

theorem p0_nonneg (x : Fin 3 → ℝ)
    (h : ∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (small c) x y) : 0 ≤ value x p0 :=
  CompactPrincipalSigns.nonneg small 6 19 (fun _ => 8) p0 checked0 x h

def p1 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨1, ![0, 1, 0]⟩, ⟨-1, ![0, 1, 2]⟩, ⟨-1, ![0, 2, 1]⟩, ⟨-1, ![0, 2, 2]⟩, ⟨1, ![1, 0, 0]⟩, ⟨-1, ![1, 0, 2]⟩, ⟨-1, ![1, 2, 0]⟩, ⟨1, ![1, 2, 2]⟩, ⟨1, ![2, 0, 0]⟩, ⟨1, ![2, 0, 1]⟩, ⟨1, ![2, 1, 0]⟩, ⟨-1, ![2, 1, 2]⟩, ⟨-1, ![2, 2, 1]⟩, ⟨-1, ![2, 2, 2]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem checked1 (c : Fin 6) :
    CompactPrincipalSigns.check 6 19 0 (fun _ => 8) (small c) p1 = true := by
  fin_cases c <;> decide +kernel

theorem p1_nonneg (x : Fin 3 → ℝ)
    (h : ∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (small c) x y) : 0 ≤ value x p1 :=
  CompactPrincipalSigns.nonneg small 6 19 (fun _ => 8) p1 checked1 x h

def p2 : List (Term 3) := [⟨4, ![0, 0, 0]⟩, ⟨4, ![0, 0, 1]⟩, ⟨2, ![0, 0, 2]⟩, ⟨4, ![0, 1, 0]⟩, ⟨-4, ![0, 2, 1]⟩, ⟨-2, ![0, 2, 2]⟩, ⟨4, ![1, 0, 0]⟩, ⟨-1, ![1, 0, 1]⟩, ⟨-1, ![1, 0, 2]⟩, ⟨-4, ![1, 2, 0]⟩, ⟨1, ![1, 2, 1]⟩, ⟨1, ![1, 2, 2]⟩, ⟨2, ![2, 0, 0]⟩, ⟨-1, ![2, 0, 1]⟩, ⟨-1, ![2, 0, 2]⟩, ⟨-2, ![2, 2, 0]⟩, ⟨1, ![2, 2, 1]⟩, ⟨1, ![2, 2, 2]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem checked2 (c : Fin 6) :
    CompactPrincipalSigns.check 6 21 0 (fun _ => 8) (small c) p2 = true := by
  fin_cases c <;> decide +kernel

theorem p2_nonneg (x : Fin 3 → ℝ)
    (h : ∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (small c) x y) : 0 ≤ value x p2 :=
  CompactPrincipalSigns.nonneg small 6 21 (fun _ => 8) p2 checked2 x h

end OMA.MDO4.Row8ComputedSmall0

/- Principal polynomial signs on the original projective charts. -/
namespace OMA.MDO4.Row8ComputedSmall1

open SectionPolynomial (Term value)
open ProjectiveSection (Represents)
open ThreePrincipalCrossed (small)

def p3 : List (Term 3) := [⟨2, ![0, 0, 0]⟩, ⟨2, ![0, 0, 1]⟩, ⟨1, ![0, 0, 2]⟩, ⟨2, ![0, 1, 0]⟩, ⟨-2, ![0, 2, 1]⟩, ⟨-1, ![0, 2, 2]⟩, ⟨2, ![1, 0, 0]⟩, ⟨-1, ![1, 0, 1]⟩, ⟨-1, ![1, 0, 2]⟩, ⟨-2, ![1, 2, 0]⟩, ⟨1, ![1, 2, 1]⟩, ⟨1, ![1, 2, 2]⟩, ⟨2, ![2, 0, 0]⟩, ⟨1, ![2, 0, 1]⟩, ⟨2, ![2, 1, 0]⟩, ⟨-1, ![2, 2, 1]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem checked3 (c : Fin 6) :
    CompactPrincipalSigns.check 5 18 0 (fun _ => 7) (small c) p3 = true := by
  fin_cases c <;> decide +kernel

theorem p3_nonneg (x : Fin 3 → ℝ)
    (h : ∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (small c) x y) : 0 ≤ value x p3 :=
  CompactPrincipalSigns.nonneg small 5 18 (fun _ => 7) p3 checked3 x h

def p4 : List (Term 3) := [⟨2, ![0, 0, 0]⟩, ⟨2, ![0, 0, 1]⟩, ⟨2, ![0, 0, 2]⟩, ⟨2, ![0, 1, 0]⟩, ⟨2, ![0, 1, 2]⟩, ⟨-2, ![0, 2, 1]⟩, ⟨2, ![1, 0, 0]⟩, ⟨-1, ![1, 0, 1]⟩, ⟨1, ![1, 0, 2]⟩, ⟨-2, ![1, 2, 0]⟩, ⟨1, ![1, 2, 1]⟩, ⟨-1, ![1, 2, 2]⟩, ⟨1, ![2, 0, 0]⟩, ⟨-1, ![2, 0, 1]⟩, ⟨-1, ![2, 2, 0]⟩, ⟨1, ![2, 2, 1]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem checked4 (c : Fin 6) :
    CompactPrincipalSigns.check 5 17 0 (fun _ => 7) (small c) p4 = true := by
  fin_cases c <;> decide +kernel

theorem p4_nonneg (x : Fin 3 → ℝ)
    (h : ∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (small c) x y) : 0 ≤ value x p4 :=
  CompactPrincipalSigns.nonneg small 5 17 (fun _ => 7) p4 checked4 x h

def p5 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨1, ![0, 0, 2]⟩, ⟨1, ![0, 1, 0]⟩, ⟨1, ![0, 1, 2]⟩, ⟨-1, ![0, 2, 1]⟩, ⟨1, ![1, 0, 0]⟩, ⟨-1, ![1, 0, 1]⟩, ⟨-1, ![1, 2, 0]⟩, ⟨1, ![1, 2, 1]⟩, ⟨1, ![2, 0, 0]⟩, ⟨1, ![2, 1, 0]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem checked5 (c : Fin 6) :
    CompactPrincipalSigns.check 4 14 0 (fun _ => 6) (small c) p5 = true := by
  fin_cases c <;> decide +kernel

theorem p5_nonneg (x : Fin 3 → ℝ)
    (h : ∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (small c) x y) : 0 ≤ value x p5 :=
  CompactPrincipalSigns.nonneg small 4 14 (fun _ => 6) p5 checked5 x h

end OMA.MDO4.Row8ComputedSmall1

/- Principal polynomial signs on the original projective charts. -/
namespace OMA.MDO4.Row8ComputedSmall2

open SectionPolynomial (Term value)
open ProjectiveSection (Represents)
open ThreePrincipalCrossed (small)

def p6 : List (Term 3) := [⟨8, ![0, 0, 0]⟩, ⟨10, ![0, 0, 1]⟩, ⟨1, ![0, 0, 2]⟩, ⟨8, ![0, 1, 0]⟩, ⟨2, ![0, 1, 1]⟩, ⟨-8, ![0, 2, 1]⟩, ⟨-1, ![0, 2, 2]⟩, ⟨8, ![1, 0, 0]⟩, ⟨-2, ![1, 0, 1]⟩, ⟨-8, ![1, 2, 0]⟩, ⟨2, ![1, 2, 1]⟩, ⟨4, ![2, 0, 0]⟩, ⟨-4, ![2, 0, 1]⟩, ⟨-1, ![2, 0, 2]⟩, ⟨-2, ![2, 1, 1]⟩, ⟨-4, ![2, 2, 0]⟩, ⟨2, ![2, 2, 1]⟩, ⟨1, ![2, 2, 2]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem checked6 (c : Fin 6) :
    CompactPrincipalSigns.check 6 22 0 (fun _ => 8) (small c) p6 = true := by
  fin_cases c <;> decide +kernel

theorem p6_nonneg (x : Fin 3 → ℝ)
    (h : ∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (small c) x y) : 0 ≤ value x p6 :=
  CompactPrincipalSigns.nonneg small 6 22 (fun _ => 8) p6 checked6 x h

def p7 : List (Term 3) := [⟨4, ![0, 0, 0]⟩, ⟨6, ![0, 0, 1]⟩, ⟨1, ![0, 0, 2]⟩, ⟨4, ![0, 1, 0]⟩, ⟨2, ![0, 1, 1]⟩, ⟨-4, ![0, 2, 1]⟩, ⟨-1, ![0, 2, 2]⟩, ⟨4, ![1, 0, 0]⟩, ⟨-2, ![1, 0, 1]⟩, ⟨-4, ![1, 2, 0]⟩, ⟨2, ![1, 2, 1]⟩, ⟨4, ![2, 0, 0]⟩, ⟨1, ![2, 0, 1]⟩, ⟨4, ![2, 1, 0]⟩, ⟨-1, ![2, 2, 1]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem checked7 (c : Fin 6) :
    CompactPrincipalSigns.check 5 19 0 (fun _ => 7) (small c) p7 = true := by
  fin_cases c <;> decide +kernel

theorem p7_nonneg (x : Fin 3 → ℝ)
    (h : ∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (small c) x y) : 0 ≤ value x p7 :=
  CompactPrincipalSigns.nonneg small 5 19 (fun _ => 7) p7 checked7 x h

def p8 : List (Term 3) := [⟨4, ![0, 0, 0]⟩, ⟨6, ![0, 0, 1]⟩, ⟨-1, ![0, 0, 2]⟩, ⟨4, ![0, 1, 0]⟩, ⟨2, ![0, 1, 1]⟩, ⟨-4, ![0, 2, 1]⟩, ⟨1, ![0, 2, 2]⟩, ⟨4, ![1, 0, 0]⟩, ⟨-1, ![1, 0, 1]⟩, ⟨1, ![1, 0, 2]⟩, ⟨-4, ![1, 2, 0]⟩, ⟨1, ![1, 2, 1]⟩, ⟨-1, ![1, 2, 2]⟩, ⟨2, ![2, 0, 0]⟩, ⟨-3, ![2, 0, 1]⟩, ⟨-2, ![2, 1, 1]⟩, ⟨-2, ![2, 2, 0]⟩, ⟨1, ![2, 2, 1]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem checked8 (c : Fin 6) :
    CompactPrincipalSigns.check 5 18 0 (fun _ => 7) (small c) p8 = true := by
  fin_cases c <;> decide +kernel

theorem p8_nonneg (x : Fin 3 → ℝ)
    (h : ∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (small c) x y) : 0 ≤ value x p8 :=
  CompactPrincipalSigns.nonneg small 5 18 (fun _ => 7) p8 checked8 x h

end OMA.MDO4.Row8ComputedSmall2

/- Principal polynomial signs on the original projective charts. -/
namespace OMA.MDO4.Row8ComputedSmall3

open SectionPolynomial (Term value)
open ProjectiveSection (Represents)
open ThreePrincipalCrossed (small)

def p9 : List (Term 3) := [⟨2, ![0, 0, 0]⟩, ⟨4, ![0, 0, 1]⟩, ⟨2, ![0, 1, 0]⟩, ⟨2, ![0, 1, 1]⟩, ⟨-2, ![0, 2, 1]⟩, ⟨2, ![1, 0, 0]⟩, ⟨-1, ![1, 0, 1]⟩, ⟨-2, ![1, 2, 0]⟩, ⟨1, ![1, 2, 1]⟩, ⟨2, ![2, 0, 0]⟩, ⟨2, ![2, 1, 0]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem checked9 (c : Fin 6) :
    CompactPrincipalSigns.check 4 15 0 (fun _ => 6) (small c) p9 = true := by
  fin_cases c <;> decide +kernel

theorem p9_nonneg (x : Fin 3 → ℝ)
    (h : ∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (small c) x y) : 0 ≤ value x p9 :=
  CompactPrincipalSigns.nonneg small 4 15 (fun _ => 6) p9 checked9 x h

def p10 : List (Term 3) := [⟨2, ![0, 0, 0]⟩, ⟨4, ![0, 0, 1]⟩, ⟨-3, ![0, 0, 2]⟩, ⟨2, ![0, 1, 0]⟩, ⟨2, ![0, 1, 1]⟩, ⟨-2, ![0, 1, 2]⟩, ⟨-2, ![0, 2, 1]⟩, ⟨1, ![0, 2, 2]⟩, ⟨2, ![1, 0, 0]⟩, ⟨-2, ![1, 2, 0]⟩, ⟨1, ![2, 0, 0]⟩, ⟨-2, ![2, 0, 1]⟩, ⟨-2, ![2, 1, 1]⟩, ⟨-1, ![2, 2, 0]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem checked10 (c : Fin 6) :
    CompactPrincipalSigns.check 4 15 0 (fun _ => 6) (small c) p10 = true := by
  fin_cases c <;> decide +kernel

theorem p10_nonneg (x : Fin 3 → ℝ)
    (h : ∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (small c) x y) : 0 ≤ value x p10 :=
  CompactPrincipalSigns.nonneg small 4 15 (fun _ => 6) p10 checked10 x h

def p11 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨3, ![0, 0, 1]⟩, ⟨1, ![0, 1, 0]⟩, ⟨2, ![0, 1, 1]⟩, ⟨-1, ![0, 2, 1]⟩, ⟨1, ![1, 0, 0]⟩, ⟨-1, ![1, 2, 0]⟩, ⟨1, ![2, 0, 0]⟩, ⟨1, ![2, 1, 0]⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem checked11 (c : Fin 6) :
    CompactPrincipalSigns.check 3 11 0 (fun _ => 5) (small c) p11 = true := by
  fin_cases c <;> decide +kernel

theorem p11_nonneg (x : Fin 3 → ℝ)
    (h : ∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (small c) x y) : 0 ≤ value x p11 :=
  CompactPrincipalSigns.nonneg small 3 11 (fun _ => 5) p11 checked11 x h

end OMA.MDO4.Row8ComputedSmall3

/- Chart sign certificates which compute the coefficient remainder from the retained generators. -/
namespace OMA.MDO4.Row8ChartRemainder

open scoped BigOperators
open SectionExpression (Expr checkNonnegativeAt nonneg_of_checkNonnegativeAt)
open SectionPolynomial (Term value)
open FiveChamberCertificate (constant sub sub_value constant_value)
open ProjectiveSection (Chart Represents homogeneousNumerator homogeneousNumerator_value natTable)

theorem left_nonneg {s : ℕ} (d : Fin s → ℕ) (w : ℕ) (p g : Expr s)
    (h : checkNonnegativeAt d w (sub p g) = true) (z : Fin s → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hg : 0 ≤ g.value z) : 0 ≤ p.value z := by
  have hr := nonneg_of_checkNonnegativeAt d w _ h z hz
  rw [sub_value] at hr
  linarith only [hg,hr]

def projectiveResidual {s : ℕ} (D q : ℕ) (c : Chart s) (p : List (Term s)) (g : Expr s) : Expr s :=
  sub (.mul (constant q) (homogeneousNumerator c D p)) g

def projectiveCheck {s : ℕ} (d : Fin s → ℕ) (w D q : ℕ) (c : Chart s)
    (p : List (Term s)) (g : Expr s) : Bool :=
  decide (0 < q) && p.all (fun t => decide (∑ i, t.powers i ≤ D)) &&
    checkNonnegativeAt d w (projectiveResidual D q c p g)

/-- A computed nonnegative remainder proves a sign in the denominator-cleared chart. -/
theorem projective_nonneg {s : ℕ} (d : Fin s → ℕ) (w D q : ℕ) (c : Chart s)
    (p : List (Term s)) (g : Expr s) (h : projectiveCheck d w D q c p g = true)
    (x z : Fin s → ℝ) (hz : ∀ i, 0 ≤ z i) (rep : Represents c x z) (hg : 0 ≤ g.value z) :
    0 ≤ value x p := by
  simp only [projectiveCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hp := left_nonneg d w (.mul (constant q) (homogeneousNumerator c D p)) g h.2 z hz hg
  simp only [Expr.value, constant_value, Int.cast_natCast,
    homogeneousNumerator_value c x z rep D p h.1.2] at hp
  have hq : (0 : ℝ) < q := by exact_mod_cast h.1.1
  exact (mul_nonneg_iff_of_pos_left (pow_pos rep.1 D)).mp ((mul_nonneg_iff_of_pos_left hq).mp hp)

end OMA.MDO4.Row8ChartRemainder

/- Two nonnegative generators of the large three-principal crossed chart. -/
namespace OMA.MDO4.Row8ComputedSign

open SectionExpression (Expr)
open SectionPolynomial (Term value)
open FiveChamberCertificate (constant coordinate sub constant_value coordinate_value sub_value)
open FiveChamberCoordinates (power power_value)
open ProjectiveSection (Represents natTable)

private def c : Expr 5 := .add (constant 1) (coordinate 2)
private def Z : Expr 5 := .add (.add (constant 1) (coordinate 0)) (coordinate 1)

private def delta : Expr 5 :=
  let d := coordinate 3
  let e := coordinate 4
  .add (.mul (.add (constant 1) d) (.add (constant 1) e)) (.mul c (sub (constant 1) (.mul d e)))

private def psi : Expr 5 :=
  let d := coordinate 3
  let e := coordinate 4
  let A := .add (.add (power c 2) c) (constant 1)
  let B := sub (.add c (constant 1)) (.mul (constant 2) (power c 2))
  .add (.add (.mul A (.add d e)) (.add c (constant 1))) (.mul B (.mul d e))

private def extra : Expr 5 :=
  let s := coordinate 2
  let de := Expr.mul (coordinate 3) (coordinate 4)
  let L := Expr.add (.add (constant 3) (.mul (constant 2) (coordinate 0))) (.mul (constant 4) (coordinate 1))
  .mul de (.add (.mul (.mul (.mul (constant 2) (power Z 4)) (power s 5)) delta)
    (.mul (.mul (.mul (power Z 3) L) (power s 3)) psi))

private theorem generators (z : Fin 5 → ℝ) (h : ThreePrincipalCrossed.signs z) :
    0 < delta.value z ∧ 0 < psi.value z := by
  constructor
  · simpa only [delta,c,Expr.value,sub_value,coordinate_value,constant_value,Int.cast_one,
      FiveChamberCosts.crossed] using h.1
  · have he : psi.value z = FiveFractionalBudget.spectralDff (1+z 2) (z 3) (z 4) := by
      simp only [psi,c,Expr.value,power_value,sub_value,coordinate_value,constant_value,Int.cast_one,
        Int.cast_ofNat,FiveFractionalBudget.spectralDff]
      ring
    exact he ▸ h.2

private theorem extra_nonneg (z : Fin 5 → ℝ) (hz : ∀ i, 0 ≤ z i) (h : ThreePrincipalCrossed.signs z) :
    0 ≤ extra.value z := by
  obtain ⟨hδ,hψ⟩ := generators z h
  have hZ : 0 ≤ Z.value z := by
    simp only [Z,Expr.value,constant_value,coordinate_value,Int.cast_one]
    linarith only [hz 0,hz 1]
  simp only [extra,Expr.value,power_value,coordinate_value,constant_value,Int.cast_ofNat]
  positivity [hz 0,hz 1,hz 2,hz 3,hz 4]

private def computedControl (L : ℕ) (includeCrossed : Bool) : Expr 5 :=
  if includeCrossed then .mul (.mul (power c (L-4)) (power Z (L-8))) extra else constant 0

def computedCheck (box : Fin 5 → ℕ) (w L : ℕ) (flag : Bool) (p : List (Term 5)) : Bool :=
  Row8ChartRemainder.projectiveCheck box w L (if flag then 2 else 1)
    ThreePrincipalCrossed.large p (computedControl L flag)

theorem computed_nonneg (box : Fin 5 → ℕ) (w L : ℕ) (flag : Bool) (p : List (Term 5))
    (checked : computedCheck box w L flag p = true) (x z : Fin 5 → ℝ) (hz : ∀ i, 0 ≤ z i)
    (rep : Represents ThreePrincipalCrossed.large x z) (h : ThreePrincipalCrossed.signs z) :
    0 ≤ value x p := by
  apply Row8ChartRemainder.projective_nonneg box w L (if flag then 2 else 1)
    _ _ _ checked x z hz rep
  have hC : 0 ≤ c.value z := by
    simpa [c,Expr.value] using (add_nonneg (by norm_num : (0:ℝ) ≤ 1) (hz 2))
  have hZ : 0 ≤ Z.value z := by
    simp only [Z,Expr.value,constant_value,coordinate_value,Int.cast_one]
    linarith only [hz 0,hz 1]
  cases flag
  · simp [computedControl]
  · simpa [computedControl, Expr.value, power_value] using
      (mul_nonneg (mul_nonneg (pow_nonneg hC (L-4)) (pow_nonneg hZ (L-8))) (extra_nonneg z hz h))

end OMA.MDO4.Row8ComputedSign

/- Cleared crossed-pair coefficient generated by `SixCrossedData.py`. -/

namespace OMA.MDO4.Row8ComputedLarge1

open SectionPolynomial (Term value)

set_option maxRecDepth 64000
set_option maxHeartbeats 48000000

def p : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨2, ![0, 0, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 0, 0, 2]⟩,
  ⟨2, ![0, 0, 0, 1, 0]⟩,
  ⟨4, ![0, 0, 0, 1, 1]⟩,
  ⟨2, ![0, 0, 0, 1, 2]⟩,
  ⟨1, ![0, 0, 0, 2, 0]⟩,
  ⟨2, ![0, 0, 0, 2, 1]⟩,
  ⟨1, ![0, 0, 0, 2, 2]⟩,
  ⟨1, ![0, 0, 1, 0, 0]⟩,
  ⟨2, ![0, 0, 1, 0, 1]⟩,
  ⟨1, ![0, 0, 1, 0, 2]⟩,
  ⟨2, ![0, 0, 1, 1, 0]⟩,
  ⟨6, ![0, 0, 1, 1, 1]⟩,
  ⟨4, ![0, 0, 1, 1, 2]⟩,
  ⟨1, ![0, 0, 1, 2, 0]⟩,
  ⟨4, ![0, 0, 1, 2, 1]⟩,
  ⟨3, ![0, 0, 1, 2, 2]⟩,
  ⟨1, ![0, 0, 2, 0, 1]⟩,
  ⟨1, ![0, 0, 2, 0, 2]⟩,
  ⟨1, ![0, 0, 2, 1, 0]⟩,
  ⟨1, ![0, 0, 2, 1, 1]⟩,
  ⟨1, ![0, 0, 2, 2, 0]⟩,
  ⟨-1, ![0, 0, 2, 2, 2]⟩,
  ⟨1, ![0, 1, 0, 0, 0]⟩,
  ⟨2, ![0, 1, 0, 0, 1]⟩,
  ⟨1, ![0, 1, 0, 0, 2]⟩,
  ⟨2, ![0, 1, 0, 1, 0]⟩,
  ⟨4, ![0, 1, 0, 1, 1]⟩,
  ⟨2, ![0, 1, 0, 1, 2]⟩,
  ⟨1, ![0, 1, 0, 2, 0]⟩,
  ⟨2, ![0, 1, 0, 2, 1]⟩,
  ⟨1, ![0, 1, 0, 2, 2]⟩,
  ⟨2, ![0, 1, 1, 1, 1]⟩,
  ⟨2, ![0, 1, 1, 1, 2]⟩,
  ⟨2, ![0, 1, 1, 2, 1]⟩,
  ⟨2, ![0, 1, 1, 2, 2]⟩,
  ⟨-1, ![0, 1, 2, 0, 0]⟩,
  ⟨1, ![0, 1, 2, 0, 2]⟩,
  ⟨1, ![0, 1, 2, 2, 0]⟩,
  ⟨-1, ![0, 1, 2, 2, 2]⟩,
  ⟨-1, ![0, 2, 1, 0, 0]⟩,
  ⟨-2, ![0, 2, 1, 0, 1]⟩,
  ⟨-1, ![0, 2, 1, 0, 2]⟩,
  ⟨-2, ![0, 2, 1, 1, 0]⟩,
  ⟨-4, ![0, 2, 1, 1, 1]⟩,
  ⟨-2, ![0, 2, 1, 1, 2]⟩,
  ⟨-1, ![0, 2, 1, 2, 0]⟩,
  ⟨-2, ![0, 2, 1, 2, 1]⟩,
  ⟨-1, ![0, 2, 1, 2, 2]⟩,
  ⟨-1, ![0, 2, 2, 0, 0]⟩,
  ⟨-1, ![0, 2, 2, 0, 1]⟩,
  ⟨-1, ![0, 2, 2, 1, 0]⟩,
  ⟨-1, ![0, 2, 2, 1, 1]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨2, ![1, 0, 0, 0, 1]⟩,
  ⟨1, ![1, 0, 0, 0, 2]⟩,
  ⟨2, ![1, 0, 0, 1, 0]⟩,
  ⟨4, ![1, 0, 0, 1, 1]⟩,
  ⟨2, ![1, 0, 0, 1, 2]⟩,
  ⟨1, ![1, 0, 0, 2, 0]⟩,
  ⟨2, ![1, 0, 0, 2, 1]⟩,
  ⟨1, ![1, 0, 0, 2, 2]⟩,
  ⟨-1, ![1, 0, 1, 0, 1]⟩,
  ⟨-1, ![1, 0, 1, 0, 2]⟩,
  ⟨-1, ![1, 0, 1, 1, 0]⟩,
  ⟨-2, ![1, 0, 1, 1, 1]⟩,
  ⟨-1, ![1, 0, 1, 1, 2]⟩,
  ⟨-1, ![1, 0, 1, 2, 0]⟩,
  ⟨-1, ![1, 0, 1, 2, 1]⟩,
  ⟨-1, ![1, 0, 2, 0, 0]⟩,
  ⟨-1, ![1, 0, 2, 0, 1]⟩,
  ⟨-1, ![1, 0, 2, 1, 0]⟩,
  ⟨1, ![1, 0, 2, 1, 2]⟩,
  ⟨1, ![1, 0, 2, 2, 1]⟩,
  ⟨1, ![1, 0, 2, 2, 2]⟩,
  ⟨-1, ![1, 2, 0, 0, 0]⟩,
  ⟨-2, ![1, 2, 0, 0, 1]⟩,
  ⟨-1, ![1, 2, 0, 0, 2]⟩,
  ⟨-2, ![1, 2, 0, 1, 0]⟩,
  ⟨-4, ![1, 2, 0, 1, 1]⟩,
  ⟨-2, ![1, 2, 0, 1, 2]⟩,
  ⟨-1, ![1, 2, 0, 2, 0]⟩,
  ⟨-2, ![1, 2, 0, 2, 1]⟩,
  ⟨-1, ![1, 2, 0, 2, 2]⟩,
  ⟨1, ![1, 2, 1, 0, 1]⟩,
  ⟨1, ![1, 2, 1, 0, 2]⟩,
  ⟨1, ![1, 2, 1, 1, 0]⟩,
  ⟨2, ![1, 2, 1, 1, 1]⟩,
  ⟨1, ![1, 2, 1, 1, 2]⟩,
  ⟨1, ![1, 2, 1, 2, 0]⟩,
  ⟨1, ![1, 2, 1, 2, 1]⟩,
  ⟨1, ![1, 2, 2, 0, 0]⟩,
  ⟨1, ![1, 2, 2, 0, 1]⟩,
  ⟨1, ![1, 2, 2, 1, 0]⟩,
  ⟨-1, ![1, 2, 2, 1, 2]⟩,
  ⟨-1, ![1, 2, 2, 2, 1]⟩,
  ⟨-1, ![1, 2, 2, 2, 2]⟩,
  ⟨1, ![2, 0, 0, 0, 0]⟩,
  ⟨2, ![2, 0, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 2]⟩,
  ⟨2, ![2, 0, 0, 1, 0]⟩,
  ⟨4, ![2, 0, 0, 1, 1]⟩,
  ⟨2, ![2, 0, 0, 1, 2]⟩,
  ⟨1, ![2, 0, 0, 2, 0]⟩,
  ⟨2, ![2, 0, 0, 2, 1]⟩,
  ⟨1, ![2, 0, 0, 2, 2]⟩,
  ⟨1, ![2, 0, 1, 0, 0]⟩,
  ⟨1, ![2, 0, 1, 0, 1]⟩,
  ⟨1, ![2, 0, 1, 1, 0]⟩,
  ⟨-1, ![2, 0, 1, 1, 2]⟩,
  ⟨-1, ![2, 0, 1, 2, 1]⟩,
  ⟨-1, ![2, 0, 1, 2, 2]⟩,
  ⟨-1, ![2, 0, 2, 1, 1]⟩,
  ⟨-1, ![2, 0, 2, 1, 2]⟩,
  ⟨-1, ![2, 0, 2, 2, 1]⟩,
  ⟨-1, ![2, 0, 2, 2, 2]⟩,
  ⟨1, ![2, 1, 0, 0, 0]⟩,
  ⟨2, ![2, 1, 0, 0, 1]⟩,
  ⟨1, ![2, 1, 0, 0, 2]⟩,
  ⟨2, ![2, 1, 0, 1, 0]⟩,
  ⟨4, ![2, 1, 0, 1, 1]⟩,
  ⟨2, ![2, 1, 0, 1, 2]⟩,
  ⟨1, ![2, 1, 0, 2, 0]⟩,
  ⟨2, ![2, 1, 0, 2, 1]⟩,
  ⟨1, ![2, 1, 0, 2, 2]⟩,
  ⟨-2, ![2, 1, 1, 1, 1]⟩,
  ⟨-2, ![2, 1, 1, 1, 2]⟩,
  ⟨-2, ![2, 1, 1, 2, 1]⟩,
  ⟨-2, ![2, 1, 1, 2, 2]⟩,
  ⟨-1, ![2, 1, 2, 0, 0]⟩,
  ⟨1, ![2, 1, 2, 0, 2]⟩,
  ⟨1, ![2, 1, 2, 2, 0]⟩,
  ⟨-1, ![2, 1, 2, 2, 2]⟩,
  ⟨-1, ![2, 2, 1, 0, 0]⟩,
  ⟨-1, ![2, 2, 1, 0, 1]⟩,
  ⟨-1, ![2, 2, 1, 1, 0]⟩,
  ⟨-2, ![2, 2, 1, 1, 1]⟩,
  ⟨-1, ![2, 2, 1, 1, 2]⟩,
  ⟨-1, ![2, 2, 1, 2, 1]⟩,
  ⟨-1, ![2, 2, 1, 2, 2]⟩,
  ⟨-1, ![2, 2, 2, 0, 0]⟩,
  ⟨1, ![2, 2, 2, 0, 2]⟩,
  ⟨1, ![2, 2, 2, 1, 1]⟩,
  ⟨1, ![2, 2, 2, 1, 2]⟩,
  ⟨1, ![2, 2, 2, 2, 0]⟩,
  ⟨1, ![2, 2, 2, 2, 1]⟩]

private theorem checked : Row8ComputedSign.computedCheck ![11,11,11,2,2] 64 9 true p = true := by
  decide +kernel

theorem nonneg (x z : Fin 5 → ℝ) (hz : ∀ i, 0 ≤ z i)
    (rep : ProjectiveSection.Represents ThreePrincipalCrossed.large x z) (h : ThreePrincipalCrossed.signs z) :
    0 ≤ value x p := Row8ComputedSign.computed_nonneg ![11,11,11,2,2] 64 9 true p checked x z hz rep h

end OMA.MDO4.Row8ComputedLarge1

/- Cleared crossed-pair coefficient generated by `SixCrossedData.py`. -/

namespace OMA.MDO4.Row8ComputedLarge2

open SectionPolynomial (Term value)

set_option maxRecDepth 64000
set_option maxHeartbeats 48000000

def p : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨2, ![0, 0, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 0, 0, 2]⟩,
  ⟨2, ![0, 0, 0, 1, 0]⟩,
  ⟨4, ![0, 0, 0, 1, 1]⟩,
  ⟨2, ![0, 0, 0, 1, 2]⟩,
  ⟨1, ![0, 0, 0, 2, 0]⟩,
  ⟨2, ![0, 0, 0, 2, 1]⟩,
  ⟨1, ![0, 0, 0, 2, 2]⟩,
  ⟨1, ![0, 0, 1, 0, 0]⟩,
  ⟨2, ![0, 0, 1, 0, 1]⟩,
  ⟨1, ![0, 0, 1, 0, 2]⟩,
  ⟨2, ![0, 0, 1, 1, 0]⟩,
  ⟨6, ![0, 0, 1, 1, 1]⟩,
  ⟨4, ![0, 0, 1, 1, 2]⟩,
  ⟨1, ![0, 0, 1, 2, 0]⟩,
  ⟨4, ![0, 0, 1, 2, 1]⟩,
  ⟨3, ![0, 0, 1, 2, 2]⟩,
  ⟨1, ![0, 0, 2, 0, 1]⟩,
  ⟨1, ![0, 0, 2, 0, 2]⟩,
  ⟨1, ![0, 0, 2, 1, 0]⟩,
  ⟨1, ![0, 0, 2, 1, 1]⟩,
  ⟨1, ![0, 0, 2, 2, 0]⟩,
  ⟨1, ![0, 1, 0, 0, 0]⟩,
  ⟨2, ![0, 1, 0, 0, 1]⟩,
  ⟨1, ![0, 1, 0, 0, 2]⟩,
  ⟨2, ![0, 1, 0, 1, 0]⟩,
  ⟨4, ![0, 1, 0, 1, 1]⟩,
  ⟨2, ![0, 1, 0, 1, 2]⟩,
  ⟨1, ![0, 1, 0, 2, 0]⟩,
  ⟨2, ![0, 1, 0, 2, 1]⟩,
  ⟨1, ![0, 1, 0, 2, 2]⟩,
  ⟨2, ![0, 1, 1, 1, 1]⟩,
  ⟨2, ![0, 1, 1, 1, 2]⟩,
  ⟨2, ![0, 1, 1, 2, 1]⟩,
  ⟨2, ![0, 1, 1, 2, 2]⟩,
  ⟨-1, ![0, 1, 2, 0, 0]⟩,
  ⟨1, ![0, 1, 2, 0, 2]⟩,
  ⟨1, ![0, 1, 2, 2, 0]⟩,
  ⟨-1, ![0, 2, 1, 0, 0]⟩,
  ⟨-2, ![0, 2, 1, 0, 1]⟩,
  ⟨-1, ![0, 2, 1, 0, 2]⟩,
  ⟨-2, ![0, 2, 1, 1, 0]⟩,
  ⟨-4, ![0, 2, 1, 1, 1]⟩,
  ⟨-2, ![0, 2, 1, 1, 2]⟩,
  ⟨-1, ![0, 2, 1, 2, 0]⟩,
  ⟨-2, ![0, 2, 1, 2, 1]⟩,
  ⟨-1, ![0, 2, 1, 2, 2]⟩,
  ⟨-1, ![0, 2, 2, 0, 0]⟩,
  ⟨-1, ![0, 2, 2, 0, 1]⟩,
  ⟨-1, ![0, 2, 2, 1, 0]⟩,
  ⟨-1, ![0, 2, 2, 1, 1]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨2, ![1, 0, 0, 0, 1]⟩,
  ⟨1, ![1, 0, 0, 0, 2]⟩,
  ⟨2, ![1, 0, 0, 1, 0]⟩,
  ⟨4, ![1, 0, 0, 1, 1]⟩,
  ⟨2, ![1, 0, 0, 1, 2]⟩,
  ⟨1, ![1, 0, 0, 2, 0]⟩,
  ⟨2, ![1, 0, 0, 2, 1]⟩,
  ⟨1, ![1, 0, 0, 2, 2]⟩,
  ⟨-1, ![1, 0, 1, 0, 1]⟩,
  ⟨-1, ![1, 0, 1, 0, 2]⟩,
  ⟨-1, ![1, 0, 1, 1, 0]⟩,
  ⟨-2, ![1, 0, 1, 1, 1]⟩,
  ⟨-1, ![1, 0, 1, 1, 2]⟩,
  ⟨-1, ![1, 0, 1, 2, 0]⟩,
  ⟨-1, ![1, 0, 1, 2, 1]⟩,
  ⟨-1, ![1, 0, 2, 0, 0]⟩,
  ⟨-1, ![1, 0, 2, 0, 1]⟩,
  ⟨-1, ![1, 0, 2, 1, 0]⟩,
  ⟨-1, ![1, 2, 0, 0, 0]⟩,
  ⟨-2, ![1, 2, 0, 0, 1]⟩,
  ⟨-1, ![1, 2, 0, 0, 2]⟩,
  ⟨-2, ![1, 2, 0, 1, 0]⟩,
  ⟨-4, ![1, 2, 0, 1, 1]⟩,
  ⟨-2, ![1, 2, 0, 1, 2]⟩,
  ⟨-1, ![1, 2, 0, 2, 0]⟩,
  ⟨-2, ![1, 2, 0, 2, 1]⟩,
  ⟨-1, ![1, 2, 0, 2, 2]⟩,
  ⟨1, ![1, 2, 1, 0, 1]⟩,
  ⟨1, ![1, 2, 1, 0, 2]⟩,
  ⟨1, ![1, 2, 1, 1, 0]⟩,
  ⟨2, ![1, 2, 1, 1, 1]⟩,
  ⟨1, ![1, 2, 1, 1, 2]⟩,
  ⟨1, ![1, 2, 1, 2, 0]⟩,
  ⟨1, ![1, 2, 1, 2, 1]⟩,
  ⟨1, ![1, 2, 2, 0, 0]⟩,
  ⟨1, ![1, 2, 2, 0, 1]⟩,
  ⟨1, ![1, 2, 2, 1, 0]⟩,
  ⟨1, ![2, 0, 0, 0, 0]⟩,
  ⟨2, ![2, 0, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 2]⟩,
  ⟨2, ![2, 0, 0, 1, 0]⟩,
  ⟨4, ![2, 0, 0, 1, 1]⟩,
  ⟨2, ![2, 0, 0, 1, 2]⟩,
  ⟨1, ![2, 0, 0, 2, 0]⟩,
  ⟨2, ![2, 0, 0, 2, 1]⟩,
  ⟨1, ![2, 0, 0, 2, 2]⟩,
  ⟨1, ![2, 0, 1, 0, 0]⟩,
  ⟨1, ![2, 0, 1, 0, 1]⟩,
  ⟨1, ![2, 0, 1, 1, 0]⟩,
  ⟨1, ![2, 0, 1, 1, 1]⟩,
  ⟨1, ![2, 1, 0, 0, 0]⟩,
  ⟨2, ![2, 1, 0, 0, 1]⟩,
  ⟨1, ![2, 1, 0, 0, 2]⟩,
  ⟨2, ![2, 1, 0, 1, 0]⟩,
  ⟨4, ![2, 1, 0, 1, 1]⟩,
  ⟨2, ![2, 1, 0, 1, 2]⟩,
  ⟨1, ![2, 1, 0, 2, 0]⟩,
  ⟨2, ![2, 1, 0, 2, 1]⟩,
  ⟨1, ![2, 1, 0, 2, 2]⟩,
  ⟨-1, ![2, 1, 2, 0, 0]⟩,
  ⟨-1, ![2, 2, 1, 0, 0]⟩,
  ⟨-1, ![2, 2, 1, 0, 1]⟩,
  ⟨-1, ![2, 2, 1, 1, 0]⟩,
  ⟨-1, ![2, 2, 1, 1, 1]⟩,
  ⟨-1, ![2, 2, 2, 0, 0]⟩]

private theorem checked : Row8ComputedSign.computedCheck ![10,10,10,2,2] 64 8 false p = true := by
  decide +kernel

theorem nonneg (x z : Fin 5 → ℝ) (hz : ∀ i, 0 ≤ z i)
    (rep : ProjectiveSection.Represents ThreePrincipalCrossed.large x z) (h : ThreePrincipalCrossed.signs z) :
    0 ≤ value x p := Row8ComputedSign.computed_nonneg ![10,10,10,2,2] 64 8 false p checked x z hz rep h

end OMA.MDO4.Row8ComputedLarge2

/- Strict row 8 sign below the distinguished principal threshold. -/

namespace OMA.MDO4.Row8ComputedLocal.Small

open SectionPolynomial (Term value)
open SixSectionData (axes terms)

set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

private def first : Fin 3 ↪ Fin 6 := ⟨![0,1,2],by decide +kernel⟩
def face : Fin 5 ↪ Fin 6 := ⟨![0,1,2,3,4],by decide +kernel⟩

def anchor := SectionEmbedding.liftTable face (FiveSectionData.terms 3)

theorem anchor_pos : SectionFactorBudget.PositiveOnBudget (axes 8) anchor :=
  SectionEmbedding.positive_lift 0 (FiveSectionData.axes 3) (axes 8) face face.injective
    (by decide +kernel) _ (FiveGraphPrincipal.evaluate_pos)

private def low : Fin 12 → List (Term 3) := ![Row8ComputedSmall0.p0, Row8ComputedSmall0.p1, Row8ComputedSmall0.p2, Row8ComputedSmall1.p3, Row8ComputedSmall1.p4, Row8ComputedSmall1.p5, Row8ComputedSmall2.p6, Row8ComputedSmall2.p7, Row8ComputedSmall2.p8, Row8ComputedSmall3.p9, Row8ComputedSmall3.p10, Row8ComputedSmall3.p11]
private def g : Fin 13 → List (Term 6) := Fin.cons anchor (fun j => SectionEmbedding.liftTable first (low j))
private def pieces : List (Term 6 × Fin 13) := [(⟨1, ![0, 0, 0, 0, 0, 1]⟩, 1), (⟨1, ![0, 0, 0, 0, 0, 2]⟩, 2), (⟨1, ![0, 0, 0, 0, 1, 1]⟩, 3), (⟨1, ![0, 0, 0, 0, 1, 2]⟩, 4), (⟨1, ![0, 0, 0, 0, 2, 1]⟩, 5), (⟨1, ![0, 0, 0, 0, 2, 2]⟩, 6), (⟨1, ![0, 0, 0, 1, 0, 1]⟩, 3), (⟨1, ![0, 0, 0, 1, 0, 2]⟩, 4), (⟨1, ![0, 0, 0, 1, 1, 1]⟩, 7), (⟨1, ![0, 0, 0, 1, 1, 2]⟩, 8), (⟨1, ![0, 0, 0, 1, 2, 1]⟩, 9), (⟨1, ![0, 0, 0, 1, 2, 2]⟩, 10), (⟨1, ![0, 0, 0, 2, 0, 1]⟩, 5), (⟨1, ![0, 0, 0, 2, 0, 2]⟩, 6), (⟨1, ![0, 0, 0, 2, 1, 1]⟩, 9), (⟨1, ![0, 0, 0, 2, 1, 2]⟩, 10), (⟨1, ![0, 0, 0, 2, 2, 1]⟩, 11), (⟨1, ![0, 0, 0, 2, 2, 2]⟩, 12)]

private theorem checked : SectionCombination.check 2 1 1 (terms 8) g 0 [] pieces = true := by decide +kernel

theorem sign (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (h : x 2 < 1)
    (hc : (∑ i, x i * BlockGapCoordinates.ordinaryCost (weight U) (axes 8 i)) <
      -BlockGapCoordinates.expectation (weight U) BlockGapCoordinates.exceptional) : 0 < value x (terms 8) := by
  have H := SectionEmbedding.restrict_budget U 0 PrincipalCharts.firstThree (axes 8) first
    (by decide +kernel) x hx hc
  have hcover := ThreePrincipalCrossed.small_cover (x ∘ first) h
    (PrincipalCharts.unitary_three _ _ (fun i => hx (first i)) H)
  have anchor0 : 0 < value x anchor := by
    simpa only [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial] using anchor_pos U x hx hc
  have hlow (j : Fin 12) : 0 ≤ value (x ∘ first) (low j) := by
    fin_cases j
    · exact Row8ComputedSmall0.p0_nonneg _ hcover
    · exact Row8ComputedSmall0.p1_nonneg _ hcover
    · exact Row8ComputedSmall0.p2_nonneg _ hcover
    · exact Row8ComputedSmall1.p3_nonneg _ hcover
    · exact Row8ComputedSmall1.p4_nonneg _ hcover
    · exact Row8ComputedSmall1.p5_nonneg _ hcover
    · exact Row8ComputedSmall2.p6_nonneg _ hcover
    · exact Row8ComputedSmall2.p7_nonneg _ hcover
    · exact Row8ComputedSmall2.p8_nonneg _ hcover
    · exact Row8ComputedSmall3.p9_nonneg _ hcover
    · exact Row8ComputedSmall3.p10_nonneg _ hcover
    · exact Row8ComputedSmall3.p11_nonneg _ hcover
  have hg (j : Fin 13) : 0 ≤ value x (g j) := by
    refine Fin.cases anchor0.le (fun i => ?_) j
    change 0 ≤ value x (SectionEmbedding.liftTable first (low i))
    rw [SectionEmbedding.value_lift first first.injective]
    exact hlow i
  exact SectionCombination.value_pos_of_check 2 1 1 (terms 8) g 0 [] pieces checked x hx anchor0 (fun p _ => hg p.2)

end OMA.MDO4.Row8ComputedLocal.Small


/- Reassemble the original six-variable section on both sides of the principal threshold. -/
namespace OMA.MDO4.Row8ComputedLocal.Full

open SectionPolynomial (Term value)
open SixSectionData (axes terms)
open Row8ComputedLocal.Small (anchor anchor_pos face)

set_option maxRecDepth 32000

private def g : Fin 3 → List (Term 6) := ![anchor,
  SectionEmbedding.liftTable face Row8ComputedLarge1.p,SectionEmbedding.liftTable face Row8ComputedLarge2.p]

private def pieces : List (Term 6 × Fin 3) :=
  [(⟨1,![0,0,0,0,0,1]⟩,0),(⟨1,![0,0,0,0,0,1]⟩,1),(⟨1,![0,0,0,0,0,2]⟩,2)]

private theorem checked : SectionCombination.check 2 1 1 (terms 8) g 0 [] pieces = true := by decide +kernel

theorem evaluate_pos : SectionFactorBudget.PositiveOnBudget (axes 8) (terms 8) := by
  intro U x hx hc
  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial]
  by_cases h : x 2 < 1
  · exact Row8ComputedLocal.Small.sign U x hx h hc
  have hcost := SectionEmbedding.restrict_budget U 0 (FiveSectionData.axes 3) (axes 8) face
    (by decide +kernel) x hx hc
  let y := x ∘ face
  obtain ⟨z,hz,rep,hg⟩ := ThreePrincipalCrossed.large_cover _ y (fun i => hx (face i)) (le_of_not_gt h) hcost
  have hA : 0 < value x anchor := by
    simpa only [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial] using anchor_pos U x hx hc
  have H (j : Fin 3) : 0 ≤ value x (g j) := by
    fin_cases j
    · exact hA.le
    · change 0 ≤ value x (SectionEmbedding.liftTable face Row8ComputedLarge1.p)
      rw [SectionEmbedding.value_lift face face.injective]
      exact Row8ComputedLarge1.nonneg y z hz rep hg
    · change 0 ≤ value x (SectionEmbedding.liftTable face Row8ComputedLarge2.p)
      rw [SectionEmbedding.value_lift face face.injective]
      exact Row8ComputedLarge2.nonneg y z hz rep hg
  exact SectionCombination.value_pos_of_check 2 1 1 (terms 8) g 0 [] pieces checked x hx hA (fun w _ => H w.2)

end OMA.MDO4.Row8ComputedLocal.Full


/- The unitary budget on the three-principal section with ordinary support {0,1,2,7,8,9}. -/
namespace OMA.MDO4.ThreePrincipalRow8Compact

open SixSectionData (axes terms)
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds : boundsCheck 8 = true := by decide +kernel

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 8) (terms 8) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identityOn :
    GaleNumeratorBudget.SectionIdentity (axes 8) (fun x => SectionPolynomial.value x (terms 8)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 8 bounds _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparisons

theorem closed : PrincipalPairClosed.RawClosed {0,1,2,7,8,9} := by
  apply PrincipalPairClosed.rawClosed_of_budget
  intro S h
  have eq : (Finset.univ.map (axes 8)) = ({0,1,2,7,8,9} : Finset (Fin 13)) := by decide +kernel
  exact GaleNumeratorBudget.budgetOn_of_positive_terms (axes 8) (eq.symm ▸ h) (terms 8)
    identityOn Row8ComputedLocal.Full.evaluate_pos

end OMA.MDO4.ThreePrincipalRow8Compact

