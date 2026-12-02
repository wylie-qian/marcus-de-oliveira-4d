import MDO4.ThreePrincipalCrossed

/-! Two nonnegative generators of the large three-principal crossed chart. -/
namespace OMA.MDO4.CrossedChartSign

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

private def num (L radix : ℕ) (includeCrossed : Bool) (r : List ℕ) : Expr 5 :=
  let rem := Expr.table (natTable radix r)
  .mul (.mul (power c (L-4)) (power Z (L-8))) (if includeCrossed then .add rem extra else rem)

def check (d L radix : ℕ) (includeCrossed : Bool) (p : List (Term 5)) (r : List ℕ) : Bool :=
  ProjectiveSection.checkExpression d L ThreePrincipalCrossed.large (if includeCrossed then 2 else 1)
    p (num L radix includeCrossed r)

theorem nonneg (d L radix : ℕ) (flag : Bool) (p : List (Term 5)) (r : List ℕ)
    (checked : check d L radix flag p r = true) (x z : Fin 5 → ℝ) (hz : ∀ i, 0 ≤ z i)
    (rep : Represents ThreePrincipalCrossed.large x z) (h : ThreePrincipalCrossed.signs z) : 0 ≤ value x p := by
  have he := ProjectiveSection.expression_identity d L ThreePrincipalCrossed.large (if flag then 2 else 1)
    _ _ checked x z rep
  have hR := SectionPolynomial.value_nonneg z hz _ (ProjectiveSection.natTable_nonneg radix r)
  have hC : 0 ≤ c.value z := by simpa [c,Expr.value] using (add_nonneg (by norm_num : (0:ℝ) ≤ 1) (hz 2))
  have hZ : 0 ≤ Z.value z := by
    simp only [Z,Expr.value,constant_value,coordinate_value,Int.cast_one]
    linarith only [hz 0,hz 1]
  have H : 0 ≤ (num L radix flag r).value z := by
    simp only [num,Expr.value,power_value]
    apply mul_nonneg (mul_nonneg (pow_nonneg hC _) (pow_nonneg hZ _))
    cases flag
    · exact hR
    · exact add_nonneg hR (extra_nonneg z hz h)
  have hp : (0 : ℝ) < ((if flag then 2 else 1 : ℕ) : ℝ) := by cases flag <;> norm_num
  exact (mul_nonneg_iff_of_pos_left (pow_pos rep.1 L)).mp
    ((mul_nonneg_iff_of_pos_left hp).mp (he ▸ H))

end OMA.MDO4.CrossedChartSign
