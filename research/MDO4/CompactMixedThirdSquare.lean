import MDO4.CompactSectionRows
import MDO4.FiveChamberCertificate
import MDO4.MixedCycleThirdValues

/-! The explicit factor on section 88 agrees with the factor in the common six-axis table. -/
namespace OMA.MDO4.CompactMixedThirdSquare

open MvPolynomial
open SectionExpression (Expr)
open FiveChamberCertificate (constant coordinate)
open MixedCycleThirdValues (axes factor heightPart cubicPart signedPart)

private def expression : Expr 6 :=
  let u := constant (s := 6) 1
  let a := coordinate (s := 6) 0
  let b := coordinate 1
  let c := coordinate 2
  let d := coordinate 3
  let e := coordinate 4
  let f := coordinate 5
  let h := (((u.add b).mul (u.add c)).mul ((u.add e).add f)).add ((((u.add b).add c).mul e).mul f)
  let k := h.add ((d.mul ((u.add b).add f)).mul ((u.add c).add e))
  let n := (((((constant 4).mul b).mul c).mul d).mul e).mul f
  k.mul (((u.add a).mul (k.add n.neg)).add (((a.mul a).mul d).mul h))

private theorem expression_value {R : Type*} [CommRing R] (x : Fin 6 → R) :
    expression.value x = factor x := by
  simp only [expression, Expr.value, FiveChamberCertificate.constant_value,
    FiveChamberCertificate.coordinate_value, Int.cast_one, Int.cast_ofNat, factor,
    cubicPart, signedPart, heightPart, pow_two, sub_eq_add_neg]

private theorem table_factor : SectionPolynomial.polynomial (SixSectionData.terms 88) =
    factor (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) ℤ) := by
  let l := SixSectionData.terms 88
  have h := SectionExpression.value_eq_of_check 2 (.table l) expression (by decide +kernel)
    (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) ℤ)
  change SectionPolynomial.value MvPolynomial.X l = _ at h
  rw [expression_value] at h
  rw [←SectionPolynomial.eval₂_polynomial] at h
  have hC : Int.castRingHom (MvPolynomial (Fin 6) ℤ) = MvPolynomial.C := Subsingleton.elim _ _
  rw [hC] at h
  exact (MvPolynomial.eval₂_eta _).symm.trans h

/-- Use the two common integer evaluations for the handwritten mixed-cycle factor. -/
theorem section_square : SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes) =
    -(432 : MvPolynomial (Fin 6) ℤ) * (factor MvPolynomial.X)^2 := by
  have h := CompactSectionRows.square_of_mem 88 (by decide +kernel)
  have ha : (SixSectionData.axes 88 : Fin 6 → Fin 13) = axes := by decide +kernel
  rw [ha, table_factor] at h
  exact h

end OMA.MDO4.CompactMixedThirdSquare
