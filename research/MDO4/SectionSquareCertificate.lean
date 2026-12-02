import MDO4.SectionAxisDegrees
import MDO4.SectionPolynomial
import MDO4.KroneckerCertificate

/-! Verify an entire matching section from its sparse square factor at one integer point. -/
namespace OMA.MDO4.SectionSquareCertificate

open MvPolynomial SpectralCoefficientBound PolynomialBounds SectionPolynomial

private abbrev P (s : ℕ) := MvPolynomial (Fin s) ℤ

/-- A table with coordinate degrees at most three and coefficient mass at most $2^{100}$
certifies a matching square on the entire affine section by one integer equality. -/
theorem square_of_integer_evaluation {s : ℕ} (hs : s ≤ 6) (axes : Fin s → Fin 13)
    (l : List (Term s)) (hm : mass l ≤ 2^100) (hd : ∀ i t, t ∈ l → t.powers i ≤ 3)
    (he : let x := fun i : Fin s => ((2:ℤ)^216)^(7^i.val)
          SpectralEliminant.eliminant (MvPolynomial.eval x ∘ sectionGap axes) =
            -(432:ℤ)*(value x l)^2) :
    SpectralEliminant.eliminant (sectionGap axes) = -(432 : P s)*(polynomial l)^2 := by
  have hq (i : Fin s) : (polynomial l).degreeOf i ≤ 3 := degreeOf_polynomial_le l i 3 (hd i)
  have hsq (i : Fin s) : ((polynomial l)^2).degreeOf i ≤ 6 :=
    (degreeOf_pow_le i (polynomial l) 2).trans (Nat.mul_le_mul_left 2 (hq i))
  have hC : -(432 : P s) = C (-432 : ℤ) := by norm_num
  have hmass : Majorized (-(432 : P s)*(polynomial l)^2) (432*(2^100)^2) := by
    rw [hC]
    exact PolynomialBounds.mul (intConstant (-432 : ℤ))
      (PolynomialBounds.pow (mono (majorized_polynomial l) hm) 2)
  apply KroneckerCertificate.eq_of_kronecker_eval_eq 6 _ _ (b := (2:ℤ)^216) (by decide)
  · exact SectionAxisDegrees.eliminant_degreeOf_le_six axes
  · intro i
    rw [hC]
    exact (degreeOf_C_mul_le _ i _).trans (hsq i)
  · intro m
    exact (abs_sub _ _).trans_lt ((add_le_add (eliminant_coeff_bound axes hs m)
      (abs_coeff_le hmass m)).trans_lt (by decide +kernel))
  · rw [SpectralEliminant.map_eliminant, map_mul, map_neg, map_ofNat, map_pow, eval_polynomial]
    exact he

end OMA.MDO4.SectionSquareCertificate
