import MDO4.SectionSquareCertificate
import MDO4.KroneckerSlices

/-! An independent seven-sample certificate for the matching eliminant. -/
namespace OMA.MDO4.SectionSquareCertificate

open MvPolynomial SpectralCoefficientBound SectionPolynomial

/-- Seven distinct values of the first coordinate replace the largest encoded integer coordinate. -/
theorem square_of_integer_slices {s : ℕ} (hs : s+1 ≤ 6) (axes : Fin (s+1) → Fin 13)
    (l : List (Term (s+1))) (hm : mass l ≤ 2^100) (hd : ∀ i t, t ∈ l → t.powers i ≤ 3)
    (f : Fin 7 → ℤ) (hf : Function.Injective f)
    (he : ∀ k, let x := Fin.cons (f k) (fun i : Fin s => ((2:ℤ)^216)^(7^i.val))
               SpectralEliminant.eliminant (MvPolynomial.eval x ∘ sectionGap axes) =
                 -(432:ℤ)*(value x l)^2) :
    SpectralEliminant.eliminant (sectionGap axes) = -(432 : MvPolynomial (Fin (s+1)) ℤ)*(polynomial l)^2 := by
  apply KroneckerSlices.eq_of_slices (d := 6) _ _ (b := (2:ℤ)^216) (by decide)
    (SectionAxisDegrees.eliminant_degreeOf_le_six axes) (square_degree l hd)
    (difference_bound hs axes l hm) f hf
  intro k
  dsimp only
  rw [SpectralEliminant.map_eliminant, map_mul, map_neg, map_ofNat, map_pow, eval_polynomial]
  exact he k

end OMA.MDO4.SectionSquareCertificate
