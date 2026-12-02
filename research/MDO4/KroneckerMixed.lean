import MDO4.KroneckerSlices
import MDO4.PackedSignCertificate

/-! Sliced polynomial identities with mixed-radix evaluations. -/
namespace OMA.MDO4.KroneckerMixed

open scoped BigOperators Polynomial
open Polynomial

/-- Interpolate the leading variable and use mixed radices for the remaining ones. -/
theorem eq_of_slices {s : ℕ} (d : Fin (s+1) → ℕ) (p q : MvPolynomial (Fin (s+1)) ℤ)
    {b : ℤ} (hb : 0 < b) (hp : ∀ i, p.degreeOf i ≤ d i) (hq : ∀ i, q.degreeOf i ≤ d i)
    (hc : ∀ m, |p.coeff m-q.coeff m| < b) (f : Fin (d 0+1) → ℤ) (hf : Function.Injective f)
    (he : ∀ k, let x := Fin.cons (f k) (fun i : Fin s => b^(PackedSignCertificate.place (d ∘ Fin.succ) i))
      MvPolynomial.eval x p = MvPolynomial.eval x q) : p = q := by
  let P := p-q
  let x := fun i : Fin s => b^(PackedSignCertificate.place (d ∘ Fin.succ) i)
  let T := MvPolynomial.finSuccEquiv ℤ s P
  let Q := Polynomial.map (MvPolynomial.eval x) T
  have hdeg (i : Fin (s+1)) : P.degreeOf i ≤ d i :=
    (MvPolynomial.degreeOf_sub_le i p q).trans (max_le (hp i) (hq i))
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hf
    · intro k
      have h0 : MvPolynomial.eval (Fin.cons (f k) x) P = 0 := by
        dsimp only [P]
        rw [map_sub,sub_eq_zero]
        exact he k
      simpa only [MvPolynomial.eval_eq_eval_mv_eval'] using h0
    · have hn := (Polynomial.natDegree_map_le (f := MvPolynomial.eval x) (p := T)).trans
          (show T.natDegree ≤ d 0 by simpa only [T,MvPolynomial.natDegree_finSuccEquiv] using hdeg 0)
      simpa only [Fintype.card_fin] using Nat.lt_succ_of_le hn
  apply sub_eq_zero.mp
  apply (MvPolynomial.finSuccEquiv ℤ s).injective
  rw [map_zero]
  apply Polynomial.ext
  intro k
  rw [Polynomial.coeff_zero]
  apply PackedSignCertificate.eq_zero_of_box_eval (d ∘ Fin.succ) _ hb
  · exact fun j => (MvPolynomial.degreeOf_coeff_finSuccEquiv P j k).trans (hdeg j.succ)
  · intro m
    rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    simpa only [P,MvPolynomial.coeff_sub] using hc _
  · have h := congrArg (fun q : Polynomial ℤ => q.coeff k) hQ
    simpa only [Q,T,Polynomial.coeff_map,Polynomial.coeff_zero] using h

end OMA.MDO4.KroneckerMixed
