import MDO4.KroneckerCertificate
import Mathlib.Algebra.Polynomial.Roots

/-! Bounded multivariate polynomial identities with smaller integer coordinates. -/
namespace OMA.MDO4.KroneckerSlices

open MvPolynomial

/-- Interpolate the first variable at distinct integers and recover the other variables
from a single Kronecker point. The signed coefficient bound is unaffected by interpolation. -/
theorem eq_zero_of_slices {s d : ℕ} (p : MvPolynomial (Fin (s+1)) ℤ)
    {b : ℤ} (hb : 0 < b) (hd : ∀ i, p.degreeOf i ≤ d) (hc : ∀ m, |p.coeff m| < b)
    (f : Fin (d+1) → ℤ) (hf : Function.Injective f)
    (he : ∀ k, MvPolynomial.eval (Fin.cons (f k) (fun i : Fin s => b^((d+1)^i.val))) p = 0) :
    p = 0 := by
  let x := fun i : Fin s => b^((d+1)^i.val)
  let T := finSuccEquiv ℤ s p
  let P := Polynomial.map (MvPolynomial.eval x) T
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hf
    · intro k
      simpa only [MvPolynomial.eval_eq_eval_mv_eval'] using he k
    · have hn := (Polynomial.natDegree_map_le (f := MvPolynomial.eval x) (p := T)).trans
          (show T.natDegree ≤ d by simpa only [T, natDegree_finSuccEquiv] using hd 0)
      simpa only [Fintype.card_fin] using Nat.lt_succ_of_le hn
  apply (finSuccEquiv ℤ s).injective
  rw [map_zero]
  apply Polynomial.ext
  intro k
  rw [Polynomial.coeff_zero]
  apply KroneckerCertificate.eq_zero_of_kronecker_eval_zero d _ hb
  · exact fun j => (degreeOf_coeff_finSuccEquiv p j k).trans (hd j.succ)
  · intro m
    rw [finSuccEquiv_coeff_coeff]
    exact hc _
  · have h := congrArg (fun q : Polynomial ℤ => q.coeff k) hP
    simpa only [P, T, Polynomial.coeff_map, Polynomial.coeff_zero] using h

/-- Equality of two potentially signed integral tables from the same sliced evaluations. -/
theorem eq_of_slices {s d : ℕ} (p q : MvPolynomial (Fin (s+1)) ℤ)
    {b : ℤ} (hb : 0 < b) (hp : ∀ i, p.degreeOf i ≤ d) (hq : ∀ i, q.degreeOf i ≤ d)
    (hc : ∀ m, |p.coeff m-q.coeff m| < b) (f : Fin (d+1) → ℤ) (hf : Function.Injective f)
    (he : ∀ k, let x := Fin.cons (f k) (fun i : Fin s => b^((d+1)^i.val))
               MvPolynomial.eval x p = MvPolynomial.eval x q) : p = q := by
  apply sub_eq_zero.mp
  refine eq_zero_of_slices (p-q) hb ?_ ?_ f hf ?_
  · exact fun i => (MvPolynomial.degreeOf_sub_le i p q).trans (max_le (hp i) (hq i))
  · exact fun m => by simpa only [coeff_sub] using hc m
  · intro k
    rw [map_sub, sub_eq_zero]
    exact he k

end OMA.MDO4.KroneckerSlices
