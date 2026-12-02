import MDO4.KroneckerCertificate
import MDO4.SectionSquareCertificate

/-! Certifying one integral matching section using several smaller integer bases. -/
namespace OMA.MDO4.KroneckerBases

open scoped BigOperators Polynomial
open Polynomial
open KroneckerCertificate (encode coeff_encode_bound eq_zero_of_encode_eq_zero eval_encode)

private theorem linear_product_dvd (S : Finset ℤ) (p : ℤ[X]) (he : ∀ b ∈ S, p.eval b = 0) :
    (∏ b ∈ S, (X - C b)) ∣ p := by
  induction S using Finset.induction_on generalizing p with
  | empty => simp
  | @insert a S ha ih =>
    obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr (he a (Finset.mem_insert_self _ _))
    have hrest (b : ℤ) (hb : b ∈ S) : q.eval b = 0 := by
      have h := he b (Finset.mem_insert_of_mem hb)
      rw [hq, eval_mul, eval_sub, eval_X, eval_C] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (ne_of_mem_of_not_mem hb ha))
    obtain ⟨r,hr⟩ := ih q hrest
    exact ⟨r,by rw [Finset.prod_insert ha, hq, hr, mul_assoc]⟩

private theorem constant_dvd (S : Finset ℤ) (p : ℤ[X]) (he : ∀ b ∈ S, p.eval b = 0) :
    (∏ b ∈ S, -b) ∣ p.coeff 0 := by
  obtain ⟨q,hq⟩ := linear_product_dvd S p he
  refine ⟨q.eval 0,?_⟩
  rw [Polynomial.coeff_zero_eq_eval_zero, hq, eval_mul, eval_prod]
  simp

private theorem constant_zero (S : Finset ℤ) (q : ℤ[X])
    (hc : |q.coeff 0| < ∏ b ∈ S, |b|) (he : ∀ b ∈ S, q.eval b = 0) : q.coeff 0 = 0 := by
  have hsmall : (q.coeff 0).natAbs < (∏ b ∈ S, -b).natAbs := by
    have hh : |q.coeff 0| < |∏ b ∈ S, -b| := by simpa only [Finset.abs_prod,abs_neg] using hc
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hh
    exact_mod_cast hh
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (constant_dvd S q he) hsmall

/-- A finite set of distinct nonzero roots supplies the product of their magnitudes as a
coefficient bound, including when the roots have common prime factors. -/
theorem polynomial_eq_zero (S : Finset ℤ) (hne : 0 ∉ S) (p : ℤ[X])
    (hc : ∀ j, |p.coeff j| < ∏ b ∈ S, |b|) (he : ∀ b ∈ S, p.eval b = 0) : p = 0 := by
  have hmain : ∀ n : ℕ, ∀ q : ℤ[X], q.natDegree ≤ n →
      (∀ j, |q.coeff j| < ∏ b ∈ S, |b|) → (∀ b ∈ S, q.eval b = 0) → q = 0 := by
    intro n
    induction n with
    | zero =>
      intro q hd hq hv
      rw [Polynomial.eq_C_of_natDegree_le_zero hd, constant_zero S q (hq 0) hv,
        map_zero]
    | succ n ih =>
      intro q hd hq hv
      have hz := constant_zero S q (hq 0) hv
      have htail (b : ℤ) (hb : b ∈ S) : q.divX.eval b = 0 := by
        have h := congrArg (Polynomial.eval b) (Polynomial.X_mul_divX_add q)
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_C, hz, add_zero, hv b hb] at h
        exact (mul_eq_zero.mp h).resolve_left (ne_of_mem_of_not_mem hb hne)
      have hd' : q.divX.natDegree ≤ n := by rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega
      have hi := ih q.divX hd' (fun j => by simpa using hq (j+1)) htail
      rw [← Polynomial.X_mul_divX_add q, hz, hi, map_zero, mul_zero, add_zero]
  exact hmain p.natDegree p le_rfl hc he

/-- Exact equality from multiple Kronecker evaluations at smaller bases. -/
theorem eq_of_evaluations {s : ℕ} (d : ℕ) (p q : MvPolynomial (Fin s) ℤ)
    (S : Finset ℤ) (hne : 0 ∉ S) (hp : ∀ i, p.degreeOf i ≤ d) (hq : ∀ i, q.degreeOf i ≤ d)
    (hc : ∀ m, |p.coeff m - q.coeff m| < ∏ b ∈ S, |b|)
    (he : ∀ b ∈ S, MvPolynomial.eval (fun i => b^((d+1)^i.val)) p =
      MvPolynomial.eval (fun i => b^((d+1)^i.val)) q) : p = q := by
  have hdeg (i : Fin s) : (p-q).degreeOf i ≤ d :=
    (MvPolynomial.degreeOf_sub_le i p q).trans (max_le (hp i) (hq i))
  have hprod : 0 < ∏ b ∈ S, |b| := Finset.prod_pos fun b hb => abs_pos.mpr (ne_of_mem_of_not_mem hb hne)
  apply sub_eq_zero.mp
  apply eq_zero_of_encode_eq_zero d _ hdeg
  apply polynomial_eq_zero S hne
  · exact coeff_encode_bound d _ hprod hdeg (by simpa only [MvPolynomial.coeff_sub] using hc)
  · intro b hb
    rw [eval_encode, map_sub, he b hb, sub_self]

/-- The smaller bases may be chosen after determining any bound on the coefficient difference. -/
theorem square_of_evaluations {s : ℕ} (axes : Fin s → Fin 13) (l : List (SectionPolynomial.Term s))
    (hd : ∀ i t, t ∈ l → t.powers i ≤ 3) (S : Finset ℤ) (hne : 0 ∉ S)
    (hc : ∀ m, |MvPolynomial.coeff m (SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes)) -
      MvPolynomial.coeff m (-(432 : MvPolynomial (Fin s) ℤ)*(SectionPolynomial.polynomial l)^2)| < ∏ b ∈ S, |b|)
    (he : ∀ b ∈ S, let x := fun i : Fin s => b^(7^i.val)
      SpectralEliminant.eliminant (MvPolynomial.eval x ∘ SpectralCoefficientBound.sectionGap axes) =
        -(432:ℤ)*(SectionPolynomial.value x l)^2) :
    SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes) =
      -(432 : MvPolynomial (Fin s) ℤ)*(SectionPolynomial.polynomial l)^2 := by
  apply eq_of_evaluations 6 _ _ S hne (SectionAxisDegrees.eliminant_degreeOf_le_six axes)
    (SectionSquareCertificate.square_degree l hd) hc
  intro b hb
  rw [SpectralEliminant.map_eliminant, map_mul, map_neg, map_ofNat, map_pow, SectionPolynomial.eval_polynomial]
  exact he b hb

end OMA.MDO4.KroneckerBases
