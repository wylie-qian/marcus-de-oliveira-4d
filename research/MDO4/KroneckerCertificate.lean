import MDO4.MatchingDetCertificate
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Order.Ring.Int

/-! One integer evaluation determines a polynomial with bounded coefficients and exponents. -/

namespace OMA.MDO4.KroneckerCertificate

open scoped BigOperators Polynomial
open Polynomial

/-- A positive integer base strictly larger than the absolute values of all coefficients
detects the zero polynomial by a single evaluation. -/
theorem polynomial_eq_zero_of_eval_zero (p : ℤ[X]) {b : ℤ} (hb : 0 < b)
    (hc : ∀ j, |p.coeff j| < b) (he : p.eval b = 0) : p = 0 := by
  have hmain : ∀ n : ℕ, ∀ q : ℤ[X], q.natDegree ≤ n →
      (∀ j, |q.coeff j| < b) → q.eval b = 0 → q = 0 := by
    intro n
    induction n with
    | zero =>
      intro q hd _ hv
      have hq := Polynomial.eq_C_of_natDegree_le_zero hd
      rw [hq, Polynomial.eval_C] at hv
      rw [hq, hv, map_zero]
    | succ n ih =>
      intro q hd hq hv
      have hsplit : b * q.divX.eval b + q.coeff 0 = 0 := by
        simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, hv] using
          congrArg (Polynomial.eval b) (Polynomial.X_mul_divX_add q)
      have hdvd : b ∣ q.coeff 0 := by
        refine ⟨-(q.divX.eval b), ?_⟩
        rw [mul_neg]
        exact eq_neg_of_add_eq_zero_right hsplit
      have hsmall : (q.coeff 0).natAbs < b.natAbs := by
        have hcast : ((q.coeff 0).natAbs : ℤ) < (b.natAbs : ℤ) := by
          rw [← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs, abs_of_pos hb]
          exact hq 0
        exact_mod_cast hcast
      have hz : q.coeff 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hsmall
      have heval : q.divX.eval b = 0 := by
        rw [hz, add_zero] at hsplit
        exact (mul_eq_zero.mp hsplit).resolve_left hb.ne'
      have hdeg : q.divX.natDegree ≤ n := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
        omega
      have htail := ih q.divX hdeg (fun j => by simpa only [Polynomial.coeff_divX] using hq (j+1)) heval
      rw [← Polynomial.X_mul_divX_add q, hz, htail, mul_zero, map_zero, add_zero]
  exact hmain p.natDegree p le_rfl hc he

private def digitsValue {s : ℕ} (r : ℕ) (f : Fin s → ℕ) : ℕ :=
  ∑ i, f i * r^i.val

private theorem digitsValue_cons {s : ℕ} (r : ℕ) (f : Fin (s+1) → ℕ) :
    digitsValue r f = f 0 + r * digitsValue r (f ∘ Fin.succ) := by
  unfold digitsValue
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Function.comp_apply, Fin.val_succ, pow_succ,
    Nat.mul_left_comm, Nat.mul_comm]

private theorem digitsValue_injective {s r : ℕ} (hr : 0 < r) {f g : Fin s → ℕ}
    (hf : ∀ i, f i < r) (hg : ∀ i, g i < r) (he : digitsValue r f = digitsValue r g) : f = g := by
  induction s with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ s ih =>
    rw [digitsValue_cons, digitsValue_cons] at he
    have hhead : f 0 = g 0 := by
      have h := congrArg (· % r) he
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] using h
    have htail : digitsValue r (f ∘ Fin.succ) = digitsValue r (g ∘ Fin.succ) := by
      rw [hhead] at he
      exact Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel he)
    have ht := ih (fun i => hf i.succ) (fun i => hg i.succ) htail
    funext i
    exact Fin.cases hhead (fun j => congrFun ht j) i

/-- The radix-`d+1` position of a multivariate monomial. -/
def exponent {s : ℕ} (d : ℕ) (m : Fin s →₀ ℕ) : ℕ :=
  digitsValue (d+1) m

/-- Distinct bounded monomials have distinct encoded exponents. -/
theorem exponent_injective {s d : ℕ} {m n : Fin s →₀ ℕ}
    (hm : ∀ i, m i ≤ d) (hn : ∀ i, n i ≤ d) (he : exponent d m = exponent d n) : m = n := by
  apply DFunLike.coe_injective
  exact digitsValue_injective (Nat.succ_pos d) (fun i => Nat.lt_succ_of_le (hm i))
    (fun i => Nat.lt_succ_of_le (hn i)) he

/-- Substitute `X ^ ((d+1)^i)` for the `i`-th variable. -/
noncomputable def encode {s : ℕ} (d : ℕ) : MvPolynomial (Fin s) ℤ →+* ℤ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => X ^ ((d+1)^i.val))

private theorem encode_monomial {s : ℕ} (d : ℕ) (m : Fin s →₀ ℕ) (c : ℤ) :
    encode d (MvPolynomial.monomial m c) = Polynomial.monomial (exponent d m) c := by
  rw [encode, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, exponent, digitsValue, Nat.mul_comm,
    Polynomial.C_mul_X_pow_eq_monomial]

private theorem encode_sum {s : ℕ} (d : ℕ) (p : MvPolynomial (Fin s) ℤ) :
    encode d p = ∑ m ∈ p.support, Polynomial.monomial (exponent d m) (p.coeff m) := by
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [encode_monomial]

/-- A bounded monomial carries its original coefficient to the encoded polynomial. -/
theorem coeff_encode {s : ℕ} (d : ℕ) (p : MvPolynomial (Fin s) ℤ)
    (hd : ∀ i, p.degreeOf i ≤ d) {m : Fin s →₀ ℕ} (hm : m ∈ p.support) :
    (encode d p).coeff (exponent d m) = p.coeff m := by
  rw [encode_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
  · exact Polynomial.coeff_monomial_same _ _
  · intro n hn hnm
    apply Polynomial.coeff_monomial_of_ne
    exact fun he => hnm (exponent_injective (fun i => (MvPolynomial.degreeOf_le_iff.mp (hd i)) n hn)
      (fun i => (MvPolynomial.degreeOf_le_iff.mp (hd i)) m hm) he.symm)
  · exact fun hn => False.elim (hn hm)

/-- Evaluating the encoded polynomial evaluates the original polynomial at the corresponding powers. -/
theorem eval_encode {s : ℕ} (d : ℕ) (b : ℤ) (p : MvPolynomial (Fin s) ℤ) :
    (encode d p).eval b = MvPolynomial.eval (fun i => b^((d+1)^i.val)) p := by
  rw [encode_sum, Polynomial.eval_finsetSum, MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro m _
  simp only [Polynomial.eval_monomial, exponent, digitsValue, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, Nat.mul_comm]

/-- Encoding preserves any uniform strict coefficient bound. -/
theorem coeff_encode_bound {s : ℕ} (d : ℕ) (p : MvPolynomial (Fin s) ℤ) {b : ℤ}
    (hb : 0 < b) (hd : ∀ i, p.degreeOf i ≤ d) (hc : ∀ m, |p.coeff m| < b) (j : ℕ) :
    |(encode d p).coeff j| < b := by
  by_cases h : ∃ m ∈ p.support, exponent d m = j
  · obtain ⟨m, hm, hj⟩ := h
    rw [← hj, coeff_encode d p hd hm]
    exact hc m
  · have hz : (encode d p).coeff j = 0 := by
      rw [encode_sum, Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro m hm
      exact Polynomial.coeff_monomial_of_ne _ (fun h' => h ⟨m, hm, h'.symm⟩)
    simpa only [hz, abs_zero] using hb

/-- Zero encoding detects the original polynomial throughout the degree box. -/
theorem eq_zero_of_encode_eq_zero {s : ℕ} (d : ℕ) (p : MvPolynomial (Fin s) ℤ)
    (hd : ∀ i, p.degreeOf i ≤ d) (henc : encode d p = 0) : p = 0 := by
  by_contra hn
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hn
  have h := coeff_encode d p hd hm
  rw [henc, Polynomial.coeff_zero] at h
  exact (MvPolynomial.mem_support_iff.mp hm) h.symm

/-- One integer evaluation detects zero for any number of variables with bounded degrees
and bounded signed coefficients. -/
theorem eq_zero_of_kronecker_eval_zero {s : ℕ} (d : ℕ) (p : MvPolynomial (Fin s) ℤ)
    {b : ℤ} (hb : 0 < b) (hd : ∀ i, p.degreeOf i ≤ d) (hc : ∀ m, |p.coeff m| < b)
    (he : MvPolynomial.eval (fun i => b^((d+1)^i.val)) p = 0) : p = 0 :=
  eq_zero_of_encode_eq_zero d p hd (polynomial_eq_zero_of_eval_zero _ hb
    (coeff_encode_bound d p hb hd hc) ((eval_encode d b p).trans he))

/-- A single evaluation checks equality when the coefficient differences fit the base. -/
theorem eq_of_kronecker_eval_eq {s : ℕ} (d : ℕ) (p q : MvPolynomial (Fin s) ℤ)
    {b : ℤ} (hb : 0 < b) (hp : ∀ i, p.degreeOf i ≤ d) (hq : ∀ i, q.degreeOf i ≤ d)
    (hc : ∀ m, |p.coeff m - q.coeff m| < b)
    (he : MvPolynomial.eval (fun i => b^((d+1)^i.val)) p =
      MvPolynomial.eval (fun i => b^((d+1)^i.val)) q) : p = q := by
  apply sub_eq_zero.mp
  apply eq_zero_of_kronecker_eval_zero d _ hb
  · exact fun i => (MvPolynomial.degreeOf_sub_le i p q).trans (max_le (hp i) (hq i))
  · intro m
    simpa only [MvPolynomial.coeff_sub] using hc m
  · rw [map_sub, sub_eq_zero]
    exact he

/-- Any finite variable type may use the test by specifying its coordinate order. -/
theorem eq_zero_of_ordered_kronecker_eval_zero {ι : Type*} {s : ℕ} (e : ι ≃ Fin s)
    (d : ℕ) (p : MvPolynomial ι ℤ) {b : ℤ} (hb : 0 < b)
    (hd : ∀ i, p.degreeOf i ≤ d) (hc : ∀ m, |p.coeff m| < b)
    (he : MvPolynomial.eval (fun i => b^((d+1)^(e i).val)) p = 0) : p = 0 := by
  apply (MvPolynomial.rename_injective e e.injective)
  rw [map_zero]
  apply eq_zero_of_kronecker_eval_zero d _ hb
  · intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [MvPolynomial.degreeOf_rename_of_injective e.injective]
    exact hd i
  · intro n
    obtain ⟨m, rfl⟩ := (Finsupp.equivCongrLeft e).surjective n
    rw [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain,
      MvPolynomial.coeff_rename_mapDomain _ e.injective]
    exact hc m
  · rw [MvPolynomial.eval_rename]
    exact he

section FourCycleExample

open scoped Matrix
open Matrix SpectralCubic SpectralMatching
open MatchingDetCertificate (fourCycleGap referenceGap)

private def axis {R : Type*} [CommRing R] (i : Fin 14) : R :=
  BlockGapCoordinates.ordinaryInt 8 (basisIndex i)

private theorem map_quadratic {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (v : Fin 14 → R) : f (quadratic v) = quadratic (f ∘ v) := by
  have h : f ∘ (ones : Fin 14 → R) = (ones : Fin 14 → S) := by
    funext i
    simp [ones]
  rw [quadratic, SpectralEliminant.map_polar, h]
  rfl

private theorem quadratic_add_smul {R : Type*} [CommRing R] (e v : Fin 14 → R) (t : R) :
    quadratic (e + t • v) = quadratic e + 2*t*polar e ones v + t^2*quadratic v := by
  have hs := polar_exchange_outer e (ones : Fin 14 → R) v
  unfold quadratic
  simp only [polar, add_dotProduct, smul_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul] at hs ⊢
  rw [← hs]
  ring

/-- The quadratic invariant on the `2413` slice, verified from its value at the base eleven. -/
theorem four_cycle_quadratic_certificate :
    quadratic (fourCycleGap (X : ℤ[X])) = 2 * (1 + X) := by
  let e : Fin 14 → ℤ := referenceGap
  let v : Fin 14 → ℤ := axis
  let eP := (Polynomial.C : ℤ →+* ℤ[X]) ∘ e
  let vP := (Polynomial.C : ℤ →+* ℤ[X]) ∘ v
  let p : ℤ[X] := quadratic (fourCycleGap (X : ℤ[X])) - 2 * (1 + X)
  have hgap : fourCycleGap (X : ℤ[X]) = eP + (X : ℤ[X]) • vP := by
    funext i
    change ((e i : ℤ) : ℤ[X]) + X * ((v i : ℤ) : ℤ[X]) =
      Polynomial.C (e i) + X * Polynomial.C (v i)
    simp
  have hOne : (Polynomial.C : ℤ →+* ℤ[X]) ∘ (ones : Fin 14 → ℤ) = (ones : Fin 14 → ℤ[X]) := by
    funext i
    simp [ones]
  have hPolar : Polynomial.C (polar e ones v) = polar eP ones vP := by
    rw [SpectralEliminant.map_polar, hOne]
  have hp : p = Polynomial.monomial 0 (quadratic e-2) +
      Polynomial.monomial 1 (2*polar e ones v-2) + Polynomial.monomial 2 (quadratic v) := by
    change quadratic (fourCycleGap (X : ℤ[X])) - 2*(1+X) = _
    rw [hgap, quadratic_add_smul, ← hPolar]
    change quadratic (Polynomial.C ∘ e) + 2*X*Polynomial.C (polar e ones v) +
      X^2*quadratic (Polynomial.C ∘ v) - 2*(1+X) = _
    rw [← map_quadratic Polynomial.C e, ← map_quadratic Polynomial.C v]
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, pow_one, mul_one, map_sub,
      map_mul, map_ofNat]
    ring
  have h₀ : |quadratic e - 2| < (11 : ℤ) := by
    change |quadratic (referenceGap : Fin 14 → ℤ) - 2| < (11 : ℤ)
    decide +kernel
  have h₁ : |2 * polar e ones v - 2| < (11 : ℤ) := by
    change |2 * polar (referenceGap : Fin 14 → ℤ) ones axis - 2| < (11 : ℤ)
    decide +kernel
  have h₂ : |quadratic v| < (11 : ℤ) := by
    change |quadratic (axis : Fin 14 → ℤ)| < (11 : ℤ)
    decide +kernel
  have hBound (j : ℕ) : |p.coeff j| < (11 : ℤ) := by
    rw [hp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_monomial]
    rcases j with _ | _ | _ | j
    · simpa using h₀
    · simpa using h₁
    · simpa using h₂
    · simp
  have hEvalGap : evalRingHom (11 : ℤ) ∘ fourCycleGap (X : ℤ[X]) = fourCycleGap (11 : ℤ) := by
    rw [hgap]
    funext i
    change (Polynomial.C (e i) + X * Polynomial.C (v i)).eval 11 = e i + 11*v i
    simp
  have hEvalInt : quadratic (fourCycleGap (11 : ℤ)) = 24 := by decide +kernel
  have hEval : p.eval 11 = 0 := by
    change evalRingHom (11 : ℤ) (quadratic (fourCycleGap (X : ℤ[X])) - 2*(1+X)) = 0
    rw [map_sub, map_quadratic, hEvalGap, hEvalInt]
    change 24 - (2 * (1+X) : ℤ[X]).eval 11 = 0
    norm_num
  exact sub_eq_zero.mp (polynomial_eq_zero_of_eval_zero p (by decide) hBound hEval)

end FourCycleExample

end OMA.MDO4.KroneckerCertificate
