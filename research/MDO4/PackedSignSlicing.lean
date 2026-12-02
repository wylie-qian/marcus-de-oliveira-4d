import MDO4.PackedSignCertificate
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Check bounded coefficients one coordinate at a time with small integral interpolation nodes. -/

namespace OMA.MDO4.PackedSignSlicing

open scoped BigOperators Polynomial
open MvPolynomial

variable {s : ℕ}

/-- Put the interpolation coordinate first and then read the original ordering. -/
def sample (r : Equiv.Perm (Fin (s+1))) (t : ℤ) (z : Fin s → ℤ) : Fin (s+1) → ℤ :=
  Fin.cons t z ∘ r

/-- A weight matrix is tested on every monomial in the singled-out coordinate. -/
def Interpolates {n : ℕ} (W : Fin (n+1) → Fin (n+1) → ℤ) (a : ℤ) : Prop :=
  ∀ j k, ∑ t, W j t * (t.val : ℤ)^k.val = if j = k then a else 0

private def sumWeighted : List (ℤ × ℤ) → ℤ → ℤ
  | [], v => v
  | (w,x)::l, v =>
    if w = 0 then sumWeighted l v
    else match v+w*x with
    | .ofNat n => sumWeighted l (.ofNat n)
    | .negSucc n => sumWeighted l (.negSucc n)

private theorem sumWeighted_eq (l : List (ℤ × ℤ)) (v : ℤ) :
    sumWeighted l v = v+(l.map (fun u => u.1*u.2)).sum := by
  induction l generalizing v with
  | nil => simp [sumWeighted]
  | cons h l ih =>
    rcases h with ⟨w,x⟩
    by_cases hw : w = 0
    · simp [sumWeighted,hw,ih]
    · simp only [sumWeighted,if_neg hw,List.map_cons,List.sum_cons]
      generalize hv : v+w*x = u
      cases u <;> simp only [] <;> rw [ih,← hv] <;> ring

/-- The integer-only interpolation sum, evaluated with a strict accumulator. -/
def weightedValue {n : ℕ} (W : Fin (n+1) → Fin (n+1) → ℤ) (j : Fin (n+1))
    (v : Fin (n+1) → ℤ) : ℤ :=
  sumWeighted (List.ofFn fun t => (W j t,v t)) 0

theorem weightedValue_eq {n : ℕ} (W : Fin (n+1) → Fin (n+1) → ℤ) (j : Fin (n+1))
    (v : Fin (n+1) → ℤ) : weightedValue W j v = ∑ t, W j t*v t := by
  simp only [weightedValue,sumWeighted_eq,zero_add,List.map_ofFn,Function.comp_apply,List.sum_ofFn]

/-- The small inverse Vandermonde check certifies coefficient extraction for every bounded polynomial. -/
theorem weightedValue_eval {n : ℕ} (W : Fin (n+1) → Fin (n+1) → ℤ) (a : ℤ) (hW : Interpolates W a)
    (p : Polynomial ℤ) (hd : p.natDegree ≤ n) (j : Fin (n+1)) :
    weightedValue W j (fun t => p.eval (t.val : ℤ)) = a*p.coeff j.val := by
  rw [weightedValue_eq]
  have he (t : Fin (n+1)) : p.eval (t.val : ℤ) = ∑ k : Fin (n+1), p.coeff k.val*(t.val : ℤ)^k.val := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
    exact (Fin.sum_univ_eq_sum_range (fun k => p.coeff k*(t.val : ℤ)^k) (n := n+1)).symm
  simp_rw [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k : Fin (n+1), p.coeff k.val * ∑ t : Fin (n+1), W j t * (t.val : ℤ)^k.val := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = a*p.coeff j.val := by
      simp_rw [hW j]
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro k _ hk
        simp [Ne.symm hk]
      · simp

/-- The permuted polynomial's chosen coordinate is the univariate indeterminate. -/
noncomputable def univariate (r : Equiv.Perm (Fin (s+1))) (p : MvPolynomial (Fin (s+1)) ℤ) :
    Polynomial (MvPolynomial (Fin s) ℤ) := finSuccEquiv ℤ s (rename r p)

private theorem rename_degree (r : Equiv.Perm (Fin (s+1))) (p : MvPolynomial (Fin (s+1)) ℤ) (i : Fin (s+1)) :
    (rename r p).degreeOf i = p.degreeOf (r.symm i) := by
  simpa only [Equiv.apply_symm_apply] using degreeOf_rename_of_injective (p := p) r.injective (r.symm i)

private theorem rename_coeff (r : Equiv.Perm (Fin (s+1))) (p : MvPolynomial (Fin (s+1)) ℤ)
    (m : Fin (s+1) →₀ ℕ) : (rename r p).coeff m = p.coeff (m.mapDomain r.symm) := by
  have hm : (m.mapDomain r.symm).mapDomain r = m := by
    ext i
    simp only [Finsupp.mapDomain_equiv_apply]
    simp
  simpa only [hm] using coeff_rename_mapDomain r r.injective p (m.mapDomain r.symm)

theorem sample_evaluation (r : Equiv.Perm (Fin (s+1))) (p : MvPolynomial (Fin (s+1)) ℤ)
    (t : ℤ) (z : Fin s → ℤ) :
    MvPolynomial.eval (sample r t z) p = (Polynomial.map (MvPolynomial.eval z) (univariate r p)).eval t := by
  rw [univariate,← MvPolynomial.eval_eq_eval_mv_eval', MvPolynomial.eval_rename]
  rfl

theorem sample_degree (r : Equiv.Perm (Fin (s+1))) (p : MvPolynomial (Fin (s+1)) ℤ) (z : Fin s → ℤ) :
    (Polynomial.map (MvPolynomial.eval z) (univariate r p)).natDegree ≤ p.degreeOf (r.symm 0) := by
  apply Polynomial.natDegree_map_le.trans
  rw [univariate,natDegree_finSuccEquiv,rename_degree]

/-- A separate packed test for each coefficient of the selected variable. -/
theorem nonneg_coeff_of_sliced_box (d : Fin (s+1) → ℕ) (v w : ℕ) (r : Equiv.Perm (Fin (s+1)))
    (p : MvPolynomial (Fin (s+1)) ℤ) (a : ℤ) (ha : 0 < a) (hw : a*(2:ℤ)^v ≤ (2:ℤ)^w)
    (hd : ∀ i, p.degreeOf i ≤ d i) (hb : ∀ m, |p.coeff m| < (2:ℤ)^v)
    (F : Fin (d (r.symm 0)+1) → (Fin s → ℤ) → ℤ)
    (hF : ∀ j z, F j z = a*(Polynomial.map (MvPolynomial.eval z) (univariate r p)).coeff j.val)
    (hcheck : ∀ j, PackedSignCertificate.checkBox (d ∘ r.symm ∘ Fin.succ) w (F j) = true)
    (m : Fin (s+1) →₀ ℕ) : 0 ≤ p.coeff m := by
  let m' := m.mapDomain r
  have hm : (rename r p).coeff m' = p.coeff m := coeff_rename_mapDomain r r.injective p m
  by_cases hmp : m' ∈ (rename r p).support
  · have hi : m' 0 ≤ d (r.symm 0) :=
      (MvPolynomial.degreeOf_le_iff.mp (show (rename r p).degreeOf 0 ≤ d (r.symm 0) by
       rw [rename_degree]; exact hd _) m' hmp)
    let i : Fin (d (r.symm 0)+1) := ⟨m' 0,Nat.lt_succ_of_le hi⟩
    let q := (univariate r p).coeff i.val
    have he : q.coeff m'.tail = p.coeff m := by
      change ((finSuccEquiv ℤ s (rename r p)).coeff _).coeff _ = _
      rw [finSuccEquiv_coeff_coeff]
      exact (congrArg ((rename r p).coeff) (Finsupp.cons_tail m')).trans hm
    have hqdeg (j : Fin s) : (MvPolynomial.C a*q).degreeOf j ≤ (d ∘ r.symm ∘ Fin.succ) j := by
      exact (degreeOf_C_mul_le _ _ _).trans ((degreeOf_coeff_finSuccEquiv _ _ _).trans
        (by rw [rename_degree]; exact hd _))
    have hqbd (j : Fin s →₀ ℕ) : |(MvPolynomial.C a*q).coeff j| < (2:ℤ)^w := by
      rw [coeff_C_mul,abs_mul,abs_of_pos ha,show q = (univariate r p).coeff i.val from rfl,
        univariate,finSuccEquiv_coeff_coeff,rename_coeff]
      exact (mul_lt_mul_of_pos_left (hb _) ha).trans_le hw
    have hval : ∀ z, F i z = MvPolynomial.eval z (MvPolynomial.C a*q) := by
      intro z
      rw [hF,Polynomial.coeff_map,map_mul,MvPolynomial.eval_C]
    have htest := hcheck i
    rw [funext hval] at htest
    have h := PackedSignCertificate.nonneg_coeff_of_box _ w _ hqdeg hqbd htest m'.tail
    rw [coeff_C_mul,he] at h
    exact (mul_nonneg_iff_of_pos_left ha).mp h
  · rw [← hm,notMem_support_iff.mp hmp]

end OMA.MDO4.PackedSignSlicing
