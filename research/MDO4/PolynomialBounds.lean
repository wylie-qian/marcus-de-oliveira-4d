import MDO4.SpectralEliminant

/-! Integer coefficient bounds for sums, products and determinants on the matching slices. -/
namespace OMA.MDO4.PolynomialBounds

open scoped BigOperators
open MvPolynomial

variable {ι : Type*}

private noncomputable abbrev liftNat := MvPolynomial.map (σ := ι) (Nat.castRingHom ℤ)
private noncomputable abbrev weightOne (p : MvPolynomial ι ℕ) := eval (fun _ => 1) p

/-- A difference of two nonnegative-coefficient polynomials with combined mass at most n. -/
def Majorized (p : MvPolynomial ι ℤ) (n : ℕ) : Prop :=
  ∃ a b : MvPolynomial ι ℕ, p = liftNat a - liftNat b ∧ weightOne a + weightOne b ≤ n

theorem mono {p : MvPolynomial ι ℤ} {m n : ℕ} (hp : Majorized p m) (h : m ≤ n) : Majorized p n := by
  obtain ⟨a,b,hab,hb⟩ := hp
  exact ⟨a,b,hab,hb.trans h⟩

private theorem coeff_le_weightOne (p : MvPolynomial ι ℕ) (k : ι →₀ ℕ) : coeff k p ≤ weightOne p := by
  classical
  simp only [weightOne, eval_eq, one_pow, Finset.prod_const_one, mul_one]
  by_cases h : k ∈ p.support
  · exact Finset.single_le_sum (fun i _ => Nat.zero_le (coeff i p)) h
  · simp [notMem_support_iff.mp h]

/-- Every coefficient satisfies the same integer absolute-value bound. -/
theorem abs_coeff_le {p : MvPolynomial ι ℤ} {n : ℕ} (hp : Majorized p n) (k : ι →₀ ℕ) :
    |coeff k p| ≤ (n : ℤ) := by
  obtain ⟨a,b,rfl,h⟩ := hp
  simp only [coeff_sub, liftNat, coeff_map]
  change |((coeff k a : ℕ) : ℤ) - ((coeff k b : ℕ) : ℤ)| ≤ (n : ℤ)
  have ha := coeff_le_weightOne a k
  have hb := coeff_le_weightOne b k
  rw [abs_le]
  omega

theorem natConstant (n : ℕ) : Majorized (C (n : ℤ) : MvPolynomial ι ℤ) n :=
  ⟨C n,0,by simp [liftNat],by simp [weightOne]⟩

theorem zero : Majorized (0 : MvPolynomial ι ℤ) 0 := by simpa using natConstant (ι := ι) 0

theorem one : Majorized (1 : MvPolynomial ι ℤ) 1 := by simpa using natConstant (ι := ι) 1

theorem variable_bound (i : ι) : Majorized (X i) 1 :=
  ⟨X i,0,by simp [liftNat],by simp [weightOne]⟩

theorem neg {p : MvPolynomial ι ℤ} {m : ℕ} (hp : Majorized p m) : Majorized (-p) m := by
  obtain ⟨a,b,rfl,h⟩ := hp
  exact ⟨b,a,by abel,(Nat.add_comm _ _).trans_le h⟩

theorem intConstant (z : ℤ) : Majorized (C z : MvPolynomial ι ℤ) z.natAbs := by
  cases z with
  | ofNat n => exact natConstant n
  | negSucc n => simpa using neg (natConstant (ι := ι) (n+1))

theorem add {p q : MvPolynomial ι ℤ} {m n : ℕ} (hp : Majorized p m) (hq : Majorized q n) :
    Majorized (p+q) (m+n) := by
  obtain ⟨a,b,rfl,h⟩ := hp
  obtain ⟨c,d,rfl,h'⟩ := hq
  refine ⟨a+c,b+d,by simp only [map_add]; abel,?_⟩
  simp only [weightOne, map_add]
  change (weightOne a + weightOne c) + (weightOne b + weightOne d) ≤ m+n
  omega

theorem sub {p q : MvPolynomial ι ℤ} {m n : ℕ} (hp : Majorized p m) (hq : Majorized q n) :
    Majorized (p-q) (m+n) := by simpa only [sub_eq_add_neg] using add hp (neg hq)

theorem mul {p q : MvPolynomial ι ℤ} {m n : ℕ} (hp : Majorized p m) (hq : Majorized q n) :
    Majorized (p*q) (m*n) := by
  obtain ⟨a,b,rfl,h⟩ := hp
  obtain ⟨c,d,rfl,h'⟩ := hq
  refine ⟨a*c+b*d,a*d+b*c,by simp only [map_add,map_mul]; ring,?_⟩
  calc
    _ = (weightOne a + weightOne b) * (weightOne c + weightOne d) := by
      simp only [weightOne, map_add, map_mul]
      ring
    _ ≤ m*n := Nat.mul_le_mul h h'

theorem pow {p : MvPolynomial ι ℤ} {m : ℕ} (hp : Majorized p m) (n : ℕ) :
    Majorized (p^n) (m^n) := by
  induction n with
  | zero => simpa using (one (ι := ι))
  | succ n ih => simpa only [pow_succ] using mul ih hp

theorem sum {α : Type*} (s : Finset α) (p : α → MvPolynomial ι ℤ) (n : α → ℕ)
    (hp : ∀ i ∈ s, Majorized (p i) (n i)) : Majorized (∑ i ∈ s, p i) (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (ι := ι))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add (hp a (Finset.mem_insert_self _ _)) (ih (fun i hi => hp i (Finset.mem_insert_of_mem hi)))

theorem prod {α : Type*} (s : Finset α) (p : α → MvPolynomial ι ℤ) (n : α → ℕ)
    (hp : ∀ i ∈ s, Majorized (p i) (n i)) : Majorized (∏ i ∈ s, p i) (∏ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (ι := ι))
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul (hp a (Finset.mem_insert_self _ _)) (ih (fun i hi => hp i (Finset.mem_insert_of_mem hi)))

theorem sum_uniform {α : Type*} [Fintype α] (p : α → MvPolynomial ι ℤ) (n : ℕ)
    (h : ∀ i, Majorized (p i) n) : Majorized (∑ i, p i) (Fintype.card α * n) := by
  simpa using sum Finset.univ p (fun _ => n) (fun i _ => h i)

theorem matrix_mul {α β γ : Type*} [Fintype β] (L : Matrix α β (MvPolynomial ι ℤ))
    (R : Matrix β γ (MvPolynomial ι ℤ)) (m n : ℕ)
    (hL : ∀ i j, Majorized (L i j) m) (hR : ∀ i j, Majorized (R i j) n) (i j) :
    Majorized ((L*R) i j) (Fintype.card β * (m*n)) :=
  sum_uniform _ _ fun k => mul (hL i k) (hR k j)

/-- A uniform entry bound gives a coefficient bound for the determinant. -/
theorem determinant {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α (MvPolynomial ι ℤ))
    (n : ℕ) (hA : ∀ i j, Majorized (A i j) n) :
    Majorized A.det ((Fintype.card α).factorial * n^(Fintype.card α)) := by
  classical
  rw [Matrix.det_apply]
  have h (s : Equiv.Perm α) : Majorized (∏ i, A (s i) i) (n^(Fintype.card α)) := by
    simpa using prod Finset.univ (fun i => A (s i) i) (fun _ => n) (fun i _ => hA _ _)
  have hs (s : Equiv.Perm α) : Majorized (Equiv.Perm.sign s • ∏ i, A (s i) i) (n^(Fintype.card α)) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with e | e
    · simpa [e] using h s
    · simpa [e] using neg (h s)
  simpa [Fintype.card_perm] using sum Finset.univ _ (fun _ : Equiv.Perm α => n^(Fintype.card α))
    (fun s _ => hs s)

end OMA.MDO4.PolynomialBounds
