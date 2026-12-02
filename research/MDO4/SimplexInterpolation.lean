import Mathlib.Combinatorics.Nullstellensatz

/-! Natural simplex samples determine a multivariate polynomial of bounded total degree. -/
namespace OMA.MDO4.SimplexInterpolation

open scoped BigOperators
open MvPolynomial

variable {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R] [CharZero R]

/-- A polynomial of total degree at most `d` vanishes identically if it
vanishes on the natural lattice simplex of radius `d`. -/
theorem eq_zero_of_eval_zero_simplex (d : ℕ) (p : MvPolynomial ι R)
    (hp : p.totalDegree ≤ d)
    (h : ∀ k : ι → ℕ, (∑ i, k i) ≤ d → eval (fun i => (k i : R)) p = 0) : p = 0 := by
  classical
  by_contra hne
  obtain ⟨m, hm, hmax⟩ := p.support.exists_max_image Finsupp.degree (support_nonempty.mpr hne)
  have hdeg : p.totalDegree = m.degree := by
    change (p.support.sup fun n => n.degree) = m.degree
    exact le_antisymm (Finset.sup_le hmax) (Finset.le_sup hm)
  let e : ℕ ↪ R := ⟨fun n => (n : R), Nat.cast_injective⟩
  let S (i : ι) := (Finset.range (m i + 1)).map e
  have hcard (i : ι) : m i < (S i).card := by simp [S]
  obtain ⟨x, hx, hnonzero⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    p m (mem_support_iff.mp hm) hdeg S hcard
  choose k hk he using fun i => Finset.mem_map.mp (hx i)
  have hk' (i : ι) : k i ≤ m i := Nat.le_of_lt_succ (Finset.mem_range.mp (hk i))
  have hsum : (∑ i, k i) ≤ d := by
    refine (Finset.sum_le_sum fun i _ => hk' i).trans ?_
    rwa [← Finsupp.degree_eq_sum, ← hdeg]
  have hxk : (fun i => (k i : R)) = x := funext he
  exact hnonzero (hxk ▸ h k hsum)

/-- Two degree-`d` polynomials agreeing on the natural lattice simplex are equal. -/
theorem eq_of_eval_eq_simplex (d : ℕ) (p q : MvPolynomial ι R)
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d)
    (h : ∀ k : ι → ℕ, (∑ i, k i) ≤ d → eval (fun i => (k i : R)) p = eval (fun i => (k i : R)) q) :
    p = q := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero_simplex d (p - q) ((totalDegree_sub p q).trans (max_le hp hq))
  intro k hk
  rw [map_sub, sub_eq_zero]
  exact h k hk

/-- The equality test may use bounded coordinates for finite evaluation. -/
theorem eq_of_eval_eq_fin_simplex (d : ℕ) (p q : MvPolynomial ι R)
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d)
    (h : ∀ k : ι → Fin (d + 1), (∑ i, (k i).val) ≤ d →
      eval (fun i => ((k i).val : R)) p = eval (fun i => ((k i).val : R)) q) : p = q := by
  classical
  apply eq_of_eval_eq_simplex d p q hp hq
  intro k hk
  let k' (i : ι) : Fin (d + 1) := ⟨k i, Nat.lt_succ_of_le
    ((Finset.single_le_sum (f := k) (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ i)).trans hk)⟩
  exact h k' hk

end OMA.MDO4.SimplexInterpolation
