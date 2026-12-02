import MDO4.FiveChamberCoordinates
import MDO4.FiveSectionProjection

/-! Principal compression and exact denominator clearing for larger sections. -/

namespace OMA.MDO4.SixChamberProjection

open scoped BigOperators
open SectionExpression (Expr)
open SectionPolynomial (Term value)
open FiveChamberCertificate (constant)
open FiveChamberGenerators (slack)
open FiveChamberCoordinates (power)
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open BudgetSymmetry (stabilizerUnitary ordinaryCost_stabilizer exceptional_stabilizer)

variable {s : ℕ}

private theorem swap_zero : ContactOrbitData.axis 2 0 = 1 := by decide +kernel
private theorem swap_one : ContactOrbitData.axis 2 1 = 0 := by decide +kernel

private theorem compress_pair (U : Unitary4) (i j : Fin 13) {a b E : ℝ}
    (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hE : 0 ≤ E)
    (h : a*ordinaryCost (weight U) i+b*ordinaryCost (weight U) j+E <
      -expectation (weight U) exceptional) :
    0 < 1-a*b ∧ a*ordinaryCost (weight U) i+E/(1-a*b) < -expectation (weight U) exceptional := by
  rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact FiveSectionProjection.compress_principal_pair U ha hb hE h
  · let V := stabilizerUnitary 2 U
    have hV : a*ordinaryCost (weight V) 0+b*ordinaryCost (weight V) 1+E <
        -expectation (weight V) exceptional := by
      simpa only [V, ordinaryCost_stabilizer, exceptional_stabilizer, swap_zero, swap_one] using h
    have hp := FiveSectionProjection.compress_principal_pair V ha hb hE hV
    simpa only [V, ordinaryCost_stabilizer, exceptional_stabilizer, swap_zero, swap_one] using hp

/-- Remove one principal cost, rescale all other nonprincipal coordinates,
and leave each surviving principal coefficient fixed. -/
noncomputable def projected (axes : Fin s ↪ Fin 13) (removed : Fin s) (x : Fin s → ℝ) (u : ℝ) (i : Fin s) : ℝ :=
  if i = removed then 0 else if 3 ≤ (axes i).val then x i/u else x i

private theorem sum_pair_split (i j : Fin s) (hne : i ≠ j) (f : Fin s → ℝ) :
    (∑ k, f k) = f i+f j+∑ k ∈ (Finset.univ.erase i).erase j, f k := by
  have hj : j ∈ (Finset.univ : Finset (Fin s)).erase i := by simp [hne.symm]
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase (Finset.univ.erase i) f hj]
  ring

/-- The projected point stays in the strict budget of the same unitary. -/
theorem projected_budget (U : Unitary4) (axes : Fin s ↪ Fin 13) (i j : Fin s) (hne : i ≠ j)
    (hij : (axes i = 0 ∧ axes j = 1) ∨ (axes i = 1 ∧ axes j = 0))
    (x : Fin s → ℝ) (hx : ∀ k, 0 ≤ x k)
    (hc : (∑ k, x k*ordinaryCost (weight U) (axes k)) < -expectation (weight U) exceptional) :
    let u := 1-x i*x j
    0 < u ∧ (∀ k, 0 ≤ projected axes j x u k) ∧
    (∑ k, projected axes j x u k*ordinaryCost (weight U) (axes k)) <
      -expectation (weight U) exceptional := by
  let m := fun k => ordinaryCost (weight U) (axes k)
  let I := (Finset.univ.erase i).erase j
  let E := ∑ k ∈ I, x k*m k
  have hm (k : Fin s) : 0 ≤ m k := ordinaryCost_nonneg U _
  have hE : 0 ≤ E := Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (hm k)
  have hc' : x i*m i+x j*m j+E < -expectation (weight U) exceptional := by
    rw [sum_pair_split i j hne] at hc
    exact hc
  let u := 1-x i*x j
  let y := projected axes j x u
  obtain ⟨hu,hbound⟩ := compress_pair U (axes i) (axes j) hij (hx i) (hx j) hE hc'
  have hu' : 0 < u := hu
  have hu₁ : u ≤ 1 := sub_le_self _ (mul_nonneg (hx i) (hx j))
  have hy (k : Fin s) : 0 ≤ y k := by
    unfold y projected
    split
    · exact le_rfl
    · split
      · exact div_nonneg (hx k) hu'.le
      · exact hx k
  have hi : ¬3 ≤ (axes i).val := by
    rcases hij with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] <;> decide
  have hkeep : y i = x i := by simp [y, projected, hne, hi]
  have hremove : y j = 0 := by simp [y, projected]
  have hle (k : Fin s) : y k ≤ x k/u := by
    unfold y projected
    split
    · exact div_nonneg (hx k) hu'.le
    · split
      · exact le_rfl
      · exact (le_div_iff₀ hu').2 (mul_le_of_le_one_right (hx k) hu₁)
  have hsum : (∑ k ∈ I, y k*m k) ≤ E/u := by
    calc
      _ ≤ ∑ k ∈ I, (x k/u)*m k := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (hle k) (hm k)
      _ = E/u := by
        rw [show E/u = ∑ k ∈ I, (x k*m k)/u by simp [E, Finset.sum_div]]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
  refine ⟨hu',hy,?_⟩
  change (∑ k, y k*m k) < -expectation (weight U) exceptional
  rw [sum_pair_split i j hne, hkeep, hremove, zero_mul, add_zero]
  exact (add_le_add le_rfl hsum).trans_lt hbound

/-- The exponent added to the denominator by the nonprincipal coordinates. -/
def freeDegree (axes : Fin s ↪ Fin 13) (t : Term s) : ℕ :=
  ∑ k, if 3 ≤ (axes k).val then t.powers k else 0

/-- Clear the denominator in a donor table after principal compression. -/
def rescaled (axes : Fin s ↪ Fin 13) (i j : Fin s) (D : ℕ) : List (Term s) → Expr s
  | [] => constant 0
  | t :: l => .add (.mul (.table [t]) (power (slack i j) (D-freeDegree axes t)))
      (rescaled axes i j D l)

private theorem value_projected_term (axes : Fin s ↪ Fin 13) (j : Fin s) (u : ℝ)
    (x : Fin s → ℝ) (t : Term s) (hz : t.powers j = 0) :
    value (projected axes j x u) [t] = value x [t]/u^(freeDegree axes t) := by
  have hp : (∏ i, (projected axes j x u i)^t.powers i) =
      (∏ i, x i^t.powers i)/u^(freeDegree axes t) := by
    rw [freeDegree, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i = j
    · subst i
      simp [hz]
    · by_cases hfree : 3 ≤ (axes i).val
      · simp [projected, h, hfree, div_pow]
      · simp [projected, h, hfree]
  simp only [value, add_zero, hp]
  ring

/-- A checked free degree and independence of the removed principal axis
identify the rescaled polynomial with a positive multiple at the projected point. -/
theorem rescaled_value (axes : Fin s ↪ Fin 13) (i j : Fin s) (D : ℕ) (l : List (Term s))
    (hdeg : ∀ t ∈ l, freeDegree axes t ≤ D) (hzero : ∀ t ∈ l, t.powers j = 0)
    (x : Fin s → ℝ) (hu : 0 < 1-x i*x j) :
    (rescaled axes i j D l).value x =
      (1-x i*x j)^D * value (projected axes j x (1-x i*x j)) l := by
  let u := 1-x i*x j
  have hslack : (slack i j).value x = u := by
    simp [slack, Expr.value, u]
  have hu' : 0 < u := hu
  change (rescaled axes i j D l).value x = u^D*value (projected axes j x u) l
  induction l with
  | nil => simp [rescaled, value]
  | cons t l ih =>
    have ht := hdeg t List.mem_cons_self
    have hz := hzero t List.mem_cons_self
    have hs : value (projected axes j x u) [t] = value x [t]/u^(freeDegree axes t) :=
      value_projected_term axes j u x t hz
    have hpow : u^D = u^(freeDegree axes t)*u^(D-freeDegree axes t) := by
      rw [← pow_add, Nat.add_sub_of_le ht]
    have hm : value x [t]*u^(D-freeDegree axes t) =
        u^D*value (projected axes j x u) [t] := by
      rw [hs,hpow]
      field_simp [hu'.ne']
    have hl := ih (fun t ht => hdeg t (List.mem_cons_of_mem _ ht))
      (fun t ht => hzero t (List.mem_cons_of_mem _ ht))
    simp only [rescaled, Expr.value, FiveChamberCoordinates.power_value,hslack,hm,hl]
    simp only [value, add_zero]
    ring

/-- Boolean sparse-table checks give the denominator-clearing identity. -/
theorem rescaled_value_of_checks (axes : Fin s ↪ Fin 13) (i j : Fin s) (D : ℕ) (l : List (Term s))
    (hdeg : l.all (fun t => decide (freeDegree axes t ≤ D)) = true)
    (hzero : l.all (fun t => decide (t.powers j = 0)) = true)
    (x : Fin s → ℝ) (hu : 0 < 1-x i*x j) :
    (rescaled axes i j D l).value x =
      (1-x i*x j)^D * value (projected axes j x (1-x i*x j)) l :=
  rescaled_value axes i j D l
    (by simpa only [List.all_eq_true, decide_eq_true_eq] using hdeg)
    (by simpa only [List.all_eq_true, decide_eq_true_eq] using hzero) x hu

end OMA.MDO4.SixChamberProjection
