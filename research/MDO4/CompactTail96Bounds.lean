import MDO4.CompactTail96Metrics

/-! One mass envelope and one degree check per chart for all five extrapolators. -/
namespace OMA.MDO4.CompactTail96Bounds

open scoped Matrix BigOperators
open SectionPolynomial (Term)
open SectionExpression (Expr)
open LaurentSection (cleared)
open SixRow96Radial (terms weighted moving weight)
open SixRow96Packed (chart clearing degrees expression lower)
open SixRow96ChartsData (box bits)
open CompactTail96Metrics (powers bound_cleared degree_cleared_le)

private abbrev N : Fin 6 ↪ Fin 12 := Fin.castAddEmb 6
private abbrev D : Fin 6 ↪ Fin 12 := Fin.natAddEmb 6

private def code : Fin 5 → Fin 12 → ℕ := ![
  ![65,257,1025,4097,16385,65537,66,258,1026,1,1,1],
  ![66,257,1025,4097,16385,65537,1,324,1092,1,1,1],
  ![66,389,1025,4097,16777,65537,1,324,1092,1,16772,1],
  ![66,389,1421,4097,16777,67041,1,324,1492,1,16772,66692],
  ![323,258,1541,5915,16972,67428,1,1,1284,5900,16970,67414]]

private def factorMass (c : Fin 5) (j : Fin 12) : ℕ := code c j % 64
private def factorDegree (c : Fin 5) (i : Fin 6) (j : Fin 12) : ℕ := (code c j >>> (6+2*i.val)) % 4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem factors_exact (c : Fin 5) (j : Fin 12) :
    ((chart c).factor j).coefficientBound = factorMass c j ∧
      ∀ i, ((chart c).factor j).coordinateDegree i = factorDegree c i j := by
  revert c j
  decide +kernel

private theorem sum_pick (f : Fin 6 ↪ Fin 12) (t : Term 6) (j : Fin 6) :
    (∑ i, (if f j = f i then 1 else 0)*t.powers i) = t.powers j := by
  have he (i : Fin 6) : (if f j = f i then 1 else 0)*t.powers i = if i = j then t.powers i else 0 := by
    by_cases h : i = j
    · simp [h]
    · have hn : f j ≠ f i := fun hh => h (f.injective hh).symm
      simp [h,hn]
  simp_rw [he]
  simp

private theorem disjoint_indices (i j : Fin 6) : N i ≠ D j := by
  intro h
  have he := congrArg Fin.val h
  change i.val = 6+j.val at he
  omega

private def factoredPowers (t : Term 6) : Fin 12 → ℕ :=
  Fin.append (m := 6) (n := 6) t.powers (fun j => degrees j-t.powers j)

private theorem powers_eq (c : Fin 5) (t : Term 6) : powers (chart c) clearing t = factoredPowers t := by
  funext j
  refine Fin.addCases (m := 6) (n := 6) ?_ ?_ j
  · intro i
    unfold powers
    rw [show clearing (Fin.castAdd 6 i) = 0 from Fin.append_left _ _ _]
    change 0+(∑ k, (if N i = N k then 1 else 0)*t.powers k)-
      (∑ k, (if N i = D k then 1 else 0)*t.powers k) = factoredPowers t (Fin.castAdd 6 i)
    simp only [sum_pick,disjoint_indices,if_false,zero_mul,Finset.sum_const_zero,zero_add,
      Nat.sub_zero,factoredPowers,Fin.append_left]
  · intro i
    have hd (k : Fin 6) : D i ≠ N k := (disjoint_indices k i).symm
    unfold powers
    rw [show clearing (Fin.natAdd 6 i) = degrees i from Fin.append_right _ _ _]
    change degrees i+(∑ k, (if D i = N k then 1 else 0)*t.powers k)-
      (∑ k, (if D i = D k then 1 else 0)*t.powers k) = factoredPowers t (Fin.natAdd 6 i)
    simp only [sum_pick,hd,if_false,zero_mul,Finset.sum_const_zero,Nat.add_zero,
      factoredPowers,Fin.append_right]

private def termMass (c : Fin 5) (t : Term 6) : ℕ := ∏ j, factorMass c j^(factoredPowers t j)

private def radius (t : Term 6) : ℕ := t.powers 3+t.powers 4+t.powers 5

private theorem radius_eq (t : Term 6) : CrossedScalePolynomial.degree moving t = radius t := by
  simp [CrossedScalePolynomial.degree,moving,radius,Finset.sum_insert,add_assoc]

private def envelope (j : ℕ) : ℕ := if h : j < 5 then (![10,10,10,9,6] : Fin 5 → ℕ) ⟨j,h⟩ else 0

private theorem weight_le (k : Fin 5) (j : ℕ) : (SixRow96Radial.weight k j).natAbs ≤ envelope j := by
  by_cases hj : j < 5
  · have h : ∀ k u : Fin 5, (SixRow96Radial.coefficients k u).natAbs ≤ (![10,10,10,9,6] : Fin 5 → ℕ) u := by decide +kernel
    simpa only [SixRow96Radial.weight,envelope,dif_pos hj] using h k ⟨j,hj⟩
  · simp [SixRow96Radial.weight,envelope,hj]

private def anchor : Term 6 := ⟨-1,![0,0,1,0,0,0]⟩

private def massEnvelope (c : Fin 5) (l : List (Term 6)) : ℕ := termMass c anchor +
  (l.map fun t => envelope (radius t)*t.coefficient.natAbs*termMass c t).sum

private theorem summed_mass (c k : Fin 5) (l : List (Term 6)) :
    ((weighted k l).map fun t => t.coefficient.natAbs*termMass c t).sum ≤
      (l.map fun t => envelope (radius t)*t.coefficient.natAbs*termMass c t).sum := by
  induction l with
  | nil => exact le_rfl
  | cons t l ih =>
      simp only [weighted,List.map_cons,List.sum_cons,Int.natAbs_mul,radius_eq]
      simp only [weighted,radius_eq] at ih
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (weight_le k _))) ih

private theorem bound_envelope (c k : Fin 5) (l : List (Term 6)) :
    (cleared (chart c) clearing (anchor::weighted k l)).coefficientBound ≤ massEnvelope c l := by
  have ht (t : Term 6) : (∏ j, ((chart c).factor j).coefficientBound^(powers (chart c) clearing t j)) =
      termMass c t := by
    simp only [powers_eq,(factors_exact _ _).1,termMass]
  rw [bound_cleared,massEnvelope]
  simp only [ht,List.map_cons,List.sum_cons]
  rw [show anchor.coefficient.natAbs = 1 from rfl,one_mul]
  exact Nat.add_le_add_left (summed_mass c k l) _

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem mass_valid (c : Fin 5) : massEnvelope c terms < 2^bits c := by
  fin_cases c <;> decide +kernel

private def Fits (t : Term 6) : Prop := (∀ i, t.powers i ≤ degrees i) ∧ t.powers 0+t.powers 1+t.powers 5 ≤ 6

private instance (t : Term 6) : Decidable (Fits t) := inferInstanceAs (Decidable
  ((∀ i, t.powers i ≤ degrees i) ∧ t.powers 0+t.powers 1+t.powers 5 ≤ 6))

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem all_fit : ∀ t ∈ terms, Fits t := by decide +kernel

private theorem fit_lower (k : Fin 5) (t : Term 6) (h : t ∈ lower k) : Fits t := by
  rcases List.mem_cons.mp h with rfl | h
  · decide +kernel
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact all_fit u hu

private def degreeCap (c : Fin 5) (i : Fin 6) : ℕ :=
  ∑ j : Fin 6, max (factorDegree c i (N j)) (factorDegree c i (D j))*degrees j

private theorem cap_check (c : Fin 5) (i : Fin 6) : c = 3 ∧ i = 0 ∨ degreeCap c i ≤ box c i := by
  revert c i
  decide +kernel

private theorem degree_chart (c : Fin 5) (i : Fin 6) (t : Term 6) (h : Fits t) :
    (∑ j, factorDegree c i j*factoredPowers t j) ≤ box c i := by
  rw [Fin.sum_univ_add (a := 6) (b := 6),← Finset.sum_add_distrib]
  simp only [factoredPowers,Fin.append_left,Fin.append_right]
  rcases cap_check c i with ⟨rfl,rfl⟩ | hb
  · have ⟨hh,he⟩ := h
    have hb₀ := hh 1
    have hc₀ := hh 2
    have hf₀ := hh 5
    simp only [Fin.sum_univ_six]
    change 1*t.powers 0+0*(3-t.powers 0)+(2*t.powers 1+1*(3-t.powers 1))+
      (2*t.powers 2+3*(3-t.powers 2))+(0*t.powers 3+0*(2-t.powers 3))+
      (2*t.powers 4+2*(2-t.powers 4))+(3*t.powers 5+2*(2-t.powers 5)) ≤ 26
    have he₀ := hh 4
    change t.powers 1 ≤ 3 at hb₀
    change t.powers 2 ≤ 3 at hc₀
    change t.powers 5 ≤ 2 at hf₀
    change t.powers 4 ≤ 2 at he₀
    omega
  · apply le_trans _ hb
    apply Finset.sum_le_sum
    intro j _
    let u := factorDegree c i (N j)
    let v := factorDegree c i (D j)
    let b := max u v
    have he := add_le_add (Nat.mul_le_mul_right (t.powers j) (le_max_left u v))
      (Nat.mul_le_mul_right (degrees j-t.powers j) (le_max_right u v))
    change _ ≤ b*degrees j
    refine he.trans_eq ?_
    rw [← Nat.mul_add,Nat.add_comm (t.powers j),Nat.sub_add_cancel (h.1 j)]

private theorem bounded_expression (c k : Fin 5) (i : Fin 6) : (expression c k).coordinateDegree i ≤ box c i := by
  apply degree_cleared_le
  intro t ht
  simp only [powers_eq,(factors_exact _ _).2]
  exact degree_chart c i t (fit_lower k t ht)

/-- All five bounds follow from the common height and source exponent checks. -/
theorem checked (c : Fin 5) : SixRow96PackedReuse.checkedBounds c = true := by
  apply List.all_eq_true.mpr
  intro k _
  simp only [SectionExpression.checkBounds,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨(bound_envelope c k terms).trans_lt (mass_valid c),bounded_expression c k⟩

end OMA.MDO4.CompactTail96Bounds
