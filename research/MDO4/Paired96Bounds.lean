import MDO4.Paired96ChartData
import MDO4.CompactTail96Metrics

/-! Shared degree and mass bounds for the four paired CCF checks. -/
namespace OMA.MDO4.Paired96Bounds

open Matrix SectionExpression
open LaurentSection (cleared termBound)
open Paired96ChartData (chart up down clearing box bits)
open Paired96Polynomial (marginTerms degrees fits)
open SectionPolynomial (Term)
open CompactTail96Metrics (powers bound_cleared degree_cleared_le)
open scoped BigOperators

private def left : Fin 6 ↪ Fin 12 := ⟨Fin.castAdd 6,Fin.castAdd_injective 6 6⟩
private def right : Fin 6 ↪ Fin 12 := ⟨Fin.natAdd 6,Fin.natAdd_injective 6 6⟩

private theorem disjoint (i j : Fin 6) : left i ≠ right j := by
  intro h
  have hr := congrArg Fin.val h
  change i.val = 6+j.val at hr
  omega

private theorem select_sum (f : Fin 6 ↪ Fin 12) (p : Fin 6 → ℕ) (j : Fin 6) :
    (∑ i, (if f j = f i then 1 else 0)*p i) = p j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [show f j ≠ f i from fun h => hi (f.injective h).symm]
  · simp

theorem terms_fit (c : Fin 4) (t : Term 6) (ht : t ∈ marginTerms) : termBound (chart c) clearing t := by
  intro j
  refine Fin.addCases (m := 6) (n := 6) ?_ ?_ j
  · intro i
    change (∑ k, (if left i = right k then 1 else 0)*t.powers k) ≤ _
    simp [disjoint]
  · intro i
    change (∑ k, (if right i = right k then 1 else 0)*t.powers k) ≤
      clearing (Fin.natAdd 6 i)+(∑ k, (if right i = left k then 1 else 0)*t.powers k)
    have h (j : Fin 6) := (disjoint j i).symm
    simpa only [select_sum,h,if_false,zero_mul,Finset.sum_const_zero,add_zero,clearing,Fin.addCases_right]
      using fits t ht i

theorem powers_eq (c : Fin 4) (t : Term 6) : powers (chart c) clearing t =
    Fin.append t.powers (fun i => degrees i-t.powers i) := by
  funext j
  refine Fin.addCases (m := 6) (n := 6) ?_ ?_ j
  · intro i
    change clearing (Fin.castAdd 6 i)+(∑ k, (if left i = left k then 1 else 0)*t.powers k)-
      (∑ k, (if left i = right k then 1 else 0)*t.powers k) = _
    simp only [clearing,Fin.addCases_left,select_sum,disjoint,if_false,zero_mul,
      Finset.sum_const_zero,zero_add,Nat.sub_zero,Fin.append_left]
  · intro i
    have h (j : Fin 6) := (disjoint j i).symm
    change clearing (Fin.natAdd 6 i)+(∑ k, (if right i = left k then 1 else 0)*t.powers k)-
      (∑ k, (if right i = right k then 1 else 0)*t.powers k) = _
    simp only [clearing,Fin.addCases_right,select_sum,h,if_false,zero_mul,Finset.sum_const_zero,
      add_zero,Fin.append_right]

private def maxDegree (c : Fin 4) (i j : Fin 6) : ℕ :=
  max ((up c j).coordinateDegree i) ((down c j).coordinateDegree i)
private def maxMass (c : Fin 4) (j : Fin 6) : ℕ :=
  max ((up c j).coefficientBound) ((down c j).coefficientBound)

private theorem degree_envelope (c : Fin 4) (i : Fin 6) :
    (∑ j, maxDegree c i j*degrees j) ≤ box c i := by revert c i; decide +kernel

private theorem bounded_degree (c : Fin 4) (i : Fin 6) :
    (cleared (chart c) clearing marginTerms).coordinateDegree i ≤ box c i := by
  apply degree_cleared_le
  intro t ht
  rw [powers_eq,Fin.sum_univ_add (a := 6) (b := 6)]
  simp only [chart,Fin.addCases_left,Fin.addCases_right,Fin.append_left,Fin.append_right]
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum (fun j _ => ?_)).trans (degree_envelope c i)
  calc
    _ ≤ maxDegree c i j*t.powers j+maxDegree c i j*(degrees j-t.powers j) :=
      add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _)) (Nat.mul_le_mul_right _ (le_max_right _ _))
    _ = _ := by rw [← Nat.mul_add,add_comm (t.powers j),Nat.sub_add_cancel (fits t ht j)]

private def massEnvelope (c : Fin 4) : ℕ := ∏ j, maxMass c j^degrees j

private theorem bounded_mass (c : Fin 4) :
    (cleared (chart c) clearing marginTerms).coefficientBound ≤ SectionPolynomial.mass marginTerms*massEnvelope c := by
  rw [bound_cleared]
  have h (t : Term 6) (ht : t ∈ marginTerms) :
      (∏ j, ((chart c).factor j).coefficientBound^(powers (chart c) clearing t j)) ≤ massEnvelope c := by
    rw [powers_eq,Fin.prod_univ_add (a := 6) (b := 6)]
    simp only [chart,Fin.addCases_left,Fin.addCases_right,Fin.append_left,Fin.append_right]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro j _
    calc
      _ ≤ maxMass c j^t.powers j*maxMass c j^(degrees j-t.powers j) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left ..) _) (Nat.pow_le_pow_left (le_max_right ..) _)
      _ = _ := by rw [← pow_add,add_comm (t.powers j),Nat.sub_add_cancel (fits t ht j)]
  generalize marginTerms = l at h ⊢
  induction l with
  | nil => simp [SectionPolynomial.mass]
  | cons t l ih =>
    simp only [List.map_cons,List.sum_cons,SectionPolynomial.mass,add_mul]
    exact add_le_add (Nat.mul_le_mul_left _ (h t List.mem_cons_self))
      (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 35000000 in
private theorem width (c : Fin 4) : SectionPolynomial.mass marginTerms*massEnvelope c < 2^(bits c) := by
  revert c
  decide +kernel

theorem checkedBounds (c : Fin 4) : checkBounds (box c) (bits c) (cleared (chart c) clearing marginTerms) = true := by
  simp only [checkBounds,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨(bounded_mass c).trans_lt (width c),bounded_degree c⟩

end OMA.MDO4.Paired96Bounds
