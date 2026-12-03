import MDO4.PrincipalPairClosed
import Mathlib.Combinatorics.Colex

/-! Support normalization for the budgets with a positive crossed coefficient. -/
namespace OMA.MDO4.PrincipalCrossedCover

open scoped BigOperators
open BudgetSymmetry (BudgetOn budgetOn_map_iff)
open CanonicalContactNormalization (mean_ray)
open ContactOrbitData (axis)
open PrincipalPairClosed (Bad rawGap_iff)
open SevenContactTarget (positiveSupport)

/-- The reversed thirteen-bit support code, in the order of the canonical axis table. -/
def code (S : Finset (Fin 13)) : ℕ := ∑ i ∈ S, (2 : ℕ) ^ (12 - i.val)

private def reverseIndex : Fin 13 ↪ ℕ := Fin.revPerm.toEmbedding.trans Fin.valEmbedding

private theorem code_sum (S : Finset (Fin 13)) :
    code S = ∑ j ∈ S.map reverseIndex, (2 : ℕ)^j := by
  rw [Finset.sum_map, code]
  apply Finset.sum_congr rfl
  intro j _
  simp [reverseIndex, Fin.val_rev]

private theorem code_bitIndices (S : Finset (Fin 13)) :
    (code S).bitIndices.toFinset = S.map reverseIndex := by
  rw [code_sum]
  exact Finset.toFinset_bitIndices_sum_two_pow _

private theorem code_bound (S : Finset (Fin 13)) : code S < 8192 := by
  have h : S.map reverseIndex ⊆ Finset.range 13 := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_range.mpr i.rev.isLt
  calc
    code S = ∑ j ∈ S.map reverseIndex, (2 : ℕ)^j := code_sum S
    _ ≤ ∑ j ∈ Finset.range 13, (2 : ℕ)^j :=
      Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)
    _ < 8192 := by decide +kernel

private theorem code_testBit (S : Finset (Fin 13)) (j : ℕ) :
    (code S).testBit j = true ↔ j ∈ S.map reverseIndex := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, code_bitIndices]

theorem code_injective : Function.Injective code := by
  intro S T h
  apply Finset.map_injective reverseIndex
  simpa only [code_bitIndices] using congrArg (fun m : ℕ => m.bitIndices.toFinset) h

theorem closed_code_iff (S T : Finset (Fin 13)) : code S &&& code T = code S ↔ S ⊆ T := by
  constructor
  · intro h i hi
    have hs := (code_testBit S (reverseIndex i)).mpr (Finset.mem_map_of_mem _ hi)
    have ht := congrArg (fun m : ℕ => m.testBit (reverseIndex i)) h
    simp only [Nat.testBit_land, hs, Bool.true_and] at ht
    obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp ((code_testBit T _).mp ht)
    exact reverseIndex.injective hji ▸ hj
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_land]
    cases hb : (code S).testBit j with
    | false => rfl
    | true =>
      have ht := (code_testBit T j).mpr (Finset.map_subset_map.mpr h ((code_testBit S j).mp hb))
      simp only [ht, Bool.and_self]

def principalCount (S : Finset (Fin 13)) : ℕ := (S.filter fun i => i.val < 3).card

/-- Bitwise containment in one of the closed receiving supports. -/
def inClosed (m : ℕ) (closed : List ℕ) : Prop := ∃ t ∈ closed, m &&& t = m

instance (m : ℕ) (closed : List ℕ) : Decidable (inClosed m closed) := by
  unfold inClosed
  infer_instance

/-- The two residual lists contain exact full-support codes. -/
def locatedCode (closed first second : List ℕ) (m : ℕ) : Prop :=
  inClosed m closed ∨ m ∈ first ∨ m ∈ second

instance (closed first second : List ℕ) (m : ℕ) :
    Decidable (locatedCode closed first second m) := by
  unfold locatedCode
  infer_instance

def located (closed first second : List ℕ) (S : Finset (Fin 13)) : Prop :=
  locatedCode closed first second (code S)

private theorem count_support (x : Fin 13 → ℝ) :
    principalCount (positiveSupport x) =
      (Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)).card := by
  unfold principalCount positiveSupport
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

private def eligible (p m : ℕ) : Prop :=
  m.bitIndices.length ≤ 6 ∧ (m.bitIndices.toFinset.filter fun j => 10 ≤ j).card = p ∧
    ∃ j ∈ m.bitIndices.toFinset, j < 6

instance (p m : ℕ) : Decidable (eligible p m) := by
  unfold eligible
  infer_instance

private theorem index_classes (i : Fin 13) :
    (10 ≤ reverseIndex i ↔ i.val < 3) ∧ (reverseIndex i < 6 ↔ 7 ≤ i.val) := by
  fin_cases i <;> decide +kernel

private theorem index_principal (i : Fin 13) : 10 ≤ reverseIndex i ↔ i.val < 3 :=
  (index_classes i).1

private theorem eligible_code (p : ℕ) (S : Finset (Fin 13))
    (hcard : S.card ≤ 6) (hp : principalCount S = p) (hc : ∃ i ∈ S, 7 ≤ i.val) :
    eligible p (code S) := by
  have hcard' : (code S).bitIndices.length = S.card := by
    simpa only [List.toFinset_card_of_nodup (code S).bitIndices_nodup, Finset.card_map]
      using congrArg Finset.card (code_bitIndices S)
  have hp' : ((S.map reverseIndex).filter fun j => 10 ≤ j).card = principalCount S := by
    simp only [Finset.filter_map, Finset.card_map, Function.comp_def, index_principal, principalCount]
  obtain ⟨i, hi, hci⟩ := hc
  unfold eligible
  rw [hcard', code_bitIndices, hp']
  exact ⟨hcard, hp, reverseIndex i, Finset.mem_map_of_mem _ hi, (index_classes i).2.mpr hci⟩

private def movement (r : Fin 24) (j : ℕ) : ℕ :=
  (2 : ℕ) ^ (12 - (axis r (Fin.ofNat 13 j).rev).val)

private def moved (r : Fin 24) (m : ℕ) : ℕ := (m.bitIndices.map (movement r)).sum

private theorem moved_code (r : Fin 24) (S : Finset (Fin 13)) :
    moved r (code S) = code (S.map (axis r).toEmbedding) := by
  unfold moved
  rw [← List.sum_toFinset _ (code S).bitIndices_nodup, code_bitIndices, Finset.sum_map,
    code, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  have hv : (Fin.ofNat 13 (reverseIndex i)).rev = i := by
    change (Fin.ofNat 13 i.rev.val).rev = i
    have he : Fin.ofNat 13 i.rev.val = i.rev :=
      Fin.ext (Nat.mod_eq_of_lt i.rev.isLt)
    rw [he, Fin.rev_rev]
  simp only [movement, hv, Equiv.coe_toEmbedding]

private def moveAt (words : Fin 8 → ℕ) (b : Fin 8) (j : ℕ) : Fin 24 :=
  Fin.ofNat 24 ((words b >>> (5*j)) &&& 31)

/-- Check the 1024 low support codes for one choice of the three principal bits. -/
def blockCheck (p : ℕ) (closed first second : List ℕ) (words : Fin 8 → ℕ) (b : Fin 8) : Bool :=
  (List.range 1024).all fun j =>
    let m := 1024 * b.val + j
    if eligible p m then decide (locatedCode closed first second (moved (moveAt words b j) m)) else true

/-- Unpack a checked move from the block matching the support's principal bits. -/
theorem locate {p : ℕ} {closed first second : List ℕ} {words : Fin 8 → ℕ}
    (checked : ∀ b, blockCheck p closed first second words b = true)
    (S : Finset (Fin 13)) (hcard : S.card ≤ 6) (hp : principalCount S = p)
    (hc : ∃ i ∈ S, 7 ≤ i.val) : ∃ r : Fin 24, located closed first second (S.map (axis r).toEmbedding) := by
  let m := code S
  have hm : m < 8192 := code_bound S
  let b : Fin 8 := ⟨m / 1024, by omega⟩
  let j := m % 1024
  have hj : j < 1024 := Nat.mod_lt _ (by decide)
  have he : 1024 * b.val + j = m := by dsimp only [b, j]; omega
  have h := List.all_eq_true.mp (checked b) j (List.mem_range.mpr hj)
  change (if eligible p (1024 * b.val + j) then
    decide (locatedCode closed first second (moved (moveAt words b j) (1024 * b.val + j)))
    else true) = true at h
  rw [he, if_pos (eligible_code p S hcard hp hc), decide_eq_true_eq] at h
  change locatedCode closed first second (moved (moveAt words b j) (code S)) at h
  rw [moved_code] at h
  exact ⟨moveAt words b j, h⟩

/-- Every genuine strict failure has a strict failure in a listed support. -/
theorem normalize {p : ℕ} {closed first second : List ℕ} {words : Fin 8 → ℕ}
    (checked : ∀ b, blockCheck p closed first second words b = true)
    (x : Fin 13 → ℝ) (hcard : (positiveSupport x).card ≤ 6)
    (hp : (Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)).card = p)
    (hc : ∃ i : Fin 13, 7 ≤ i.val ∧ 0 < x i) (hbad : Bad x) :
    ∃ y, Bad y ∧ located closed first second (positiveSupport y) := by
  classical
  by_contra no
  have allLocated (S : Finset (Fin 13)) (hS : located closed first second S) : BudgetOn S := by
    intro V A M μ y hA hμ hy hg he hn
    rw [mean_ray] at hn ⊢
    apply le_of_not_gt
    intro fail
    exact no ⟨y, ⟨V, A, M, μ, hA, hμ, hy, (rawGap_iff ..).mpr hg, hn, fail⟩, he.symm ▸ hS⟩
  obtain ⟨i, hi, hix⟩ := hc
  obtain ⟨r, hr⟩ := locate checked (positiveSupport x) hcard ((count_support x).trans hp)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix⟩, hi⟩
  have budget := (budgetOn_map_iff r _).mp (allLocated _ hr)
  rcases hbad with ⟨V, A, M, μ, hA, hμ, hx, hg, hn, fail⟩
  have bound := budget V A M μ x hA hμ hx ((rawGap_iff ..).mp hg) rfl ((mean_ray V).symm ▸ hn)
  rw [mean_ray] at bound
  exact (not_lt_of_ge bound) fail

end OMA.MDO4.PrincipalCrossedCover
