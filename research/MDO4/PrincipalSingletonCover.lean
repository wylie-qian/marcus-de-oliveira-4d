import MDO4.ContactOrbitCover
import MDO4.BudgetSymmetry

/-! Bitset coverage for principal-free supports in two singleton-count groups. -/
namespace OMA.MDO4.PrincipalSingletonCover

open scoped BigOperators
open BudgetSymmetry (BudgetOn budgetOn_map_iff)
open ContactOrbitCover (mask)
open ContactOrbitData (axis)

def singletonAxes : Finset (Fin 13) := {3,4,5,6}

def singletonCount (S : Finset (Fin 13)) := (S ∩ singletonAxes).card

def countMatches (many : Bool) (n : ℕ) : Prop := if many then 3 ≤ n else n = 2

instance (many : Bool) (n : ℕ) : Decidable (countMatches many n) := by
  unfold countMatches
  infer_instance

private def revIndex : Fin 13 ↪ ℕ := Fin.revPerm.toEmbedding.trans Fin.valEmbedding

private theorem encode_injective : Function.Injective mask := by
  intro S T h
  apply Finset.map_injective revIndex
  apply Finset.geomSum_injective (by decide : 2 ≤ 2)
  exact h

private theorem encode_lt {S : Finset (Fin 13)} (hS : ∀ i ∈ S, 3 ≤ i.val) : mask S < 1024 := by
  have hh : S.map revIndex ⊆ Finset.range 10 := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    have h := hS i hi
    apply Finset.mem_range.mpr
    change (Fin.revPerm i).val < 10
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  calc
    mask S ≤ ∑ i ∈ Finset.range 10, (2:ℕ)^i :=
      Finset.sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => Nat.zero_le _)
    _ < 1024 := by decide +kernel

private theorem encode_card (S : Finset (Fin 13)) : (mask S).bitIndices.length = S.card := by
  have hb : (mask S).bitIndices.toFinset = S.map revIndex :=
    Finset.toFinset_bitIndices_sum_two_pow _
  simpa only [List.toFinset_card_of_nodup (mask S).bitIndices_nodup, Finset.card_map]
    using congrArg Finset.card hb

private def bitSingletonCount (m : ℕ) := (m.bitIndices.toFinset.filter fun j => 6 ≤ j).card

private theorem encode_singletons {S : Finset (Fin 13)} (hS : ∀ i ∈ S, 3 ≤ i.val) :
    bitSingletonCount (mask S) = singletonCount S := by
  have hb : (mask S).bitIndices.toFinset = S.map revIndex :=
    Finset.toFinset_bitIndices_sum_two_pow _
  have hi : ∀ i : Fin 13, 3 ≤ i.val → (6 ≤ revIndex i ↔ i ∈ singletonAxes) := by
    decide +kernel
  unfold bitSingletonCount singletonCount
  rw [hb,Finset.filter_map,Finset.card_map]
  congr 1
  ext i
  simp only [Finset.mem_filter,Function.comp_apply,Finset.mem_inter]
  exact and_congr_right fun hm => hi i (hS i hm)

private theorem test_fold {α : Type} (f : α → ℕ) (xs : List α) (a i : ℕ) :
    (xs.foldl (fun t x => t ||| f x) a).testBit i = true ↔
      a.testBit i = true ∨ ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_lor, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((ha | hx) | ⟨y,hy,hb⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨x,Or.inl rfl,hx⟩
      · exact Or.inr ⟨y,Or.inr hy,hb⟩
    · rintro (ha | ⟨y,(rfl | hy),hb⟩)
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr hb)
      · exact Or.inr ⟨y,hy,hb⟩

private def orbitBits (S : Finset (Fin 13)) : ℕ :=
  (List.finRange 24).foldl (fun a r => a ||| 2^mask (S.map (axis r).toEmbedding)) 0

def coverBits {n : ℕ} (R : Fin n → Finset (Fin 13)) : ℕ :=
  (List.finRange n).foldl (fun a j => a ||| orbitBits (R j)) 0

private def valid (many : Bool) (m : ℕ) : Prop :=
  m.bitIndices.length ≤ 6 ∧ countMatches many (bitSingletonCount m)

instance (many : Bool) (m : ℕ) : Decidable (valid many m) := by
  unfold valid
  infer_instance

def targetBits (many : Bool) : ℕ :=
  (List.range 1024).foldl (fun a j => a ||| if valid many j then 2^j else 0) 0

private theorem test_orbit (S : Finset (Fin 13)) (i : ℕ) :
    (orbitBits S).testBit i = true ↔ ∃ r : Fin 24, mask (S.map (axis r).toEmbedding) = i := by
  rw [orbitBits,test_fold]
  simp only [Nat.zero_testBit,Bool.false_eq_true,false_or,List.mem_finRange,true_and,
    Nat.testBit_two_pow,decide_eq_true_eq]

structure Witness (k : ℕ) where
  face : Finset (Fin 13)
  move : Fin 24
  into : Fin k

/-- Checked orbit coverage and a closed budget for each receiving support. -/
theorem budget_of_cover {n k : ℕ} {many : Bool} (w : Fin n → Witness k) (target : Fin k → Finset (Fin 13))
    (h : coverBits (fun j => (w j).face) = targetBits many)
    (hrows : ∀ j, (w j).face.map (axis (w j).move).toEmbedding ⊆ target (w j).into)
    (closed : ∀ j S, S ⊆ target j → BudgetOn S) (S : Finset (Fin 13))
    (hfree : ∀ i ∈ S, 3 ≤ i.val) (hc : countMatches many (singletonCount S))
    (hcard : S.card ≤ 6) : BudgetOn S := by
  have hw : valid many (mask S) := by
    unfold valid
    rw [encode_card,encode_singletons hfree]
    exact ⟨hcard,hc⟩
  have hbit : (targetBits many).testBit (mask S) = true := by
    rw [targetBits,test_fold]
    right
    exact ⟨mask S,List.mem_range.mpr (encode_lt hfree),by simp [hw]⟩
  rw [← h,coverBits,test_fold] at hbit
  simp only [Nat.zero_testBit,Bool.false_eq_true,false_or,test_orbit,List.mem_finRange,true_and] at hbit
  obtain ⟨j,r,hr⟩ := hbit
  rw [← encode_injective hr]
  apply (budgetOn_map_iff r (w j).face).mpr
  apply (budgetOn_map_iff (w j).move (w j).face).mp
  exact closed _ _ (hrows j)

end OMA.MDO4.PrincipalSingletonCover
