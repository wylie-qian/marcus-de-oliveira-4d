import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib
import MDO4.PrincipalCrossedCatalogProjected14Budget
import MDO4.PrincipalCrossedDirectRestBudget
import MDO4.Section41Cases
import MDO4.TwoPrincipalProjected45

/-! The closed supports with two positive principal coordinates at their exact parent statement. -/
namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

open scoped BigOperators Matrix

/-- Section signs from the shared catalog. -/
def H1 : Prop :=
  let M4 := Matrix (Fin 4) (Fin 4) ℂ
  let Perm4 := Equiv.Perm (Fin 4)
  let U4 := unitary M4
  let blocks : Fin 13 → Finset (Fin 4) × Finset (Fin 4) := ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]
  let b (I J : Finset (Fin 4)) (s : Perm4) : ℝ := if I.image s = J then 1 else 0
  let e (s : Perm4) :=
    ((∑ i, b {i} {i} s) + b {0,1} {0,2} s + b {0,1} {1,3} s
      - b {0,2} {0,1} s - b {0,2} {2,3} s) / 2
  let o (i : Fin 13) := b (blocks i).1 (blocks i).2
  let w (V : U4) (s : Perm4) :=
    (((Equiv.Perm.sign s : ℤ) : ℂ) * (∏ r, V.val r (s r)) * (star V.val).det).re
  let exceptional (V : U4) := ∑ s, e s * w V s
  let cost (V : U4) (i : Fin 13) :=
    ∑ s : Perm4, if (blocks i).1.image s = (blocks i).2 then w V s else 0
  let support (x : Fin 13 → ℝ) := Finset.univ.filter (fun i => 0 < x i)
  let code (x : Fin 13 → ℝ) := ∑ i ∈ support x, (2 : ℕ) ^ (12-i.val)
  ∀ (V : U4) (A : M4) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 →
    0 < μ →
    (∀ i, 0 ≤ x i) →
    (∀ s, M - (∏ r, A r (s r)).re = μ * (e s + ∑ i, x i * o i s)) →
    exceptional V < 0 →
    (∃ t ∈ [7048,6948,6918,6768,6712], code x &&& t = code x) →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- Section-specific matrix and sign estimates. -/
def H2 : Prop :=
  let M4 := Matrix (Fin 4) (Fin 4) ℂ
  let Perm4 := Equiv.Perm (Fin 4)
  let U4 := unitary M4
  let blocks : Fin 13 → Finset (Fin 4) × Finset (Fin 4) := ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]
  let b (I J : Finset (Fin 4)) (s : Perm4) : ℝ := if I.image s = J then 1 else 0
  let e (s : Perm4) :=
    ((∑ i, b {i} {i} s) + b {0,1} {0,2} s + b {0,1} {1,3} s
      - b {0,2} {0,1} s - b {0,2} {2,3} s) / 2
  let o (i : Fin 13) := b (blocks i).1 (blocks i).2
  let w (V : U4) (s : Perm4) :=
    (((Equiv.Perm.sign s : ℤ) : ℂ) * (∏ r, V.val r (s r)) * (star V.val).det).re
  let exceptional (V : U4) := ∑ s, e s * w V s
  let cost (V : U4) (i : Fin 13) :=
    ∑ s : Perm4, if (blocks i).1.image s = (blocks i).2 then w V s else 0
  let support (x : Fin 13 → ℝ) := Finset.univ.filter (fun i => 0 < x i)
  let code (x : Fin 13 → ℝ) := ∑ i ∈ support x, (2 : ℕ) ^ (12-i.val)
  ∀ (V : U4) (A : M4) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 →
    0 < μ →
    (∀ i, 0 ≤ x i) →
    (∀ s, M - (∏ r, A r (s r)).re = μ * (e s + ∑ i, x i * o i s)) →
    exceptional V < 0 →
    (∃ t ∈ [6670,6190], code x &&& t = code x) →
    -exceptional V ≤ ∑ i, x i * cost V i

theorem main : H1 → H2 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro case1 case2 V A M μ x hA hμ hx hg hn hs
  let c := ∑ i ∈ Finset.univ.filter (fun i : Fin 13 => 0 < x i), (2 : ℕ) ^ (12-i.val)
  have partition : ∀ m : ℕ, m ∈ [7048,6948,6918,6768,6712,6670,6190] → m ∈ [7048,6948,6918,6768,6712] ∨ m ∈ [6670,6190] := by
    decide +kernel
  change ∃ m ∈ [7048,6948,6918,6768,6712,6670,6190], c &&& m = c at hs
  obtain ⟨m, hm, sub⟩ := hs
  rcases partition m hm with mapped | mapped
  · exact case1 V A M μ x hA hμ hx hg hn ⟨m, mapped, sub⟩
  · exact case2 V A M μ x hA hμ hx hg hn ⟨m, mapped, sub⟩

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

open scoped BigOperators Matrix

/-- The closed support needing three- and four-axis divisors. -/
def H1 : Prop :=
  let M4 := Matrix (Fin 4) (Fin 4) ℂ
  let Perm4 := Equiv.Perm (Fin 4)
  let U4 := unitary M4
  let blocks : Fin 13 → Finset (Fin 4) × Finset (Fin 4) := ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]
  let b (I J : Finset (Fin 4)) (s : Perm4) : ℝ := if I.image s = J then 1 else 0
  let e (s : Perm4) :=
    ((∑ i, b {i} {i} s) + b {0,1} {0,2} s + b {0,1} {1,3} s
      - b {0,2} {0,1} s - b {0,2} {2,3} s) / 2
  let o (i : Fin 13) := b (blocks i).1 (blocks i).2
  let w (V : U4) (s : Perm4) :=
    (((Equiv.Perm.sign s : ℤ) : ℂ) * (∏ r, V.val r (s r)) * (star V.val).det).re
  let exceptional (V : U4) := ∑ s, e s * w V s
  let cost (V : U4) (i : Fin 13) :=
    ∑ s : Perm4, if (blocks i).1.image s = (blocks i).2 then w V s else 0
  let support (x : Fin 13 → ℝ) := Finset.univ.filter (fun i => 0 < x i)
  let code (x : Fin 13 → ℝ) := ∑ i ∈ support x, (2 : ℕ) ^ (12-i.val)
  ∀ (V : U4) (A : M4) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 →
    0 < μ →
    (∀ i, 0 ≤ x i) →
    (∀ s, M - (∏ r, A r (s r)).re = μ * (e s + ∑ i, x i * o i s)) →
    exceptional V < 0 →
    (∃ t ∈ [7048], code x &&& t = code x) →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- The remaining closed supports using at most five-axis divisors. -/
def H2 : Prop :=
  let M4 := Matrix (Fin 4) (Fin 4) ℂ
  let Perm4 := Equiv.Perm (Fin 4)
  let U4 := unitary M4
  let blocks : Fin 13 → Finset (Fin 4) × Finset (Fin 4) := ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]
  let b (I J : Finset (Fin 4)) (s : Perm4) : ℝ := if I.image s = J then 1 else 0
  let e (s : Perm4) :=
    ((∑ i, b {i} {i} s) + b {0,1} {0,2} s + b {0,1} {1,3} s
      - b {0,2} {0,1} s - b {0,2} {2,3} s) / 2
  let o (i : Fin 13) := b (blocks i).1 (blocks i).2
  let w (V : U4) (s : Perm4) :=
    (((Equiv.Perm.sign s : ℤ) : ℂ) * (∏ r, V.val r (s r)) * (star V.val).det).re
  let exceptional (V : U4) := ∑ s, e s * w V s
  let cost (V : U4) (i : Fin 13) :=
    ∑ s : Perm4, if (blocks i).1.image s = (blocks i).2 then w V s else 0
  let support (x : Fin 13 → ℝ) := Finset.univ.filter (fun i => 0 < x i)
  let code (x : Fin 13 → ℝ) := ∑ i ∈ support x, (2 : ℕ) ^ (12-i.val)
  ∀ (V : U4) (A : M4) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 →
    0 < μ →
    (∀ i, 0 ≤ x i) →
    (∀ s, M - (∏ r, A r (s r)).re = μ * (e s + ∑ i, x i * o i s)) →
    exceptional V < 0 →
    (∃ t ∈ [6948,6918,6768,6712], code x &&& t = code x) →
    -exceptional V ≤ ∑ i, x i * cost V i

theorem main : H1 → H2 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro case1 case2 V A M μ x hA hμ hx hg hn hs
  let c := ∑ i ∈ Finset.univ.filter (fun i : Fin 13 => 0 < x i), (2 : ℕ) ^ (12-i.val)
  have partition : ∀ m : ℕ, m ∈ [7048,6948,6918,6768,6712] → m ∈ [7048] ∨ m ∈ [6948,6918,6768,6712] := by
    decide +kernel
  change ∃ m ∈ [7048,6948,6918,6768,6712], c &&& m = c at hs
  obtain ⟨m, hm, sub⟩ := hs
  rcases partition m hm with mapped | mapped
  · exact case1 V A M μ x hA hμ hx hg hn ⟨m, mapped, sub⟩
  · exact case2 V A M μ x hA hμ hx hg hn ⟨m, mapped, sub⟩

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators Matrix

/-- All faces of section 41 satisfy the canonical budget. -/
def H1 : Prop :=
  let blocks : Fin 13 → Finset (Fin 4) × Finset (Fin 4) := ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]
  let b (I J : Finset (Fin 4)) (s : Equiv.Perm (Fin 4)) : ℝ := if I.image s = J then 1 else 0
  let e (s : Equiv.Perm (Fin 4)) :=
    ((∑ i, b {i} {i} s) + b {0,1} {0,2} s + b {0,1} {1,3} s
      - b {0,2} {0,1} s - b {0,2} {2,3} s) / 2
  let o (i : Fin 13) := b (blocks i).1 (blocks i).2
  let w (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (s : Equiv.Perm (Fin 4)) :=
    (((Equiv.Perm.sign s : ℤ) : ℂ) * (∏ r, V.val r (s r)) * (star V.val).det).re
  let exceptional (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) := ∑ s, e s * w V s
  let cost (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (i : Fin 13) :=
    ∑ s : Equiv.Perm (Fin 4), if (blocks i).1.image s = (blocks i).2 then w V s else 0
  ∀ (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (A : Matrix (Fin 4) (Fin 4) ℂ) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 →
    0 < μ →
    (∀ i, 0 ≤ x i) →
    (∀ s, M - (∏ r, A r (s r)).re = μ * (e s + ∑ i, x i * o i s)) →
    exceptional V < 0 →
    (Finset.univ.filter (fun i => 0 < x i)) ⊆ {0,1,3,9,10,11} →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- All faces of section 45 satisfy the canonical budget. -/
def H2 : Prop :=
  let blocks : Fin 13 → Finset (Fin 4) × Finset (Fin 4) := ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]
  let b (I J : Finset (Fin 4)) (s : Equiv.Perm (Fin 4)) : ℝ := if I.image s = J then 1 else 0
  let e (s : Equiv.Perm (Fin 4)) :=
    ((∑ i, b {i} {i} s) + b {0,1} {0,2} s + b {0,1} {1,3} s
      - b {0,2} {0,1} s - b {0,2} {2,3} s) / 2
  let o (i : Fin 13) := b (blocks i).1 (blocks i).2
  let w (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (s : Equiv.Perm (Fin 4)) :=
    (((Equiv.Perm.sign s : ℤ) : ℂ) * (∏ r, V.val r (s r)) * (star V.val).det).re
  let exceptional (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) := ∑ s, e s * w V s
  let cost (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (i : Fin 13) :=
    ∑ s : Equiv.Perm (Fin 4), if (blocks i).1.image s = (blocks i).2 then w V s else 0
  ∀ (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (A : Matrix (Fin 4) (Fin 4) ℂ) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 →
    0 < μ →
    (∀ i, 0 ≤ x i) →
    (∀ s, M - (∏ r, A r (s r)).re = μ * (e s + ∑ i, x i * o i s)) →
    exceptional V < 0 →
    (Finset.univ.filter (fun i => 0 < x i)) ⊆ {0,1,7,9,10,11} →
    -exceptional V ≤ ∑ i, x i * cost V i

theorem main : H1 → H2 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro first second V A M μ x hA hμ hx hg hn hmask
  let S := Finset.univ.filter (fun i : Fin 13 => 0 < x i)
  let code (T : Finset (Fin 13)) : ℕ := ∑ i ∈ T, (2 : ℕ) ^ (12-i.val)
  let rev : Fin 13 ↪ ℕ := Fin.revPerm.toEmbedding.trans Fin.valEmbedding
  have digits (T : Finset (Fin 13)) : (code T).bitIndices.toFinset = T.map rev := by
    have sum_eq : code T = ∑ j ∈ T.map rev, (2 : ℕ) ^ j := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro j _
      simp [rev, Fin.val_rev]
    rw [sum_eq]
    exact Finset.toFinset_bitIndices_sum_two_pow _
  have bit (T : Finset (Fin 13)) (j : ℕ) : (code T).testBit j = true ↔ j ∈ T.map rev := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, digits]
  have subset (T : Finset (Fin 13)) (h : code S &&& code T = code S) : S ⊆ T := by
    intro i hi
    have hs := (bit S (rev i)).mpr (Finset.mem_map_of_mem _ hi)
    have ht := congrArg (fun m : ℕ => m.testBit (rev i)) h
    simp only [Nat.testBit_land, hs, Bool.true_and] at ht
    obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp ((bit T _).mp ht)
    exact rev.injective hji ▸ hj
  change ∃ m ∈ [6670,6190], code S &&& m = code S at hmask
  obtain ⟨m, hm, h⟩ := hmask
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · apply first V A M μ x hA hμ hx hg hn
    apply subset
    have e : code {0,1,3,9,10,11} = 6670 := by decide +kernel
    rwa [e]
  · apply second V A M μ x hA hμ hx hg hn
    apply subset
    have e : code {0,1,7,9,10,11} = 6190 := by decide +kernel
    rwa [e]

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

open scoped BigOperators Matrix

/-- The spectator coefficient vanishes. -/
def H1 : Prop :=
  let blocks : Fin 13 → Finset (Fin 4) × Finset (Fin 4) := ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]
  let b (I J : Finset (Fin 4)) (s : Equiv.Perm (Fin 4)) : ℝ := if I.image s = J then 1 else 0
  let e (s : Equiv.Perm (Fin 4)) :=
    ((∑ i, b {i} {i} s) + b {0,1} {0,2} s + b {0,1} {1,3} s
      - b {0,2} {0,1} s - b {0,2} {2,3} s) / 2
  let o (i : Fin 13) := b (blocks i).1 (blocks i).2
  let w (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (s : Equiv.Perm (Fin 4)) :=
    (((Equiv.Perm.sign s : ℤ) : ℂ) * (∏ r, V.val r (s r)) * (star V.val).det).re
  let exceptional (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) := ∑ s, e s * w V s
  let cost (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (i : Fin 13) :=
    ∑ s : Equiv.Perm (Fin 4), if (blocks i).1.image s = (blocks i).2 then w V s else 0
  ∀ (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (A : Matrix (Fin 4) (Fin 4) ℂ) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 →
    0 < μ →
    (∀ i, 0 ≤ x i) →
    (∀ s, M - (∏ r, A r (s r)).re = μ * (e s + ∑ i, x i * o i s)) →
    exceptional V < 0 →
    (Finset.univ.filter (fun i : Fin 13 => 0 < x i)) ⊆ {0,1,3,9,10,11} →
    x 11 = 0 →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- The spectator is positive and the mixed coefficient is at or below the cap. -/
def H2 : Prop :=
  let blocks : Fin 13 → Finset (Fin 4) × Finset (Fin 4) := ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]
  let b (I J : Finset (Fin 4)) (s : Equiv.Perm (Fin 4)) : ℝ := if I.image s = J then 1 else 0
  let e (s : Equiv.Perm (Fin 4)) :=
    ((∑ i, b {i} {i} s) + b {0,1} {0,2} s + b {0,1} {1,3} s
      - b {0,2} {0,1} s - b {0,2} {2,3} s) / 2
  let o (i : Fin 13) := b (blocks i).1 (blocks i).2
  let w (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (s : Equiv.Perm (Fin 4)) :=
    (((Equiv.Perm.sign s : ℤ) : ℂ) * (∏ r, V.val r (s r)) * (star V.val).det).re
  let exceptional (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) := ∑ s, e s * w V s
  let cost (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (i : Fin 13) :=
    ∑ s : Equiv.Perm (Fin 4), if (blocks i).1.image s = (blocks i).2 then w V s else 0
  ∀ (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (A : Matrix (Fin 4) (Fin 4) ℂ) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 →
    0 < μ →
    (∀ i, 0 ≤ x i) →
    (∀ s, M - (∏ r, A r (s r)).re = μ * (e s + ∑ i, x i * o i s)) →
    exceptional V < 0 →
    (Finset.univ.filter (fun i : Fin 13 => 0 < x i)) ⊆ {0,1,3,9,10,11} →
    0 < x 11 →
    x 1*x 3 ≤ 1-x 0*x 1 →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- The spectator is positive and the mixed coefficient is above the cap. -/
def H3 : Prop :=
  let blocks : Fin 13 → Finset (Fin 4) × Finset (Fin 4) := ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]
  let b (I J : Finset (Fin 4)) (s : Equiv.Perm (Fin 4)) : ℝ := if I.image s = J then 1 else 0
  let e (s : Equiv.Perm (Fin 4)) :=
    ((∑ i, b {i} {i} s) + b {0,1} {0,2} s + b {0,1} {1,3} s
      - b {0,2} {0,1} s - b {0,2} {2,3} s) / 2
  let o (i : Fin 13) := b (blocks i).1 (blocks i).2
  let w (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (s : Equiv.Perm (Fin 4)) :=
    (((Equiv.Perm.sign s : ℤ) : ℂ) * (∏ r, V.val r (s r)) * (star V.val).det).re
  let exceptional (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) := ∑ s, e s * w V s
  let cost (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (i : Fin 13) :=
    ∑ s : Equiv.Perm (Fin 4), if (blocks i).1.image s = (blocks i).2 then w V s else 0
  ∀ (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (A : Matrix (Fin 4) (Fin 4) ℂ) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 →
    0 < μ →
    (∀ i, 0 ≤ x i) →
    (∀ s, M - (∏ r, A r (s r)).re = μ * (e s + ∑ i, x i * o i s)) →
    exceptional V < 0 →
    (Finset.univ.filter (fun i : Fin 13 => 0 < x i)) ⊆ {0,1,3,9,10,11} →
    0 < x 11 →
    1-x 0*x 1 < x 1*x 3 →
    -exceptional V ≤ ∑ i, x i * cost V i

theorem main : H1 → H2 → H3 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro zero low high V A M μ x hA hμ hx hg hn hs
  rcases (hx 11).eq_or_lt with hz | hp
  · exact zero V A M μ x hA hμ hx hg hn hs hz.symm
  · rcases le_or_gt (x 1*x 3) (1-x 0*x 1) with hl | hh
    · exact low V A M μ x hA hμ hx hg hn hs hp hl
    · exact high V A M μ x hA hμ hx hg hn hs hp hh

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

theorem OMA.MDO4.ClosedTwoChildren.catalog : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.main
    OMA.MDO4.PrincipalCrossedCatalogProjected14Budget.budget
    OMA.MDO4.PrincipalCrossedDirectRestBudget.budget

theorem OMA.MDO4.ClosedTwoChildren.pair : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 :=
  OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.main
    (OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.main OMA.MDO4.Section41Cases.zero_case
      OMA.MDO4.Section41Cases.low_case OMA.MDO4.Section41Cases.high_case)
    OMA.MDO4.TwoPrincipalProjected45.closed

theorem OMA.MDO4.TwoPrincipalClosedRegistry.parent : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 :=
  OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.main
    OMA.MDO4.ClosedTwoChildren.catalog
    OMA.MDO4.ClosedTwoChildren.pair

#check OMA.MDO4.TwoPrincipalClosedRegistry.parent
#print axioms OMA.MDO4.TwoPrincipalClosedRegistry.parent
