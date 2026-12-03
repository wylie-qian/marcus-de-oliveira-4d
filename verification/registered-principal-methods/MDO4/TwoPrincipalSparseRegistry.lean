import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib
import MDO4.TwoPrincipalDisjointSections
import MDO4.SparseCatalogBudgets
import MDO4.SparseSectionSplitClaims

/-! The sparse supports with two positive principal coordinates at their exact parent statement. -/
namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1

open scoped BigOperators Matrix

/-- Signed sections on the positive orthant. -/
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
    code x ∈ [6915,6732] →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- Section signs from the shared catalog. -/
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
    code x ∈ [7072,7056,7044,6960,6946,6945,6744,6730,6729] →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- Section-specific matrix and sign estimates. -/
def H3 : Prop :=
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
    code x ∈ [6952,6924,6922,6760] →
    -exceptional V ≤ ∑ i, x i * cost V i

theorem main : H1 → H2 → H3 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro case1 case2 case3 V A M μ x hA hμ hx hg hn hs
  let c := ∑ i ∈ Finset.univ.filter (fun i : Fin 13 => 0 < x i), (2 : ℕ) ^ (12-i.val)
  have partition : ∀ m : ℕ, m ∈ [7072,7056,7044,6960,6952,6946,6945,6924,6922,6915,6760,6744,6732,6730,6729] → m ∈ [6915,6732] ∨ m ∈ [7072,7056,7044,6960,6946,6945,6744,6730,6729] ∨ m ∈ [6952,6924,6922,6760] := by
    decide +kernel
  change c ∈ [7072,7056,7044,6960,6952,6946,6945,6924,6922,6915,6760,6744,6732,6730,6729] at hs
  rcases partition c hs with mapped | mapped | mapped
  · exact case1 V A M μ x hA hμ hx hg hn mapped
  · exact case2 V A M μ x hA hμ hx hg hn mapped
  · exact case3 V A M μ x hA hμ hx hg hn mapped

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

open scoped BigOperators Matrix

/-- The exact positive supports of sections 12, 16. -/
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
  let code (x : Fin 13 → ℝ) := ∑ i ∈ (Finset.univ.filter (fun i : Fin 13 => 0 < x i)), (2 : ℕ)^(12-i.val)
  ∀ (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (A : Matrix (Fin 4) (Fin 4) ℂ) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 →
    0 < μ →
    (∀ i, 0 ≤ x i) →
    (∀ s, M - (∏ r, A r (s r)).re = μ * (e s + ∑ i, x i * o i s)) →
    exceptional V < 0 →
    code x ∈ [7072,6960] →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- The exact positive supports of sections 13, 15, 27. -/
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
  let code (x : Fin 13 → ℝ) := ∑ i ∈ (Finset.univ.filter (fun i : Fin 13 => 0 < x i)), (2 : ℕ)^(12-i.val)
  ∀ (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (A : Matrix (Fin 4) (Fin 4) ℂ) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 →
    0 < μ →
    (∀ i, 0 ≤ x i) →
    (∀ s, M - (∏ r, A r (s r)).re = μ * (e s + ∑ i, x i * o i s)) →
    exceptional V < 0 →
    code x ∈ [7056,7044,6744] →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- The exact positive supports of sections 19, 20. -/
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
  let code (x : Fin 13 → ℝ) := ∑ i ∈ (Finset.univ.filter (fun i : Fin 13 => 0 < x i)), (2 : ℕ)^(12-i.val)
  ∀ (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (A : Matrix (Fin 4) (Fin 4) ℂ) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 →
    0 < μ →
    (∀ i, 0 ≤ x i) →
    (∀ s, M - (∏ r, A r (s r)).re = μ * (e s + ∑ i, x i * o i s)) →
    exceptional V < 0 →
    code x ∈ [6946,6945] →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- The exact positive supports of sections 29, 30. -/
def H4 : Prop :=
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
  let code (x : Fin 13 → ℝ) := ∑ i ∈ (Finset.univ.filter (fun i : Fin 13 => 0 < x i)), (2 : ℕ)^(12-i.val)
  ∀ (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (A : Matrix (Fin 4) (Fin 4) ℂ) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 →
    0 < μ →
    (∀ i, 0 ≤ x i) →
    (∀ s, M - (∏ r, A r (s r)).re = μ * (e s + ∑ i, x i * o i s)) →
    exceptional V < 0 →
    code x ∈ [6730,6729] →
    -exceptional V ≤ ∑ i, x i * cost V i

theorem main : H1 → H2 → H3 → H4 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro g1 g2 g3 g4 V A M μ x hA hμ hx hg hn hs
  let n : ℕ := ∑ i ∈ (Finset.univ.filter (fun i : Fin 13 => 0 < x i)), (2 : ℕ)^(12-i.val)
  change n ∈ [7072,7056,7044,6960,6946,6945,6744,6730,6729] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h | h | h | h | h | h
  · apply g1 V A M μ x hA hμ hx hg hn
    show n ∈ [7072,6960]
    rw [h]
    decide +kernel
  · apply g2 V A M μ x hA hμ hx hg hn
    show n ∈ [7056,7044,6744]
    rw [h]
    decide +kernel
  · apply g2 V A M μ x hA hμ hx hg hn
    show n ∈ [7056,7044,6744]
    rw [h]
    decide +kernel
  · apply g1 V A M μ x hA hμ hx hg hn
    show n ∈ [7072,6960]
    rw [h]
    decide +kernel
  · apply g3 V A M μ x hA hμ hx hg hn
    show n ∈ [6946,6945]
    rw [h]
    decide +kernel
  · apply g3 V A M μ x hA hμ hx hg hn
    show n ∈ [6946,6945]
    rw [h]
    decide +kernel
  · apply g2 V A M μ x hA hμ hx hg hn
    show n ∈ [7056,7044,6744]
    rw [h]
    decide +kernel
  · apply g4 V A M μ x hA hμ hx hg hn
    show n ∈ [6730,6729]
    rw [h]
    decide +kernel
  · apply g4 V A M μ x hA hμ hx hg hn
    show n ∈ [6730,6729]
    rw [h]
    decide +kernel

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1

open scoped BigOperators Matrix

private def supportCode (S : Finset (Fin 13)) : ℕ := ∑ i ∈ S, (2 : ℕ)^(12-i.val)

private def revIndex : Fin 13 ↪ ℕ := Fin.revPerm.toEmbedding.trans Fin.valEmbedding

private theorem code_eq_sum (S : Finset (Fin 13)) :
    supportCode S = ∑ i ∈ S.map revIndex, (2 : ℕ)^i := by
  rw [supportCode, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  simp [revIndex, Fin.val_rev]

private theorem code_injective : Function.Injective supportCode := by
  intro S T h
  apply Finset.map_injective revIndex
  apply Finset.geomSum_injective (by decide : 2 ≤ 2)
  simpa only [← code_eq_sum] using h

/-- The exact positive support of six-axis section 17. -/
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
    (Finset.univ.filter (fun i : Fin 13 => 0 < x i)) = {0,1,3,4,7,9} →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- The exact positive support of six-axis section 21. -/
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
    (Finset.univ.filter (fun i : Fin 13 => 0 < x i)) = {0,1,3,4,9,10} →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- The exact positive support of six-axis section 22. -/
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
    (Finset.univ.filter (fun i : Fin 13 => 0 < x i)) = {0,1,3,4,9,11} →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- The exact positive support of six-axis section 26. -/
def H4 : Prop :=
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
    (Finset.univ.filter (fun i : Fin 13 => 0 < x i)) = {0,1,3,6,7,9} →
    -exceptional V ≤ ∑ i, x i * cost V i

theorem main : H1 → H2 → H3 → H4 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro row17 row21 row22 row26 V A M μ x hA hμ hx hg hn hs
  change supportCode (Finset.univ.filter (fun i : Fin 13 => 0 < x i)) ∈
    [6952,6924,6922,6760] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h
  · have he : (Finset.univ.filter (fun i : Fin 13 => 0 < x i)) = {0,1,3,4,7,9} :=
      code_injective (h.trans (by decide +kernel))
    exact row17 V A M μ x hA hμ hx hg hn he
  · have he : (Finset.univ.filter (fun i : Fin 13 => 0 < x i)) = {0,1,3,4,9,10} :=
      code_injective (h.trans (by decide +kernel))
    exact row21 V A M μ x hA hμ hx hg hn he
  · have he : (Finset.univ.filter (fun i : Fin 13 => 0 < x i)) = {0,1,3,4,9,11} :=
      code_injective (h.trans (by decide +kernel))
    exact row22 V A M μ x hA hμ hx hg hn he
  · have he : (Finset.univ.filter (fun i : Fin 13 => 0 < x i)) = {0,1,3,6,7,9} :=
      code_injective (h.trans (by decide +kernel))
    exact row26 V A M μ x hA hμ hx hg hn he

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1

open scoped BigOperators Matrix

def H1 : Prop :=
  let M4 := Matrix (Fin 4) (Fin 4) ℂ
  let P := Equiv.Perm (Fin 4)
  let blocks : Fin 13 → Finset (Fin 4) × Finset (Fin 4) := ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]
  let b (I J : Finset (Fin 4)) (s : P) : ℝ := if I.image s = J then 1 else 0
  let e (s : P) :=
    ((∑ i, b {i} {i} s) + b {0,1} {0,2} s + b {0,1} {1,3} s
      - b {0,2} {0,1} s - b {0,2} {2,3} s) / 2
  let o (i : Fin 13) := b (blocks i).1 (blocks i).2
  let ks := (0x4020100024361b00125b6db0000000000000c06030006c7e3f0036fff6d000000000000180c02000d824360024b6db600000000000004020100024361b00125b7ff00004020100864360b04b2ff77b24b6db6000000c0603018fc363d0ddecb77b6ddb5b7ff0000000000000000000000000000000000000080402010486c361b24b6fffff24b6fffff0184c26110daff3fbb6ddfdb7ff24b6fffff:ℕ).bitIndices
  let Q (y : Fin 6 → ℝ) := ∑ i : Fin 419,
    let k := ks[i.val]!
    let c : ℕ := (0x21211202021212122110212211225261426161470470441441425142441550441425142242542525774545454455745445544212111010111121211001121210121245442572748545552494822524957242454445445574544554424152424425418172a2252615154442b2a57d7b2426766241524261926669966454575454466456595c797c5556476569f7c4765ff4bc4545974764545679564765b947645457545424416526441516422921c457925c44465562417262615f25c66dfac4545974764545679564765b9476454575454 >>> (4*i.val))%16
    (if c=0 then -4 else (c:ℤ)-3) • y 0^(k/432%3)*y 1^(k/144%3)*y 2^(k/36%4)*y 3^(k/9%4)*y 4^(k/3%3)*y 5^(k%3)
  ∀ (A : M4) (M μ : ℝ) (y : Fin 6 → ℝ), A.rank ≤ 2 → 0 < μ → (∀ i, 0 ≤ y i) →
    (∀ s, M-(∏ r, A r (s r)).re = μ*(e s+∑ i, y i*o ((![0,1,3,4,7,9] : Fin 6 → Fin 13) i) s)) → Q y = 0

def H2 : Prop :=
  let M4 := Matrix (Fin 4) (Fin 4) ℂ
  let P := Equiv.Perm (Fin 4)
  let blocks : Fin 13 → Finset (Fin 4) × Finset (Fin 4) := ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]
  let b (I J : Finset (Fin 4)) (s : P) : ℝ := if I.image s = J then 1 else 0
  let e (s : P) :=
    ((∑ i, b {i} {i} s) + b {0,1} {0,2} s + b {0,1} {1,3} s
      - b {0,2} {0,1} s - b {0,2} {2,3} s) / 2
  let w (V : unitary M4) (s : P) :=
    (((Equiv.Perm.sign s : ℤ) : ℂ) * (∏ r, V.val r (s r)) * (star V.val).det).re
  let exceptional (V : unitary M4) := ∑ s, e s * w V s
  let cost (V : unitary M4) (i : Fin 13) :=
    ∑ s : P, if (blocks i).1.image s = (blocks i).2 then w V s else 0
  let ks := (0x4020100024361b00125b6db0000000000000c06030006c7e3f0036fff6d000000000000180c02000d824360024b6db600000000000004020100024361b00125b7ff00004020100864360b04b2ff77b24b6db6000000c0603018fc363d0ddecb77b6ddb5b7ff0000000000000000000000000000000000000080402010486c361b24b6fffff24b6fffff0184c26110daff3fbb6ddfdb7ff24b6fffff:ℕ).bitIndices
  let Q (y : Fin 6 → ℝ) := ∑ i : Fin 419,
    let k := ks[i.val]!
    let c : ℕ := (0x21211202021212122110212211225261426161470470441441425142441550441425142242542525774545454455745445544212111010111121211001121210121245442572748545552494822524957242454445445574544554424152424425418172a2252615154442b2a57d7b2426766241524261926669966454575454466456595c797c5556476569f7c4765ff4bc4545974764545679564765b947645457545424416526441516422921c457925c44465562417262615f25c66dfac4545974764545679564765b9476454575454 >>> (4*i.val))%16
    (if c=0 then -4 else (c:ℤ)-3) • y 0^(k/432%3)*y 1^(k/144%3)*y 2^(k/36%4)*y 3^(k/9%4)*y 4^(k/3%3)*y 5^(k%3)
  ∀ (V : unitary M4) (y : Fin 6 → ℝ), (∀ i, 0 < y i) →
    (∑ i, y i*cost V ((![0,1,3,4,7,9] : Fin 6 → Fin 13) i)) < -exceptional V → 0 < Q y

theorem main : H1 → H2 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro zero pos V A M μ x hA hμ hx hg hn hs
  let E : Fin 6 ↪ Fin 13 := ⟨(![0,1,3,4,7,9] : Fin 6 → Fin 13), by decide +kernel⟩
  let y : Fin 6 → ℝ := x ∘ E
  have he : Finset.univ.map E = ({0,1,3,4,7,9} : Finset (Fin 13)) := by decide +kernel
  have hS := hs.trans he.symm
  have hy (i : Fin 6) : 0 < y i := by
    have hm : E i ∈ Finset.univ.filter (fun t : Fin 13 => 0 < x t) :=
      hS.symm ▸ Finset.mem_map_of_mem E (Finset.mem_univ i)
    exact (Finset.mem_filter.mp hm).2
  have hsum (f : Fin 13 → ℝ) : (∑ i, x i*f i) = ∑ i, y i*f (E i) := by
    calc
      _ = ∑ i ∈ Finset.univ.map E, x i*f i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hn' : ¬ 0 < x i := by
          intro h
          apply hi
          rw [← hS]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
        rw [le_antisymm (le_of_not_gt hn') (hx i), zero_mul]
      _ = _ := Finset.sum_map _ _ _
  apply le_of_not_gt
  intro fail
  have hz := zero A M μ y hA hμ (fun i => (hy i).le) (by
    intro s
    have h := hg s
    rw [hsum] at h
    exact h)
  have hp := pos V y hy (by
    rw [hsum] at fail
    exact fail)
  exact (not_lt_of_ge hz.le) hp

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1

open scoped BigOperators Matrix

def H1 : Prop :=
  let M4 := Matrix (Fin 4) (Fin 4) ℂ
  let P := Equiv.Perm (Fin 4)
  let blocks : Fin 13 → Finset (Fin 4) × Finset (Fin 4) := ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]
  let b (I J : Finset (Fin 4)) (s : P) : ℝ := if I.image s = J then 1 else 0
  let e (s : P) :=
    ((∑ i, b {i} {i} s) + b {0,1} {0,2} s + b {0,1} {1,3} s
      - b {0,2} {0,1} s - b {0,2} {2,3} s) / 2
  let o (i : Fin 13) := b (blocks i).1 (blocks i).2
  let ks := (0x104100134d00136d0000000073cf00ffff00fff300000001efae03e3be02efbe0000000030c30033cf0033ff0030c30c33cf0cf3cf0cf3c000f3cf3ff3f33cf3cf3f33ff0000000000000000000000000c30c30cf3cf0cffff0cffff3cf3c33fffcf3ff3ff0cffff:ℕ).bitIndices
  let Q (y : Fin 6 → ℝ) := ∑ i : Fin 363,
    let k := ks[i.val]!
    let c : ℕ := (0x2121420421242144225422651244226512417702424512442242451244222444215542444215507724155424424155142442211221111001111221111221122445544447744884455554488557744444444554444224411552244224444118822aa2266115522aa77bb6666224422666666445544446666446655cc77cc55666677cc44bbcc4477664455664477664455442244116622664411662211cc2255cc556622662255ccaacc447766445566447766445544 >>> (4*i.val))%16
    (if c=0 then -4 else (c:ℤ)-3) • y 0^(k/288%3)*y 1^(k/96%3)*y 2^(k/24%4)*y 3^(k/6%4)*y 4^(k/2%3)*y 5^(k%2)
  ∀ (A : M4) (M μ : ℝ) (y : Fin 6 → ℝ), A.rank ≤ 2 → 0 < μ → (∀ i, 0 ≤ y i) →
    (∀ s, M-(∏ r, A r (s r)).re = μ*(e s+∑ i, y i*o ((![0,1,3,4,9,10] : Fin 6 → Fin 13) i) s)) → Q y = 0

def H2 : Prop :=
  let M4 := Matrix (Fin 4) (Fin 4) ℂ
  let P := Equiv.Perm (Fin 4)
  let blocks : Fin 13 → Finset (Fin 4) × Finset (Fin 4) := ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]
  let b (I J : Finset (Fin 4)) (s : P) : ℝ := if I.image s = J then 1 else 0
  let e (s : P) :=
    ((∑ i, b {i} {i} s) + b {0,1} {0,2} s + b {0,1} {1,3} s
      - b {0,2} {0,1} s - b {0,2} {2,3} s) / 2
  let w (V : unitary M4) (s : P) :=
    (((Equiv.Perm.sign s : ℤ) : ℂ) * (∏ r, V.val r (s r)) * (star V.val).det).re
  let exceptional (V : unitary M4) := ∑ s, e s * w V s
  let cost (V : unitary M4) (i : Fin 13) :=
    ∑ s : P, if (blocks i).1.image s = (blocks i).2 then w V s else 0
  let ks := (0x104100134d00136d0000000073cf00ffff00fff300000001efae03e3be02efbe0000000030c30033cf0033ff0030c30c33cf0cf3cf0cf3c000f3cf3ff3f33cf3cf3f33ff0000000000000000000000000c30c30cf3cf0cffff0cffff3cf3c33fffcf3ff3ff0cffff:ℕ).bitIndices
  let Q (y : Fin 6 → ℝ) := ∑ i : Fin 363,
    let k := ks[i.val]!
    let c : ℕ := (0x2121420421242144225422651244226512417702424512442242451244222444215542444215507724155424424155142442211221111001111221111221122445544447744884455554488557744444444554444224411552244224444118822aa2266115522aa77bb6666224422666666445544446666446655cc77cc55666677cc44bbcc4477664455664477664455442244116622664411662211cc2255cc556622662255ccaacc447766445566447766445544 >>> (4*i.val))%16
    (if c=0 then -4 else (c:ℤ)-3) • y 0^(k/288%3)*y 1^(k/96%3)*y 2^(k/24%4)*y 3^(k/6%4)*y 4^(k/2%3)*y 5^(k%2)
  ∀ (V : unitary M4) (y : Fin 6 → ℝ), (∀ i, 0 < y i) →
    (∑ i, y i*cost V ((![0,1,3,4,9,10] : Fin 6 → Fin 13) i)) < -exceptional V → 0 < Q y

theorem main : H1 → H2 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro zero pos V A M μ x hA hμ hx hg hn hs
  let E : Fin 6 ↪ Fin 13 := ⟨(![0,1,3,4,9,10] : Fin 6 → Fin 13), by decide +kernel⟩
  let y : Fin 6 → ℝ := x ∘ E
  have he : Finset.univ.map E = ({0,1,3,4,9,10} : Finset (Fin 13)) := by decide +kernel
  have hS := hs.trans he.symm
  have hy (i : Fin 6) : 0 < y i := by
    have hm : E i ∈ Finset.univ.filter (fun t : Fin 13 => 0 < x t) :=
      hS.symm ▸ Finset.mem_map_of_mem E (Finset.mem_univ i)
    exact (Finset.mem_filter.mp hm).2
  have hsum (f : Fin 13 → ℝ) : (∑ i, x i*f i) = ∑ i, y i*f (E i) := by
    calc
      _ = ∑ i ∈ Finset.univ.map E, x i*f i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hn' : ¬ 0 < x i := by
          intro h
          apply hi
          rw [← hS]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
        rw [le_antisymm (le_of_not_gt hn') (hx i), zero_mul]
      _ = _ := Finset.sum_map _ _ _
  apply le_of_not_gt
  intro fail
  have hz := zero A M μ y hA hμ (fun i => (hy i).le) (by
    intro s
    have h := hg s
    rw [hsum] at h
    exact h)
  have hp := pos V y hy (by
    rw [hsum] at fail
    exact fail)
  exact (not_lt_of_ge hz.le) hp

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1

open scoped BigOperators Matrix

def H1 : Prop :=
  let M4 := Matrix (Fin 4) (Fin 4) ℂ
  let P := Equiv.Perm (Fin 4)
  let blocks : Fin 13 → Finset (Fin 4) × Finset (Fin 4) := ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]
  let b (I J : Finset (Fin 4)) (s : P) : ℝ := if I.image s = J then 1 else 0
  let e (s : P) :=
    ((∑ i, b {i} {i} s) + b {0,1} {0,2} s + b {0,1} {1,3} s
      - b {0,2} {0,1} s - b {0,2} {2,3} s) / 2
  let o (i : Fin 13) := b (blocks i).1 (blocks i).2
  let ks := (0x402010000c160b0000c361b0000000000002412090006cb64b0007ddef70000000000012090080036030d8000e3f1f80000000000000c06030001c1e0f000147afd0000402010084c360b018ec760b0387f5fb000024120904b6c36d30de7c3f9f1ff1c7fff000000000000080402000186c36000186db60080c06030183c7e3d0387eff7b038ffffff0486432110dbeef7bb1ff7c7fff038ffffff:ℕ).bitIndices
  let Q (y : Fin 6 → ℝ) := ∑ i : Fin 431,
    let k := ks[i.val]!
    let c : ℕ := (0x21221210221222211222252614256114570044114421244241014422212242542255774455454454575454454425142441155014414242151224214245441471458445551148811577444454445752224454222224152424442158127a22256115544224ba775db22664762124542126966966964545754544544545574545445555445544426162456527c22715c22526476775ec242ab4dc24267664545756964547b769645457545424416526441156224219c425759c4446556212476212556fc6da6fc4545974764545756964547b7696454575454 >>> (4*i.val))%16
    (if c=0 then -4 else (c:ℤ)-3) • y 0^(k/432%3)*y 1^(k/144%3)*y 2^(k/36%4)*y 3^(k/9%4)*y 4^(k/3%3)*y 5^(k%3)
  ∀ (A : M4) (M μ : ℝ) (y : Fin 6 → ℝ), A.rank ≤ 2 → 0 < μ → (∀ i, 0 ≤ y i) →
    (∀ s, M-(∏ r, A r (s r)).re = μ*(e s+∑ i, y i*o ((![0,1,3,4,9,11] : Fin 6 → Fin 13) i) s)) → Q y = 0

def H2 : Prop :=
  let M4 := Matrix (Fin 4) (Fin 4) ℂ
  let P := Equiv.Perm (Fin 4)
  let blocks : Fin 13 → Finset (Fin 4) × Finset (Fin 4) := ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]
  let b (I J : Finset (Fin 4)) (s : P) : ℝ := if I.image s = J then 1 else 0
  let e (s : P) :=
    ((∑ i, b {i} {i} s) + b {0,1} {0,2} s + b {0,1} {1,3} s
      - b {0,2} {0,1} s - b {0,2} {2,3} s) / 2
  let w (V : unitary M4) (s : P) :=
    (((Equiv.Perm.sign s : ℤ) : ℂ) * (∏ r, V.val r (s r)) * (star V.val).det).re
  let exceptional (V : unitary M4) := ∑ s, e s * w V s
  let cost (V : unitary M4) (i : Fin 13) :=
    ∑ s : P, if (blocks i).1.image s = (blocks i).2 then w V s else 0
  let ks := (0x402010000c160b0000c361b0000000000002412090006cb64b0007ddef70000000000012090080036030d8000e3f1f80000000000000c06030001c1e0f000147afd0000402010084c360b018ec760b0387f5fb000024120904b6c36d30de7c3f9f1ff1c7fff000000000000080402000186c36000186db60080c06030183c7e3d0387eff7b038ffffff0486432110dbeef7bb1ff7c7fff038ffffff:ℕ).bitIndices
  let Q (y : Fin 6 → ℝ) := ∑ i : Fin 431,
    let k := ks[i.val]!
    let c : ℕ := (0x21221210221222211222252614256114570044114421244241014422212242542255774455454454575454454425142441155014414242151224214245441471458445551148811577444454445752224454222224152424442158127a22256115544224ba775db22664762124542126966966964545754544544545574545445555445544426162456527c22715c22526476775ec242ab4dc24267664545756964547b769645457545424416526441156224219c425759c4446556212476212556fc6da6fc4545974764545756964547b7696454575454 >>> (4*i.val))%16
    (if c=0 then -4 else (c:ℤ)-3) • y 0^(k/432%3)*y 1^(k/144%3)*y 2^(k/36%4)*y 3^(k/9%4)*y 4^(k/3%3)*y 5^(k%3)
  ∀ (V : unitary M4) (y : Fin 6 → ℝ), (∀ i, 0 < y i) →
    (∑ i, y i*cost V ((![0,1,3,4,9,11] : Fin 6 → Fin 13) i)) < -exceptional V → 0 < Q y

theorem main : H1 → H2 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro zero pos V A M μ x hA hμ hx hg hn hs
  let E : Fin 6 ↪ Fin 13 := ⟨(![0,1,3,4,9,11] : Fin 6 → Fin 13), by decide +kernel⟩
  let y : Fin 6 → ℝ := x ∘ E
  have he : Finset.univ.map E = ({0,1,3,4,9,11} : Finset (Fin 13)) := by decide +kernel
  have hS := hs.trans he.symm
  have hy (i : Fin 6) : 0 < y i := by
    have hm : E i ∈ Finset.univ.filter (fun t : Fin 13 => 0 < x t) :=
      hS.symm ▸ Finset.mem_map_of_mem E (Finset.mem_univ i)
    exact (Finset.mem_filter.mp hm).2
  have hsum (f : Fin 13 → ℝ) : (∑ i, x i*f i) = ∑ i, y i*f (E i) := by
    calc
      _ = ∑ i ∈ Finset.univ.map E, x i*f i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hn' : ¬ 0 < x i := by
          intro h
          apply hi
          rw [← hS]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
        rw [le_antisymm (le_of_not_gt hn') (hx i), zero_mul]
      _ = _ := Finset.sum_map _ _ _
  apply le_of_not_gt
  intro fail
  have hz := zero A M μ y hA hμ (fun i => (hy i).le) (by
    intro s
    have h := hg s
    rw [hsum] at h
    exact h)
  have hp := pos V y hy (by
    rw [hsum] at fail
    exact fail)
  exact (not_lt_of_ge hz.le) hp

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1

theorem OMA.MDO4.SparseCatalogTyped.parent : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 :=
  OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.main
    OMA.MDO4.SparseCatalogBudgets.batch1
    OMA.MDO4.SparseCatalogBudgets.batch2
    OMA.MDO4.SparseCatalogBudgets.batch3
    OMA.MDO4.SparseCatalogBudgets.batch4

namespace OMA.MDO4.SparseSectionSplitTyped

theorem spectral17 : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := SparseSectionSplitClaims.spectral17
theorem sign17 : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := SparseSectionSplitClaims.sign17
theorem spectral21 : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := SparseSectionSplitClaims.spectral21
theorem sign21 : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := SparseSectionSplitClaims.sign21
theorem spectral22 : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := SparseSectionSplitClaims.spectral22
theorem sign22 : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := SparseSectionSplitClaims.sign22

theorem parent : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 :=
  OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.main
    (OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.main spectral17 sign17)
    (OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.main spectral21 sign21)
    (OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.main spectral22 sign22)
    SparseSpecialSections.row26

end OMA.MDO4.SparseSectionSplitTyped

theorem OMA.MDO4.TwoPrincipalSparseRegistry.parent : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 :=
  OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.main
    OMA.MDO4.TwoPrincipalDisjointSections.budget
    OMA.MDO4.SparseCatalogTyped.parent
    OMA.MDO4.SparseSectionSplitTyped.parent

#check OMA.MDO4.TwoPrincipalSparseRegistry.parent
#print axioms OMA.MDO4.TwoPrincipalSparseRegistry.parent
