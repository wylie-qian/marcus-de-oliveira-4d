import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Group the support budgets by their matching or section sign certificates. -/
namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators Matrix

/-- Matching rectangles and paired spectral exclusions. -/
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
    (∃ t ∈ [5040,4914,4659], code x &&& t = code x) →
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
    (∃ t ∈ [4792,4778,4777,4668,4665,4654], code x &&& t = code x) →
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
    (∃ t ∈ [5064,5004,4908], code x &&& t = code x) →
    -exceptional V ≤ ∑ i, x i * cost V i

theorem main : H1 → H2 → H3 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro case1 case2 case3 V A M μ x hA hμ hx hg hn hs
  let c := ∑ i ∈ Finset.univ.filter (fun i : Fin 13 => 0 < x i), (2 : ℕ) ^ (12-i.val)
  have partition : ∀ m : ℕ, m ∈ [5064,5040,5004,4914,4908,4792,4778,4777,4668,4665,4659,4654] → m ∈ [5040,4914,4659] ∨ m ∈ [4792,4778,4777,4668,4665,4654] ∨ m ∈ [5064,5004,4908] := by
    decide +kernel
  change ∃ m ∈ [5064,5040,5004,4914,4908,4792,4778,4777,4668,4665,4659,4654], c &&& m = c at hs
  obtain ⟨m, hm, sub⟩ := hs
  rcases partition m hm with mapped | mapped | mapped
  · exact case1 V A M μ x hA hμ hx hg hn ⟨m, mapped, sub⟩
  · exact case2 V A M μ x hA hμ hx hg hn ⟨m, mapped, sub⟩
  · exact case3 V A M μ x hA hμ hx hg hn ⟨m, mapped, sub⟩

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
