import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

/-! The two crossed directions and the optional diagonal singleton put the support
in a closed face of sections 4 or 7, or on the full support of section 5 or 6. -/
namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1

open scoped BigOperators Matrix

/-- Normalize a strict failure to one of the four section conditions. -/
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
  let support (x : Fin 13 → ℝ) := Finset.univ.filter (fun i : Fin 13 => 0 < x i)
  let Bad (x : Fin 13 → ℝ) : Prop :=
    ∃ (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (A : Matrix (Fin 4) (Fin 4) ℂ) (M μ : ℝ),
      A.rank ≤ 2 ∧
      0 < μ ∧
      (∀ i, 0 ≤ x i) ∧
      (∀ s, M - (∏ r, A r (s r)).re = μ * (e s + ∑ i, x i * o i s)) ∧
      exceptional V < 0 ∧
      (∑ i, x i * cost V i) < -exceptional V
  ∀ x : Fin 13 → ℝ, (support x).card ≤ 6 →
    (Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)).card = 3 →
    ((support x) ∩ {7,8,9,10,11,12}).card = 2 →
    Bad x → ∃ y, Bad y ∧ (support y ⊆ {0,1,2,3,7,8} ∨ support y ⊆ {0,1,2,3,8,10} ∨ support y = {0,1,2,3,7,9} ∨ support y = {0,1,2,3,7,10})

/-- Closed faces of sections 4 and 7. -/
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
    ((Finset.univ.filter (fun i : Fin 13 => 0 < x i)) ⊆ {0,1,2,3,7,8} ∨ (Finset.univ.filter (fun i : Fin 13 => 0 < x i)) ⊆ {0,1,2,3,8,10}) →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- Full support of section 5. -/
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
    ((Finset.univ.filter (fun i : Fin 13 => 0 < x i)) = {0,1,2,3,7,9}) →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- Full support of section 6. -/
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
    ((Finset.univ.filter (fun i : Fin 13 => 0 < x i)) = {0,1,2,3,7,10}) →
    -exceptional V ≤ ∑ i, x i * cost V i

theorem main : H1 → H2 → H3 → H4 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  classical
  intro normalize pair five six V A M μ x hA hμ hx hg hcard hn hp hc
  by_contra! fail
  obtain ⟨y, ⟨W,B,N,ν,hB,hν,hy,hg',hn',fail'⟩, hr⟩ :=
    normalize x hcard hp hc ⟨V,A,M,μ,hA,hμ,hx,hg,hn,fail⟩
  rcases hr with h | h | h | h
  · exact (not_lt_of_ge (pair W B N ν y hB hν hy hg' hn' (Or.inl h))) fail'
  · exact (not_lt_of_ge (pair W B N ν y hB hν hy hg' hn' (Or.inr h))) fail'
  · exact (not_lt_of_ge (five W B N ν y hB hν hy hg' hn' h)) fail'
  · exact (not_lt_of_ge (six W B N ν y hB hν hy hg' hn' h)) fail'

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
