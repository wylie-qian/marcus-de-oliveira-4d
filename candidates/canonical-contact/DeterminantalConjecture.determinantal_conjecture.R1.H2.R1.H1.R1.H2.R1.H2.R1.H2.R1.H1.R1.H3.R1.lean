import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! For a principal-free unitary budget with at least three positive singleton
coordinates, the contact rectangle covers four sections. The other four
sections have the closed ordinary supports specified below. -/
namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

open scoped BigOperators Matrix

/-- A strict failure has a representative in one of the four remaining sections. -/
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
  ∀ x : Fin 13 → ℝ,
    (support x).card ≤ 6 →
    (Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)).card = 0 →
    3 ≤ ((support x) ∩ {3,4,5,6}).card →
    Bad x → ∃ y, Bad y ∧
      (support y ⊆ {3,4,5,7,9,11} ∨
       support y ⊆ {3,4,5,7,9,12} ∨
       support y ⊆ {3,4,5,7,10,12} ∨
       support y ⊆ {3,4,5,8,9,11})

/-- The closed supports of sections 93 and 94. -/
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
    ((Finset.univ.filter (fun i : Fin 13 => 0 < x i)) ⊆ {3,4,5,7,9,11} ∨ (Finset.univ.filter (fun i : Fin 13 => 0 < x i)) ⊆ {3,4,5,7,9,12}) →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- The closed support of section 95. -/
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
    ((Finset.univ.filter (fun i : Fin 13 => 0 < x i)) ⊆ {3,4,5,7,10,12}) →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- The closed support of section 96. -/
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
    ((Finset.univ.filter (fun i : Fin 13 => 0 < x i)) ⊆ {3,4,5,8,9,11}) →
    -exceptional V ≤ ∑ i, x i * cost V i

theorem main : H1 → H2 → H3 → H4 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  classical
  intro normalize pair third fourth V A M μ x hA hμ hx hg hcard hn hp hs
  by_contra! fail
  obtain ⟨y, ⟨W,B,N,ν,hB,hν,hy,hg',hn',fail'⟩, hrow⟩ :=
    normalize x hcard hp hs ⟨V,A,M,μ,hA,hμ,hx,hg,hn,fail⟩
  rcases hrow with hr | hr | hr | hr
  · exact (not_lt_of_ge (pair W B N ν y hB hν hy hg' hn' (Or.inl hr))) fail'
  · exact (not_lt_of_ge (pair W B N ν y hB hν hy hg' hn' (Or.inr hr))) fail'
  · exact (not_lt_of_ge (third W B N ν y hB hν hy hg' hn' hr)) fail'
  · exact (not_lt_of_ge (fourth W B N ν y hB hν hy hg' hn' hr)) fail'

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
