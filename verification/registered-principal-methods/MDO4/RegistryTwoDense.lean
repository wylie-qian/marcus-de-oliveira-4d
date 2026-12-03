import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib
import MDO4.PrincipalCrossedMatching2
import MDO4.PrincipalCrossedDenseElementary
import MDO4.PrincipalCrossedDenseFaceBudget
import MDO4.PrincipalCrossedProjectedCFFBudget
import MDO4.PrincipalCrossedProjectedMixedBudget
import MDO4.PrincipalCrossedProjectedSpecialBudget

/-! The accepted reductions used to compose the twodense branch. -/

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1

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
    code x ∈ [6682,6159] →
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
    code x ∈ [6708,6700,6698,6693,6684,6681,6677,6204,6202] →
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
    code x ∈ [6697,6669] →
    -exceptional V ≤ ∑ i, x i * cost V i

theorem main : H1 → H2 → H3 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro case1 case2 case3 V A M μ x hA hμ hx hg hn hs
  let c := ∑ i ∈ Finset.univ.filter (fun i : Fin 13 => 0 < x i), (2 : ℕ) ^ (12-i.val)
  have partition : ∀ m : ℕ, m ∈ [6708,6700,6698,6697,6693,6684,6682,6681,6677,6669,6204,6202,6159] → m ∈ [6682,6159] ∨ m ∈ [6708,6700,6698,6693,6684,6681,6677,6204,6202] ∨ m ∈ [6697,6669] := by
    decide +kernel
  change c ∈ [6708,6700,6698,6697,6693,6684,6682,6681,6677,6669,6204,6202,6159] at hs
  rcases partition c hs with mapped | mapped | mapped
  · exact case1 V A M μ x hA hμ hx hg hn mapped
  · exact case2 V A M μ x hA hμ hx hg hn mapped
  · exact case3 V A M μ x hA hμ hx hg hn mapped

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1

open scoped BigOperators Matrix

/-- The sections with a single principal-slack certificate. -/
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
    code x ∈ [6708,6693] →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- The sections certified by one five-axis divisor. -/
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
    code x ∈ [6681,6677,6202] →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- The sections using a crossed-pair CFF cost. -/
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
    code x ∈ [6700,6698] →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- The sections combining several proper-face divisors. -/
def H4 : Prop :=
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
    code x ∈ [6684,6204] →
    -exceptional V ≤ ∑ i, x i * cost V i

theorem main : H1 → H2 → H3 → H4 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro case1 case2 case3 case4 V A M μ x hA hμ hx hg hn hs
  let c := ∑ i ∈ Finset.univ.filter (fun i : Fin 13 => 0 < x i), (2 : ℕ) ^ (12-i.val)
  have partition : ∀ m : ℕ, m ∈ [6708,6700,6698,6693,6684,6681,6677,6204,6202] → m ∈ [6708,6693] ∨ m ∈ [6681,6677,6202] ∨ m ∈ [6700,6698] ∨ m ∈ [6684,6204] := by
    decide +kernel
  change c ∈ [6708,6700,6698,6693,6684,6681,6677,6204,6202] at hs
  rcases partition c hs with mapped | mapped | mapped | mapped
  · exact case1 V A M μ x hA hμ hx hg hn mapped
  · exact case2 V A M μ x hA hμ hx hg hn mapped
  · exact case3 V A M μ x hA hμ hx hg hn mapped
  · exact case4 V A M μ x hA hμ hx hg hn mapped

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1

/- Compose the exact two-principal dense hypothesis from its catalog and two other methods. -/
private theorem denseCatalog : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.main
    OMA.MDO4.PrincipalCrossedDenseElementary.budget OMA.MDO4.PrincipalCrossedDenseFaceBudget.budget
    OMA.MDO4.PrincipalCrossedProjectedCFFBudget.budget OMA.MDO4.PrincipalCrossedProjectedMixedBudget.budget

theorem OMA.MDO4.RegistryTwoDense.parent : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.main
    OMA.MDO4.PrincipalCrossedMatching2.budget denseCatalog OMA.MDO4.PrincipalCrossedProjectedSpecialBudget.budget

#check OMA.MDO4.RegistryTwoDense.parent
#print axioms OMA.MDO4.RegistryTwoDense.parent
