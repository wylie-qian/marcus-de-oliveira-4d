import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
import MDO4.OnePrincipalClosedEntireCatalog
import MDO4.OnePrincipalClosedFaces48
import MDO4.OnePrincipalClosedDisjoint57
import MDO4.OnePrincipalClosedProjected61
import MDO4.ContactRectangleBudget

/-! The accepted reductions used to compose the oneclosed branch. -/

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

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

open scoped BigOperators Matrix

/-- The closed faces of section 48 with the merged singleton costs. -/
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
    (∃ t ∈ [5064], code x &&& t = code x) →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- The closed faces of section 57 with the disjoint costs. -/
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
    (∃ t ∈ [5004], code x &&& t = code x) →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- The closed faces of section 61 with the five-axis projected cost. -/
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
    (∃ t ∈ [4908], code x &&& t = code x) →
    -exceptional V ≤ ∑ i, x i * cost V i

theorem main : H1 → H2 → H3 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro case1 case2 case3 V A M μ x hA hμ hx hg hn hs
  let c := ∑ i ∈ Finset.univ.filter (fun i : Fin 13 => 0 < x i), (2 : ℕ) ^ (12-i.val)
  have partition : ∀ m : ℕ, m ∈ [5064,5004,4908] → m ∈ [5064] ∨ m ∈ [5004] ∨ m ∈ [4908] := by
    decide +kernel
  change ∃ m ∈ [5064,5004,4908], c &&& m = c at hs
  obtain ⟨m, hm, sub⟩ := hs
  rcases partition m hm with mapped | mapped | mapped
  · exact case1 V A M μ x hA hμ hx hg hn ⟨m, mapped, sub⟩
  · exact case2 V A M μ x hA hμ hx hg hn ⟨m, mapped, sub⟩
  · exact case3 V A M μ x hA hμ hx hg hn ⟨m, mapped, sub⟩

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

/- Group the support budgets by their matching or section sign certificates. -/


namespace OMA.MDO4.PrincipalCrossedRectangleLeaf

open BudgetSymmetry (BudgetOn budgetOn_map_iff)
open CanonicalContactNormalization (mean_ray)
open ContactOrbitData (axis)
open ContactRectangleBudget (rectangleSupport)
open PrincipalCrossedCover (code closed_code_iff)
open PrincipalPairClosed (RawGap rawGap_iff)
open SevenContactTarget (positiveSupport)

private def receivers : List (Finset (Fin 13)) := [{0,3,4,5,7,8},{0,3,4,7,8,11},{0,3,7,8,11,12}]

private theorem code_receivers : receivers.map code = [5040,4914,4659] := by decide +kernel

private theorem rectangle (T : Finset (Fin 13)) (hT : T ∈ receivers) :
    ∃ r : Fin 24, T.map (axis r).toEmbedding ⊆ rectangleSupport := by
  simp only [receivers, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl
  · exact ⟨4, by decide +kernel⟩
  · exact ⟨4, by decide +kernel⟩
  · exact ⟨4, by decide +kernel⟩

theorem certified : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V A M μ x hA hμ hx hg hn hs
  change RawGap A M μ x at hg
  change ∃ m ∈ [5040,4914,4659], code (positiveSupport x) &&& m = code (positiveSupport x) at hs
  obtain ⟨m, hm, sub⟩ := hs
  rw [← code_receivers] at hm
  obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hm
  obtain ⟨r, hr⟩ := rectangle T hT
  have included : positiveSupport x ⊆ T := (closed_code_iff _ _).mp sub
  have hbudget := (budgetOn_map_iff r (positiveSupport x)).mp
    (ContactRectangleBudget.budgetOn ((Finset.map_subset_map.mpr included).trans hr))
  have hb := hbudget V A M μ x hA hμ hx ((rawGap_iff ..).mp hg) rfl ((mean_ray V).symm ▸ hn)
  rwa [mean_ray] at hb

end OMA.MDO4.PrincipalCrossedRectangleLeaf

theorem OMA.MDO4.RegistryOneClosed.parent : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.main
    OMA.MDO4.PrincipalCrossedRectangleLeaf.certified
    OMA.MDO4.OnePrincipalClosedEntireCatalog.budget
    (OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.main
      OMA.MDO4.OnePrincipalClosedFaces48.budget
      OMA.MDO4.OnePrincipalClosedDisjoint57.budget
      OMA.MDO4.OnePrincipalClosedProjected61.budget)

#check OMA.MDO4.RegistryOneClosed.parent
#print axioms OMA.MDO4.RegistryOneClosed.parent
