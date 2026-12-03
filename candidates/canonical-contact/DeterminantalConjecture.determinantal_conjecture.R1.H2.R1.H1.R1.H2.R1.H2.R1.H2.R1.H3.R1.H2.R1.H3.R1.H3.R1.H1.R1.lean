import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-! Section 17 on axes {0,1,3,4,7,9}. The address mask lists
the nonzero monomials in mixed-radix order. The corresponding hexadecimal
digits encode coefficients by sending zero to −4 and each other digit to its value minus three.

The first hypothesis is the spectral zero and the second is the unitary sign. -/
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
