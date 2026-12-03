import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-! Section 22 on axes {0,1,3,4,9,11}. The address mask lists
the nonzero monomials in mixed-radix order. The corresponding hexadecimal
digits encode coefficients by sending zero to −4 and each other digit to its value minus three.

The first hypothesis is the spectral zero and the second is the unitary sign. -/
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
