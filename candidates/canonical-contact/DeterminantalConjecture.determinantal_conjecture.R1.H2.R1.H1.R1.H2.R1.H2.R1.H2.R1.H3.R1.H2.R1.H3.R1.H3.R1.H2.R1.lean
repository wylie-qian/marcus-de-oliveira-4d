import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-! Section 21 on axes {0,1,3,4,9,10}. The address mask lists
the nonzero monomials in mixed-radix order. The corresponding hexadecimal
digits encode coefficients by sending zero to −4 and each other digit to its value minus three.
The displayed polynomial omits the strictly positive factor 1 + y 5.
The first hypothesis is the spectral zero and the second is the unitary sign. -/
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
