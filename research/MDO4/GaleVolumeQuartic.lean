import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import MDO4.PairedMatchingDiscriminant

/-! The alternating quartic of the complementary four-point volumes.

The discriminant of a pairing is the square of a signed volume expression.
The signs make the expression skew under exchanging the two pairs, and a
cofactor identity gives its triangle relation. The three pairings then cancel
after taking one binary difference in each of the four matching slots.
-/
namespace OMA.MDO4.GaleVolumeQuartic

open scoped BigOperators Matrix

section Algebra

variable {R : Type*} [CommRing R]

private def bit (b : Bool) : R := if b then 1 else 0

private def diff (f : Bool → R) : R := f false - f true

/-- The signed sum over the sixteen choices from four pairs. -/
def alternate (f : Bool → Bool → Bool → Bool → R) : R :=
  diff fun a => diff fun b => diff fun c => diff fun d => f a b c d

private theorem alternate_add (f g : Bool → Bool → Bool → Bool → R) :
    alternate (fun a b c d => f a b c d + g a b c d) =
      alternate f + alternate g := by
  simp only [alternate, diff]
  ring

private def affine (v : Fin 5 → R) (a b c d : Bool) : R :=
  v 0 + bit a * v 1 + bit b * v 2 + bit c * v 3 + bit d * v 4

private theorem alternating_square (v : Fin 5 → R) (ac ad bc bd : R) :
    alternate (fun a b c d =>
      (affine v a b c d + bit a * bit c * ac + bit a * bit d * ad +
        bit b * bit c * bc + bit b * bit d * bd)^2) = 2 * (ac*bd + ad*bc) := by
  simp [alternate, diff, affine, bit]
  ring

private theorem alternate_middle (f : Bool → Bool → Bool → Bool → R) :
    alternate (fun a b c d => f a c b d) = alternate f := by
  simp only [alternate, diff]
  ring

private theorem alternate_last (f : Bool → Bool → Bool → Bool → R) :
    alternate (fun a b c d => f a d b c) = alternate f := by
  simp only [alternate, diff]
  ring

/-- For three pairings of four slots the disjoint mixed products cancel. -/
private theorem alternating_three_squares (u v w : Fin 5 → R) (ab ac ad bc bd cd : R) :
    alternate (fun a b c d =>
      (affine u a b c d + bit a * bit c * ac - bit a * bit d * ad -
        bit b * bit c * bc + bit b * bit d * bd)^2 +
      (affine v a c b d + bit a * bit b * ab - bit a * bit d * ad +
        bit c * bit b * bc + bit c * bit d * cd)^2 +
      (affine w a d b c + bit a * bit b * ab - bit a * bit c * ac +
        bit d * bit b * bd - bit d * bit c * cd)^2) = 0 := by
  let F (a b c d : Bool) :=
    (affine u a b c d + bit a * bit c * ac - bit a * bit d * ad -
      bit b * bit c * bc + bit b * bit d * bd)^2
  let G (a b c d : Bool) :=
    (affine v a b c d + bit a * bit c * ab - bit a * bit d * ad +
      bit b * bit c * bc + bit b * bit d * cd)^2
  let H (a b c d : Bool) :=
    (affine w a b c d + bit a * bit c * ab - bit a * bit d * ac +
      bit b * bit c * bd - bit b * bit d * cd)^2
  have hu : alternate F = 2 * (ac*bd + (-ad)*(-bc)) := by
    simpa only [F, mul_neg, ← sub_eq_add_neg] using alternating_square u ac (-ad) (-bc) bd
  have hv : alternate G = 2 * (ab*cd + (-ad)*bc) := by
    simpa only [G, mul_neg, ← sub_eq_add_neg] using alternating_square v ab (-ad) bc cd
  have hw : alternate H = 2 * (ab*(-cd) + (-ac)*bd) := by
    simpa only [H, mul_neg, ← sub_eq_add_neg] using alternating_square w ab (-ac) bd (-cd)
  change alternate (fun a b c d => F a b c d + G a c b d + H a d b c) = 0
  rw [alternate_add, alternate_add, alternate_middle G, alternate_last H, hu, hv, hw]
  ring

abbrev Slot := Fin 4 × Bool
abbrev PairForm (R : Type*) := Slot → Slot → Slot → Slot → R

private theorem expand_first (W : PairForm R)
    (hadd : ∀ a b c d e, [a,b,c,d,e].Nodup → W a b d e + W b c d e = W a c d e)
    (i j : Fin 4) (k l : Slot) (hij : i ≠ j) (hkl : k ≠ l)
    (hki : k.1 ≠ i) (hkj : k.1 ≠ j) (hli : l.1 ≠ i) (hlj : l.1 ≠ j)
    (a b : Bool) :
    W (i,a) (j,b) k l =
      W (i,false) (j,false) k l +
        bit a * W (i,true) (i,false) k l - bit b * W (j,true) (j,false) k l := by
  have h₁ := hadd (i,true) (i,false) (j,b) k l (by
    rcases k with ⟨k,k'⟩
    rcases l with ⟨l,l'⟩
    change k ≠ i at hki
    change k ≠ j at hkj
    change l ≠ i at hli
    change l ≠ j at hlj
    simp [hij,hkl,hki.symm,hkj.symm,hli.symm,hlj.symm])
  have h₂ := hadd (i,false) (j,true) (j,false) k l (by
    rcases k with ⟨k,k'⟩
    rcases l with ⟨l,l'⟩
    change k ≠ i at hki
    change k ≠ j at hkj
    change l ≠ i at hli
    change l ≠ j at hlj
    simp [hij,hkl,hki.symm,hkj.symm,hli.symm,hlj.symm])
  cases a <;> cases b <;> simp [bit] at h₁ h₂ ⊢
  · linear_combination h₂
  · linear_combination -h₁
  · linear_combination h₂ - h₁

private theorem expand_second (W : PairForm R)
    (hadd : ∀ a b c d e, [a,b,c,d,e].Nodup → W a b d e + W b c d e = W a c d e)
    (hswap : ∀ a b c d, W c d a b = -W a b c d)
    (i j : Fin 4) (k l : Slot) (hij : i ≠ j) (hkl : k ≠ l)
    (hki : k.1 ≠ i) (hkj : k.1 ≠ j) (hli : l.1 ≠ i) (hlj : l.1 ≠ j)
    (a b : Bool) :
    W k l (i,a) (j,b) =
      W k l (i,false) (j,false) +
        bit a * W k l (i,true) (i,false) - bit b * W k l (j,true) (j,false) := by
  rw [hswap (i,a) (j,b), expand_first W hadd i j k l hij hkl hki hkj hli hlj,
    hswap (i,false) (j,false), hswap (i,true) (i,false), hswap (j,true) (j,false)]
  ring

private def affinePart (W : PairForm R) (i j k l : Fin 4) : Fin 5 → R :=
  ![W (i,false) (j,false) (k,false) (l,false),
    W (i,true) (i,false) (k,false) (l,false),
    -W (j,true) (j,false) (k,false) (l,false),
    W (i,false) (j,false) (k,true) (k,false),
    -W (i,false) (j,false) (l,true) (l,false)]

private def secondDifference (W : PairForm R) (i j : Fin 4) : R :=
  W (i,true) (i,false) (j,true) (j,false)

private theorem expand_four (W : PairForm R)
    (hadd : ∀ a b c d e, [a,b,c,d,e].Nodup → W a b d e + W b c d e = W a c d e)
    (hswap : ∀ a b c d, W c d a b = -W a b c d)
    (i j k l : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
      (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (a b c d : Bool) :
    W (i,a) (j,b) (k,c) (l,d) =
      affine (affinePart W i j k l) a b c d +
        bit a * bit c * secondDifference W i k - bit a * bit d * secondDifference W i l -
        bit b * bit c * secondDifference W j k + bit b * bit d * secondDifference W j l := by
  have hxy : (i,false) ≠ (j,false) := fun h => hij (congrArg Prod.fst h)
  have hkld : (k,c) ≠ (l,d) := fun h => hkl (congrArg Prod.fst h)
  have he₀ := expand_second W hadd hswap k l (i,false) (j,false)
    hkl hxy hik hil hjk hjl c d
  have he₁ := expand_second W hadd hswap k l (i,true) (i,false)
    hkl (by simp) hik hil hik hil c d
  have he₂ := expand_second W hadd hswap k l (j,true) (j,false)
    hkl (by simp) hjk hjl hjk hjl c d
  rw [expand_first W hadd i j (k,c) (l,d) hij hkld hik.symm hjk.symm hil.symm hjl.symm,
    he₀, he₁, he₂]
  simp only [affine, affinePart, secondDifference, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons]
  ring

set_option maxHeartbeats 1500000 in
/-- A skew pair form with the triangle relation on distinct tags has zero alternating
sum of its three paired squares on four binary slots. -/
theorem alternate_pairForm (W : PairForm R)
    (hadd : ∀ a b c d e, [a,b,c,d,e].Nodup → W a b d e + W b c d e = W a c d e)
    (hswap : ∀ a b c d, W c d a b = -W a b c d) :
    alternate (fun a b c d =>
      W (0,a) (1,b) (2,c) (3,d)^2 + W (0,a) (2,c) (1,b) (3,d)^2 +
        W (0,a) (3,d) (1,b) (2,c)^2) = 0 := by
  simp_rw [expand_four W hadd hswap 0 1 2 3 (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide),
    expand_four W hadd hswap 0 2 1 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
    expand_four W hadd hswap 0 3 1 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
  have hs (i j : Fin 4) : secondDifference W i j = -secondDifference W j i :=
    hswap (j,true) (j,false) (i,true) (i,false)
  simp only [hs 2 1, hs 3 1, hs 3 2, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  exact alternating_three_squares _ _ _ _ _ _ _ _ _

def matching : Slot → Fin 8 := fun i =>
  ![![0,1],![2,3],![4,7],![5,6]] i.1 (if i.2 then 1 else 0)

open PairedMatchingDiscriminant (Four pairedDiscriminant)

/-- The quartic for the matching (01)(23)(47)(56) on ordered rectangles. -/
def quartic (t : Four (Fin 8) → Four (Fin 8) → ℝ) : ℝ :=
  alternate fun a b c d =>
    let i := matching (0,a)
    let j := matching (1,b)
    let k := matching (2,c)
    let l := matching (3,d)
    let e := matching (0,!a)
    let f := matching (1,!b)
    let g := matching (2,!c)
    let h := matching (3,!d)
    pairedDiscriminant t i j k l e f g h + pairedDiscriminant t i k j l e f g h +
      pairedDiscriminant t i l j k e f g h

private theorem paired_scale (t : Four (Fin 8) → Four (Fin 8) → ℝ)
    (s : ℝ) (i j k l a b c d : Fin 8) :
    pairedDiscriminant (fun I J => s * t I J) i j k l a b c d =
      s ^ 4 * pairedDiscriminant t i j k l a b c d := by
  simp only [pairedDiscriminant, PairedMatchingDiscriminant.discriminant]
  ring

/-- Scaling all rectangles scales the quartic by the fourth power. -/
theorem quartic_scale (t : Four (Fin 8) → Four (Fin 8) → ℝ) (s : ℝ) :
    quartic (fun I J => s * t I J) = s ^ 4 * quartic t := by
  simp only [quartic, alternate, diff, paired_scale, mul_add, mul_sub]

end Algebra

section Volume

variable {R ι : Type*} [CommRing R]

private def wedge2 (v w : Fin 4 → R) (i j : Fin 4) : R := v i * w j - v j * w i

/-- Oriented volume of four rows. -/
def volume (P : ι → Fin 4 → R) (a b c d : ι) : R :=
  wedge2 (P a) (P b) 0 1 * wedge2 (P c) (P d) 2 3 -
  wedge2 (P a) (P b) 0 2 * wedge2 (P c) (P d) 1 3 +
  wedge2 (P a) (P b) 0 3 * wedge2 (P c) (P d) 1 2 +
  wedge2 (P a) (P b) 1 2 * wedge2 (P c) (P d) 0 3 -
  wedge2 (P a) (P b) 1 3 * wedge2 (P c) (P d) 0 2 +
  wedge2 (P a) (P b) 2 3 * wedge2 (P c) (P d) 0 1

theorem volume_eq_det (P : ι → Fin 4 → R) (a b c d : ι) :
    volume P a b c d = (Matrix.of (![P a, P b, P c, P d] : Fin 4 → Fin 4 → R)).det := by
  have hs (i : Fin 3) : i.succ = ![1,2,3] i := by fin_cases i <;> rfl
  have ht (i : Fin 4) (j : Fin 3) :
      i.succAbove j = ![![1,2,3],![0,2,3],![0,1,3],![0,1,2]] i j := by
    fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_three]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, volume, wedge2, ht,
    hs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num
  ring

theorem volume_swap_first (P : ι → Fin 4 → R) (a b c d : ι) :
    volume P b a c d = -volume P a b c d := by
  simp only [volume, wedge2]
  ring

theorem volume_swap_middle (P : ι → Fin 4 → R) (a b c d : ι) :
    volume P a c b d = -volume P a b c d := by
  simp only [volume, wedge2]
  ring

theorem volume_swap_last (P : ι → Fin 4 → R) (a b c d : ι) :
    volume P a b d c = -volume P a b c d := by
  simp only [volume, wedge2]
  ring

set_option maxHeartbeats 30000000 in
theorem volume_plucker (P : ι → Fin 4 → R) (i j a b c d : ι) :
    volume P i j a b * volume P i j c d - volume P i j a c * volume P i j b d +
      volume P i j a d * volume P i j b c = 0 := by
  simp only [volume, wedge2]
  ring

set_option maxHeartbeats 40000000 in
/-- The cofactor relation for three rows in the quotient by the fixed row a. -/
theorem volume_cyclic (P : ι → Fin 4 → R) (i j k l m a c : ι) :
    volume P k l a c * volume P i j m a + volume P l m a c * volume P i j k a +
      volume P m k a c * volume P i j l a =
        volume P k l m a * volume P i j a c := by
  simp only [volume, wedge2]
  ring

private theorem volume_rotate (P : ι → Fin 4 → R) (k l m a : ι) :
    volume P l m k a = volume P k l m a := by
  rw [volume_swap_middle P l k m a, volume_swap_first P k l m a, neg_neg]

private def raw (P : ι → Fin 4 → R) (i j k l : ι) (v : Fin 4 → ι) : R :=
  volume P i j (v 0) (v 1) * volume P i j (v 2) (v 3) *
    volume P k l (v 0) (v 2) * volume P k l (v 1) (v 3) -
  volume P i j (v 0) (v 2) * volume P i j (v 1) (v 3) *
    volume P k l (v 0) (v 1) * volume P k l (v 2) (v 3)

private theorem raw_first (P : ι → Fin 4 → R) (i j k l : ι) (v : Fin 4 → ι) :
    raw P j i k l v = raw P i j k l v := by
  unfold raw
  simp only [volume_swap_first P i j, neg_mul_neg]

private theorem raw_exchange (P : ι → Fin 4 → R) (i j k l : ι) (v : Fin 4 → ι) :
    raw P k l i j v = -raw P i j k l v := by
  unfold raw
  ring

private theorem raw_tail01 (P : ι → Fin 4 → R) (i j k l : ι) (v : Fin 4 → ι) :
    raw P i j k l (![v 1,v 0,v 2,v 3]) = -raw P i j k l v := by
  simp only [raw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    volume_swap_last P _ _ (v 0) (v 1)]
  linear_combination
    -(volume P i j (v 0) (v 1) * volume P i j (v 2) (v 3)) *
      volume_plucker P k l (v 0) (v 1) (v 2) (v 3) +
    (volume P k l (v 0) (v 1) * volume P k l (v 2) (v 3)) *
      volume_plucker P i j (v 0) (v 1) (v 2) (v 3)

private theorem raw_tail12 (P : ι → Fin 4 → R) (i j k l : ι) (v : Fin 4 → ι) :
    raw P i j k l (![v 0,v 2,v 1,v 3]) = -raw P i j k l v := by
  simp only [raw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem raw_tail23 (P : ι → Fin 4 → R) (i j k l : ι) (v : Fin 4 → ι) :
    raw P i j k l (![v 0,v 1,v 3,v 2]) = -raw P i j k l v := by
  simp only [raw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    volume_swap_last P _ _ (v 2) (v 3)]
  linear_combination
    -(volume P i j (v 0) (v 1) * volume P i j (v 2) (v 3)) *
      volume_plucker P k l (v 0) (v 1) (v 2) (v 3) +
    (volume P k l (v 0) (v 1) * volume P k l (v 2) (v 3)) *
      volume_plucker P i j (v 0) (v 1) (v 2) (v 3)

private theorem raw_cycle (P : ι → Fin 4 → R) (i j k l m a b c : ι) :
    raw P i j k l ![m,a,b,c] + raw P i j l m ![k,a,b,c] +
      raw P i j m k ![l,a,b,c] = 0 := by
  simp only [raw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    volume_rotate P k l m, volume_rotate P l m k]
  linear_combination
    (volume P i j b c * volume P k l m b) * volume_cyclic P i j k l m a c -
    (volume P i j a c * volume P k l m a) * volume_cyclic P i j k l m b c

end Volume

section Orientation

open Equiv

private abbrev Sign {n : ℕ} (σ : Perm (Fin n)) : ℝ :=
  ((Equiv.Perm.sign σ : ℤ) : ℝ)

private theorem sign_mul {n : ℕ} (σ τ : Perm (Fin n)) :
    Sign (σ * τ) = Sign σ * Sign τ := by
  simp [Sign, Equiv.Perm.sign_mul]

private theorem sign_one {n : ℕ} : Sign (1 : Perm (Fin n)) = 1 := by
  simp [Sign]

private theorem sign_swap {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    Sign (swap a b) = -1 := by
  norm_num [Sign, Equiv.Perm.sign_swap h]

private theorem sign_sq {n : ℕ} (σ : Perm (Fin n)) : (Sign σ)^2 = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> norm_num [Sign,h]

private theorem raw_tail (P : Fin 8 → Fin 4 → ℝ) (i j k l : Fin 8)
    (π : Perm (Fin 4)) (v : Fin 4 → Fin 8) :
    raw P i j k l (v ∘ π) = Sign π * raw P i j k l v := by
  revert v
  have hp : π ∈ Submonoid.closure (Set.range fun t : Fin 3 => swap t.castSucc t.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hp using Submonoid.closure_induction with
  | mem t ht =>
    obtain ⟨s,rfl⟩ := ht
    have hs : s.castSucc ≠ s.succ := by
      intro he
      have he' := congrArg Fin.val he
      simp at he'
    intro v
    rw [sign_swap s.castSucc s.succ hs, neg_one_mul]
    fin_cases s
    · have he : v ∘ swap (0 : Fin 4) 1 = ![v 1,v 0,v 2,v 3] := by
        funext t
        fin_cases t <;> rfl
      change raw P i j k l (v ∘ swap (0 : Fin 4) 1) = _
      rw [he]
      exact raw_tail01 P i j k l v
    · have he : v ∘ swap (1 : Fin 4) 2 = ![v 0,v 2,v 1,v 3] := by
        funext t
        fin_cases t <;> rfl
      change raw P i j k l (v ∘ swap (1 : Fin 4) 2) = _
      rw [he]
      exact raw_tail12 P i j k l v
    · have he : v ∘ swap (2 : Fin 4) 3 = ![v 0,v 1,v 3,v 2] := by
        funext t
        fin_cases t <;> rfl
      change raw P i j k l (v ∘ swap (2 : Fin 4) 3) = _
      rw [he]
      exact raw_tail23 P i j k l v
  | one => intro v; rw [sign_one, one_mul]; rfl
  | mul x y hx hy hx' hy' =>
    intro v
    change raw P i j k l ((v ∘ x) ∘ y) = _
    rw [hy', hx', sign_mul]
    ring

private abbrev split8 : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv

private def tailPerm (π : Perm (Fin 4)) : Perm (Fin 8) :=
  split8.permCongr (Equiv.sumCongr (Equiv.refl (Fin 4)) π)

private theorem tail_left (π : Perm (Fin 4)) (i : Fin 4) :
    tailPerm π (Fin.castAdd 4 i) = Fin.castAdd 4 i := by
  change split8 (Sum.map id π (split8.symm (split8 (Sum.inl i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem tail_right (π : Perm (Fin 4)) (i : Fin 4) :
    tailPerm π (Fin.natAdd 4 i) = Fin.natAdd 4 (π i) := by
  change split8 (Sum.map id π (split8.symm (split8 (Sum.inr i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem sign_tail (π : Perm (Fin 4)) : Sign (tailPerm π) = Sign π := by
  simp [Sign, tailPerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private theorem tail_exists (σ : Perm (Fin 8))
    (h : ∀ i : Fin 4, σ (Fin.castAdd 4 i) = Fin.castAdd 4 i) :
    ∃ π : Perm (Fin 4), σ = tailPerm π := by
  let s := split8.symm.permCongr σ
  have hleft (i : Fin 4) : s (Sum.inl i) = Sum.inl i := by
    change split8.symm (σ (Fin.castAdd 4 i)) = _
    rw [h]
    exact finSumFinEquiv_symm_apply_castAdd i
  have hright (i : Fin 4) : ∃ j : Fin 4, s (Sum.inr i) = Sum.inr j := by
    cases hh : s (Sum.inr i) with
    | inl j =>
      have he := s.injective (hh.trans (hleft j).symm)
      cases he
    | inr j => exact ⟨j,rfl⟩
  let p : Fin 4 → Fin 4 := fun i => (hright i).choose
  have hp (i : Fin 4) : s (Sum.inr i) = Sum.inr (p i) := (hright i).choose_spec
  have hi : Function.Injective p := by
    intro i j he
    exact Sum.inr.inj (s.injective ((hp i).trans ((congrArg Sum.inr he).trans (hp j).symm)))
  let π := Equiv.ofBijective p ⟨hi,Finite.surjective_of_injective hi⟩
  refine ⟨π,?_⟩
  apply Equiv.ext
  intro i
  obtain ⟨i,rfl⟩ := split8.surjective i
  cases i with
  | inl i =>
    change σ (Fin.castAdd 4 i) = tailPerm π (Fin.castAdd 4 i)
    rw [tail_left]
    exact h i
  | inr i =>
    have he := congrArg split8 (hp i)
    change split8 (split8.symm (σ (Fin.natAdd 4 i))) = Fin.natAdd 4 (p i) at he
    rw [Equiv.apply_symm_apply] at he
    change σ (Fin.natAdd 4 i) = tailPerm π (Fin.natAdd 4 i)
    rw [tail_right]
    exact he

private def oriented (P : Fin 8 → Fin 4 → ℝ) (σ : Perm (Fin 8)) : ℝ :=
  Sign σ * raw P (σ 0) (σ 1) (σ 2) (σ 3) (σ ∘ Fin.natAdd 4)

private theorem oriented_tail (P : Fin 8 → Fin 4 → ℝ) (σ : Perm (Fin 8)) (π : Perm (Fin 4)) :
    oriented P (σ * tailPerm π) = oriented P σ := by
  have h (i : Fin 4) : (σ * tailPerm π) (Fin.castAdd 4 i) = σ (Fin.castAdd 4 i) := by
    simp [Equiv.Perm.mul_apply,tail_left]
  have h₀ : (σ * tailPerm π) 0 = σ 0 := h 0
  have h₁ : (σ * tailPerm π) 1 = σ 1 := h 1
  have h₂ : (σ * tailPerm π) 2 = σ 2 := h 2
  have h₃ : (σ * tailPerm π) 3 = σ 3 := h 3
  have ht : (σ * tailPerm π) ∘ Fin.natAdd 4 = (σ ∘ Fin.natAdd 4) ∘ π := by
    funext i
    change σ (tailPerm π (Fin.natAdd 4 i)) = σ (Fin.natAdd 4 (π i))
    rw [tail_right]
  rw [oriented, h₀, h₁, h₂, h₃, ht, raw_tail, sign_mul, sign_tail]
  unfold oriented
  linear_combination Sign σ * raw P (σ 0) (σ 1) (σ 2) (σ 3) (σ ∘ Fin.natAdd 4) * sign_sq π

private theorem oriented_agree (P : Fin 8 → Fin 4 → ℝ) (σ τ : Perm (Fin 8))
    (h₀ : σ 0 = τ 0) (h₁ : σ 1 = τ 1) (h₂ : σ 2 = τ 2) (h₃ : σ 3 = τ 3) :
    oriented P σ = oriented P τ := by
  have he (i : Fin 4) : (σ⁻¹ * τ) (Fin.castAdd 4 i) = Fin.castAdd 4 i := by
    have hh (j : Fin 8) (h : σ j = τ j) : (σ⁻¹ * τ) j = j := by
      rw [Equiv.Perm.mul_apply, ← h]
      exact σ.symm_apply_apply _
    fin_cases i
    · exact hh 0 h₀
    · exact hh 1 h₁
    · exact hh 2 h₂
    · exact hh 3 h₃
  obtain ⟨π,hπ⟩ := tail_exists (σ⁻¹ * τ) he
  have hc : σ * tailPerm π = τ := by rw [← hπ, mul_inv_cancel_left]
  rw [← hc, oriented_tail]

private def Extends (σ : Perm (Fin 8)) (i j k l : Fin 8) : Prop :=
  σ 0 = i ∧ σ 1 = j ∧ σ 2 = k ∧ σ 3 = l

private noncomputable def pairVolume (P : Fin 8 → Fin 4 → ℝ) (i j k l : Fin 8) : ℝ :=
  open Classical in
  if h : ∃ σ, Extends σ i j k l then oriented P h.choose else 0

private theorem pairVolume_eval (P : Fin 8 → Fin 4 → ℝ) (σ : Perm (Fin 8)) :
    pairVolume P (σ 0) (σ 1) (σ 2) (σ 3) = oriented P σ := by
  classical
  have h : ∃ τ, Extends τ (σ 0) (σ 1) (σ 2) (σ 3) := ⟨σ,rfl,rfl,rfl,rfl⟩
  rw [pairVolume,dif_pos h]
  exact oriented_agree P _ σ h.choose_spec.1 h.choose_spec.2.1
    h.choose_spec.2.2.1 h.choose_spec.2.2.2

private def exchange : Perm (Fin 8) := swap 0 2 * swap 1 3

private theorem oriented_first (P : Fin 8 → Fin 4 → ℝ) (σ : Perm (Fin 8)) :
    oriented P (σ * swap 0 1) = -oriented P σ := by
  have ht : (σ * swap (0 : Fin 8) 1).toFun ∘ (Fin.natAdd 4 : Fin 4 → Fin 8) =
      σ.toFun ∘ Fin.natAdd 4 := by
    funext i
    fin_cases i <;> rfl
  change Sign (σ * swap 0 1) * raw P (σ 1) (σ 0) (σ 2) (σ 3)
    ((σ * swap (0 : Fin 8) 1).toFun ∘ Fin.natAdd 4) = _
  rw [ht, raw_first, sign_mul, sign_swap _ _ (by decide : (0 : Fin 8) ≠ 1),
    mul_neg, mul_one, neg_mul, oriented]
  rfl

private theorem oriented_exchange (P : Fin 8 → Fin 4 → ℝ) (σ : Perm (Fin 8)) :
    oriented P (σ * exchange) = -oriented P σ := by
  have ht : (σ * exchange).toFun ∘ (Fin.natAdd 4 : Fin 4 → Fin 8) =
      σ.toFun ∘ Fin.natAdd 4 := by
    funext i
    fin_cases i <;> rfl
  have hs : Sign exchange = 1 := by
    unfold exchange
    rw [sign_mul]
    rw [sign_swap _ _ (by decide : (0 : Fin 8) ≠ 2), sign_swap _ _ (by decide : (1 : Fin 8) ≠ 3)]
    norm_num
  change Sign (σ * exchange) * raw P (σ 2) (σ 3) (σ 0) (σ 1)
    ((σ * exchange).toFun ∘ Fin.natAdd 4) = _
  rw [ht, raw_exchange, sign_mul, hs, mul_one, mul_neg, oriented]
  rfl

private theorem pairVolume_first (P : Fin 8 → Fin 4 → ℝ) (i j k l : Fin 8) :
    pairVolume P j i k l = -pairVolume P i j k l := by
  classical
  by_cases h : ∃ σ, Extends σ i j k l
  · obtain ⟨σ,rfl,rfl,rfl,rfl⟩ := h
    rw [pairVolume_eval P σ, show pairVolume P (σ 1) (σ 0) (σ 2) (σ 3) =
      oriented P (σ * swap 0 1) from pairVolume_eval P (σ * swap 0 1), oriented_first]
  · have h' : ¬∃ σ, Extends σ j i k l := by
      rintro ⟨σ,h0,h1,h2,h3⟩
      exact h ⟨σ * swap 0 1,h1,h0,h2,h3⟩
    simp [pairVolume,h,h']

private theorem pairVolume_exchange (P : Fin 8 → Fin 4 → ℝ) (i j k l : Fin 8) :
    pairVolume P k l i j = -pairVolume P i j k l := by
  classical
  by_cases h : ∃ σ, Extends σ i j k l
  · obtain ⟨σ,rfl,rfl,rfl,rfl⟩ := h
    rw [pairVolume_eval P σ, show pairVolume P (σ 2) (σ 3) (σ 0) (σ 1) =
      oriented P (σ * exchange) from pairVolume_eval P (σ * exchange), oriented_exchange]
  · have h' : ¬∃ σ, Extends σ k l i j := by
      rintro ⟨σ,h0,h1,h2,h3⟩
      exact h ⟨σ * exchange,h2,h3,h0,h1⟩
    simp [pairVolume,h,h']

private theorem extend_five (i j k l m : Fin 8) (h : [i,j,k,l,m].Nodup) :
    ∃ σ : Perm (Fin 8), σ 0 = i ∧ σ 1 = j ∧ σ 2 = k ∧ σ 3 = l ∧ σ 4 = m := by
  let first := [i,j,k,l,m]
  let tail := (List.finRange 8).filter fun x => decide (x ∉ first)
  let whole := first ++ tail
  have htail : tail.Nodup := (List.nodup_finRange 8).filter _
  have hd : whole.Nodup := h.append htail (by
    intro x hx ht
    exact (of_decide_eq_true (List.mem_filter.mp ht).2) hx)
  have hm (x : Fin 8) : x ∈ whole := by
    by_cases hs : x ∈ first <;> simp [whole,tail,hs]
  have hp : whole.Perm (List.finRange 8) := by
    apply (List.perm_ext_iff_of_nodup hd (List.nodup_finRange 8)).mpr
    intro x
    simp [hm]
  have hn : whole.length = 8 := by simpa using hp.length_eq
  let f : Fin 8 → Fin 8 := fun x => whole.get (Fin.cast hn.symm x)
  have hi : Function.Injective f := (List.nodup_iff_injective_get.mp hd).comp (Fin.cast_injective _)
  let σ := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
  exact ⟨σ,rfl,rfl,rfl,rfl,rfl⟩

private def cycle : Perm (Fin 8) := swap 2 3 * swap 3 4

private theorem sign_cycle : Sign cycle = 1 := by
  unfold cycle
  rw [sign_mul, sign_swap _ _ (by decide : (2 : Fin 8) ≠ 3),
    sign_swap _ _ (by decide : (3 : Fin 8) ≠ 4)]
  norm_num

private theorem pairVolume_cycle (P : Fin 8 → Fin 4 → ℝ) (i j k l m : Fin 8)
    (h : [i,j,k,l,m].Nodup) :
    pairVolume P i j k l + pairVolume P i j l m + pairVolume P i j m k = 0 := by
  obtain ⟨σ,rfl,rfl,rfl,rfl,rfl⟩ := extend_five i j k l m h
  have h₁ : pairVolume P (σ 0) (σ 1) (σ 3) (σ 4) = oriented P (σ * cycle) :=
    pairVolume_eval P (σ * cycle)
  have h₂ : pairVolume P (σ 0) (σ 1) (σ 4) (σ 2) = oriented P (σ * (cycle * cycle)) :=
    pairVolume_eval P (σ * (cycle * cycle))
  rw [pairVolume_eval P σ,h₁,h₂]
  have ht : σ ∘ Fin.natAdd 4 = ![σ 4,σ 5,σ 6,σ 7] := by
    funext i
    fin_cases i <;> rfl
  have ht₁ : (σ * cycle) ∘ Fin.natAdd 4 = ![σ 2,σ 5,σ 6,σ 7] := by
    funext i
    fin_cases i <;> rfl
  have ht₂ : (σ * (cycle * cycle)) ∘ Fin.natAdd 4 = ![σ 3,σ 5,σ 6,σ 7] := by
    funext i
    fin_cases i <;> rfl
  change Sign σ * raw P (σ 0) (σ 1) (σ 2) (σ 3) _ +
      Sign (σ * cycle) * raw P (σ 0) (σ 1) (σ 3) (σ 4) _ +
      Sign (σ * (cycle * cycle)) * raw P (σ 0) (σ 1) (σ 4) (σ 2) _ = 0
  rw [ht,ht₁,ht₂,sign_mul σ cycle,sign_mul σ (cycle*cycle),sign_mul cycle cycle,
    sign_cycle,mul_one,mul_one,mul_one]
  linear_combination Sign σ * raw_cycle P (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7)

private theorem pairVolume_add (P : Fin 8 → Fin 4 → ℝ) (i j k l m : Fin 8)
    (h : [i,j,k,l,m].Nodup) :
    pairVolume P i j l m + pairVolume P j k l m = pairVolume P i k l m := by
  have hc := pairVolume_cycle P l m i j k (by
    simpa [List.nodup_cons,ne_comm,and_assoc,and_left_comm,and_comm] using h)
  rw [pairVolume_exchange P i j l m,pairVolume_exchange P j k l m,
    pairVolume_exchange P k i l m,pairVolume_first P i k l m] at hc
  linear_combination -hc

end Orientation

open PairedMatchingDiscriminant (Four diamond pairedDiscriminant product_discriminant)

/-- The product of the oriented volumes on two ordered four-sets. -/
def volumeRectangle (P : Fin 8 → Fin 4 → ℝ) (I J : Four (Fin 8)) : ℝ :=
  volume P (I 0) (I 1) (I 2) (I 3) * volume P (J 0) (J 1) (J 2) (J 3)

private theorem paired_oriented (P : Fin 8 → Fin 4 → ℝ) (σ : Equiv.Perm (Fin 8)) :
    pairedDiscriminant (volumeRectangle P) (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) =
      (oriented P σ)^2 := by
  have hp (s t u v : Fin 8) :
      volumeRectangle P (diamond (σ 0) (σ 1) s t) (diamond (σ 2) (σ 3) u v) *
        volumeRectangle P (diamond (σ 0) (σ 1) u v) (diamond (σ 2) (σ 3) s t) =
      (volume P (σ 0) (σ 1) s t * volume P (σ 0) (σ 1) u v) *
        (volume P (σ 2) (σ 3) s t * volume P (σ 2) (σ 3) u v) := by
    simp only [volumeRectangle, diamond, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [pairedDiscriminant, hp,hp,hp,
    product_discriminant (volume_plucker P (σ 0) (σ 1) (σ 4) (σ 5) (σ 6) (σ 7))
      (volume_plucker P (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7))]
  have ht : σ ∘ Fin.natAdd 4 = ![σ 4,σ 5,σ 6,σ 7] := by
    funext i
    fin_cases i <;> rfl
  rw [oriented,ht,mul_pow,sign_sq,one_mul]
  simp only [raw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem paired_square (P : Fin 8 → Fin 4 → ℝ) (i j k l a b c d : Fin 8)
    (h : Function.Injective (![i,j,k,l,a,b,c,d] : Fin 8 → Fin 8)) :
    pairedDiscriminant (volumeRectangle P) i j k l a b c d = (pairVolume P i j k l)^2 := by
  let σ := Equiv.ofBijective ![i,j,k,l,a,b,c,d] ⟨h,Finite.surjective_of_injective h⟩
  exact (paired_oriented P σ).trans (congrArg (fun x : ℝ => x^2) (pairVolume_eval P σ).symm)

private theorem matching_injective : Function.Injective matching := by decide +kernel

private theorem pair_sq₁ (P : Fin 8 → Fin 4 → ℝ) (a b c d : Bool) :
    pairedDiscriminant (volumeRectangle P) (matching (0,a)) (matching (1,b))
      (matching (2,c)) (matching (3,d)) (matching (0,!a)) (matching (1,!b))
      (matching (2,!c)) (matching (3,!d)) =
    pairVolume P (matching (0,a)) (matching (1,b)) (matching (2,c)) (matching (3,d))^2 := by
  apply paired_square
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private theorem pair_sq₂ (P : Fin 8 → Fin 4 → ℝ) (a b c d : Bool) :
    pairedDiscriminant (volumeRectangle P) (matching (0,a)) (matching (2,c))
      (matching (1,b)) (matching (3,d)) (matching (0,!a)) (matching (1,!b))
      (matching (2,!c)) (matching (3,!d)) =
    pairVolume P (matching (0,a)) (matching (2,c)) (matching (1,b)) (matching (3,d))^2 := by
  apply paired_square
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private theorem pair_sq₃ (P : Fin 8 → Fin 4 → ℝ) (a b c d : Bool) :
    pairedDiscriminant (volumeRectangle P) (matching (0,a)) (matching (3,d))
      (matching (1,b)) (matching (2,c)) (matching (0,!a)) (matching (1,!b))
      (matching (2,!c)) (matching (3,!d)) =
    pairVolume P (matching (0,a)) (matching (3,d)) (matching (1,b)) (matching (2,c))^2 := by
  apply paired_square
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

/-- The alternating quartic vanishes on complementary four-dimensional volumes. -/
theorem quartic_volume_zero (P : Fin 8 → Fin 4 → ℝ) :
    quartic (volumeRectangle P) = 0 := by
  simp only [quartic, pair_sq₁, pair_sq₂, pair_sq₃]
  let W : PairForm ℝ := fun a b c d => pairVolume P (matching a) (matching b) (matching c) (matching d)
  exact alternate_pairForm W
    (fun a b c d e h => pairVolume_add P _ _ _ _ _ (h.map matching_injective))
    (fun a b c d => pairVolume_exchange P (matching a) (matching b) (matching c) (matching d))

/-- The alternating quartic vanishes on the complementary maximal minors of a four-row matrix. -/
theorem quartic_minors_zero (A : Matrix (Fin 4) (Fin 8) ℝ) :
    quartic (fun I J => (A.submatrix id I).det * (A.submatrix id J).det) = 0 := by
  let P : Fin 8 → Fin 4 → ℝ := fun i j => A j i
  have h (I : Four (Fin 8)) : volume P (I 0) (I 1) (I 2) (I 3) =
      (A.submatrix id I).det := by
    rw [volume_eq_det, ← Matrix.det_transpose (A.submatrix id I)]
    congr 1
    ext i j
    fin_cases i <;> rfl
  have heq : volumeRectangle P = fun I J => (A.submatrix id I).det * (A.submatrix id J).det := by
    funext I J
    rw [volumeRectangle, h I, h J]
  rw [← heq]
  exact quartic_volume_zero P

private def realPoint (P : Fin 8 → Fin 2 → ℂ) (i : Fin 8) : Fin 4 → ℝ :=
  ![(P i 0 * star (P i 0)).re, (P i 0 * star (P i 1)).re,
    (P i 0 * star (P i 1)).im, (P i 1 * star (P i 1)).re]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private theorem volume_realPoint (P : Fin 8 → Fin 2 → ℂ) (I : Four (Fin 8)) :
    volume (realPoint P) (I 0) (I 1) (I 2) (I 3) = PairedMatchingDiscriminant.volume P I := by
  simp only [volume, wedge2, realPoint, PairedMatchingDiscriminant.volume,
    PairedMatchingDiscriminant.firstPair, PairedMatchingDiscriminant.secondPair,
    PairedMatchingDiscriminant.bracket, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- The alternating quartic vanishes on the real rectangles of any eight complex binary vectors. -/
theorem quartic_rectangle_zero (P : Fin 8 → Fin 2 → ℂ) :
    quartic (PairedMatchingDiscriminant.rectangle P) = 0 := by
  have h : PairedMatchingDiscriminant.rectangle P = volumeRectangle (realPoint P) := by
    funext I J
    rw [PairedMatchingDiscriminant.rectangle_eq_volume, volumeRectangle,
      volume_realPoint P I, volume_realPoint P J]
  rw [h,quartic_volume_zero]

end OMA.MDO4.GaleVolumeQuartic
