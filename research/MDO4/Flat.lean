import MDO4.Weights
import Mathlib.Tactic

/-! A common permutation law for the flat first-order marginals in dimension four. -/

namespace OMA.MDO4.Flat
open scoped BigOperators
abbrev Perm := Equiv.Perm (Fin 4)

private def agreements (s u : Perm) : ℕ :=
  (Finset.univ.filter fun i => s i = u i).card

private def kernel (s u : Perm) : ℤ :=
  (∑ i : Fin 4, if u i = s i then (1 : ℤ) else 0) -
    (if agreements s u = 1 then 2 else 0)

private theorem eight (s : Perm) :
    (∑ u : Perm, if agreements s u = 1 then (1 : ℤ) else 0) = 8 := by
  revert s
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem at_identity : ∀ I J : Finset (Fin 4),
    (∑ s : Perm, if I.image s = J then kernel s 1 else 0) =
      (if I = J then 8 else 0) := by decide

private theorem preserves_block (I J : Finset (Fin 4)) (u : Perm) :
    (∑ s : Perm, if I.image s = J then kernel s u else 0) =
      (if I.image u = J then 8 else 0) := by
  classical
  have he (T : Finset (Fin 4)) : T.image u = J ↔ T = J.image u.symm := by
    constructor
    · rintro rfl
      simp [Finset.image_image]
    · rintro rfl
      simp [Finset.image_image]
  have hs (s : Perm) : kernel (u * s) u = kernel s 1 := by
    simp only [kernel, agreements, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
      Equiv.apply_eq_iff_eq]
    congr 1
  calc
    _ = ∑ s : Perm, if I.image (u * s) = J then kernel (u * s) u else 0 :=
      (Equiv.sum_comp (Equiv.mulLeft u) (fun s : Perm => if I.image s = J then kernel s u else 0)).symm
    _ = ∑ s : Perm, if I.image s = J.image u.symm then kernel s 1 else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      have hx : I.image (u * s) = (I.image s).image u := by
        simp [Finset.image_image, Function.comp_def]
      simp only [hx, he, hs]
    _ = _ := by simp only [at_identity, he I]

/-- This implication only needs flat one-row marginals and the upper bound on
each atom. In particular, the signed weights need no two-row assumptions. -/
theorem exists_law (w : Perm → ℝ) (mass : ∑ s, w s = 1)
    (flat : ∀ i a : Fin 4, (∑ s : Perm, if s i = a then w s else 0) = 1 / 4)
    (bound : ∀ s, w s ≤ 1 / 16) :
    ∃ p : Perm → ℝ, (∀ s, 0 ≤ p s) ∧ (∑ s, p s = 1) ∧
      ∀ I J : Finset (Fin 4), (∑ s : Perm, if I.image s = J then p s else 0) =
        ∑ s : Perm, if I.image s = J then w s else 0 := by
  classical
  let p (s : Perm) := (∑ u : Perm, (kernel s u : ℝ) * w u) / 8
  have hpos (s : Perm) : 0 ≤ p s := by
    have hc : (∑ u : Perm, if agreements s u = 1 then (1 : ℝ) else 0) = 8 := by
      exact_mod_cast eight s
    have hbound : (∑ u : Perm, if agreements s u = 1 then w u else 0) ≤ 1 / 2 := by
      calc
        _ ≤ ∑ u : Perm, (if agreements s u = 1 then (1 : ℝ) else 0) * (1 / 16) := by
          apply Finset.sum_le_sum
          intro u _
          by_cases h : agreements s u = 1
          · simpa only [if_pos h, one_mul] using bound u
          · simp [h]
        _ = _ := by rw [← Finset.sum_mul, hc]; norm_num
    have hsum : (∑ u : Perm, ∑ i : Fin 4, (if u i = s i then w u else 0)) = 1 := by
      rw [Finset.sum_comm]
      norm_num [flat]
    have form (u : Perm) : (kernel s u : ℝ) * w u =
        (∑ i : Fin 4, if u i = s i then w u else 0) -
          2 * (if agreements s u = 1 then w u else 0) := by
      simp only [kernel, Int.cast_sub, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, sub_mul, Finset.sum_mul, ite_mul, mul_ite, one_mul, zero_mul, mul_zero]
    apply div_nonneg _ (by norm_num)
    simp_rw [form]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    linarith
  have hblock (I J : Finset (Fin 4)) :
      (∑ s : Perm, if I.image s = J then p s else 0) =
        ∑ s : Perm, if I.image s = J then w s else 0 := by
    have entry (s : Perm) : (if I.image s = J then p s else 0) =
        (∑ u : Perm, ((if I.image s = J then kernel s u else 0 : ℤ) : ℝ) * w u) / 8 := by
      by_cases h : I.image s = J <;> simp [p, h]
    simp_rw [entry]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← Int.cast_sum, preserves_block]
    rw [div_eq_iff (by norm_num : (8 : ℝ) ≠ 0), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    split <;> simp [mul_comm]
  have hm := hblock ∅ ∅
  exact ⟨p, hpos, by simpa [mass] using hm, hblock⟩

private theorem regroup (v : Perm → ℝ) (I : Finset (Fin 4)) (F : Finset (Fin 4) → ℂ) :
    (∑ s : Perm, v s • F (I.image s)) =
      ∑ J : Finset (Fin 4), (∑ s : Perm, if I.image s = J then v s else 0) • F J := by
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp [ite_smul]

/-- For four flat rows, the conclusion of the H2 support test holds for every ordered
triple and every choice of nodes. The row labels are fixed before the nodes. -/
theorem unitary_support (U : unitary (Matrix (Fin 4) (Fin 4) ℂ))
    (hf : ∀ i a, Complex.normSq (U.val i a) = 1 / 4)
    (i j l : Fin 4) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (c : Fin 4 → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (s : Perm) :
    let w := OMA.MDO4.weight U
    let V (u : Perm) : ℂ × ℂ :=
      let P := c (u i) * (1 + c (u j))
      (P, P * c (u l))
    (∀ u, f (V u) ≤ f (V s)) → ∑ u, w u * f (V u) ≤ f (V s) := by
  classical
  intro w V hs
  have flat (r a : Fin 4) : (∑ u : Perm, if u r = a then w u else 0) = 1 / 4 :=
    (OMA.MDO4.rowMarginal_eq_normSq U r a).trans (hf r a)
  have mass : ∑ u, w u = 1 := by
    calc
      _ = ∑ u : Perm, ∑ a : Fin 4, if u 0 = a then w u else 0 := by simp
      _ = _ := by rw [Finset.sum_comm]; norm_num [flat]
  have bound (u : Perm) : w u ≤ 1 / 16 := by
    have h := OMA.MDO4.weight_sq_le_prod_normSq U u
    simp only [hf, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    change w u ^ 2 ≤ (1 / 4) ^ 4 at h
    nlinarith [sq_nonneg (w u - 1 / 16)]
  obtain ⟨p,hp,hp1,hblocks⟩ := exists_law w mass flat bound
  let m (I : Finset (Fin 4)) (u : Perm) := ∏ a ∈ I, c (u a)
  have mono (I : Finset (Fin 4)) : (∑ u, w u • m I u) = ∑ u, p u • m I u := by
    have hv (u : Perm) : m I u = ∏ a ∈ I.image u, c a := by
      rw [Finset.prod_image u.injective.injOn]
    simp_rw [hv]
    rw [regroup w I (fun J => ∏ a ∈ J, c a), regroup p I (fun J => ∏ a ∈ J, c a)]
    simp_rw [hblocks]
  have first (u : Perm) : (V u).1 = m {i} u + m {i,j} u := by
    simp [V,m,hij,mul_add]
  have second (u : Perm) : (V u).2 = m {i,l} u + m {i,j,l} u := by
    simp [V,m,hij,hil,hjl,add_mul,mul_add,mul_assoc]
  have vec : (∑ u, w u • V u) = ∑ u, p u • V u := by
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_fst, first, smul_add, Finset.sum_add_distrib, mono]
    · simp only [Prod.snd_sum, Prod.smul_snd, second, smul_add, Finset.sum_add_distrib, mono]
  have eq := congrArg f vec
  simp only [map_sum, map_smul, smul_eq_mul] at eq
  calc
    _ = ∑ u, p u * f (V u) := eq
    _ ≤ ∑ u, p u * f (V s) := Finset.sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_left (hs u) (hp u)
    _ = _ := by rw [← Finset.sum_mul, hp1, one_mul]

end OMA.MDO4.Flat
