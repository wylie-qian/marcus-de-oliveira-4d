import MDO4.DenseNodes
import MDO4.PairMarginal

/-! When all but two columns share a node, the full lifted support bound holds
for every fixed ordered triple of distinct rows. -/

namespace OMA.MDO4.Repeated

open scoped BigOperators
open DenseNodes

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem fiber_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (w : α → ℝ) (p : α → β) (f : β → ℝ) :
    (∑ a, w a * f (p a)) = ∑ b, (∑ a, if p a = b then w a else 0) * f b := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem image_mass_nonnegative (U : unitary (Matrix n n ℂ)) (I J : Finset n) :
    0 ≤ ∑ σ : Equiv.Perm n, if I.image σ = J then weight U σ else 0 := by
  by_cases h : I.card = J.card
  · rw [blockMarginal_eq_normSq_det U I J I.equivFin.symm (Finset.equivFinOfCardEq h.symm).symm]
    exact Complex.normSq_nonneg _
  · have hn (σ : Equiv.Perm n) : I.image σ ≠ J := by
      intro he
      apply h
      simpa only [Finset.card_image_of_injective I σ.injective] using congrArg Finset.card he
    simp [hn]

omit [Fintype n] in
private theorem preimage_mem (σ : Equiv.Perm n) (a : n) (S : Finset n) :
    σ.symm a ∈ S ↔ a ∈ S.image σ := by
  constructor
  · intro h
    exact Finset.mem_image.mpr ⟨σ.symm a, h, σ.apply_symm_apply a⟩
  · intro h
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
    simpa using hr

/-- The mass of an oriented cut between the preimages of two columns is nonnegative. -/
theorem inverse_cut_nonnegative (U : unitary (Matrix n n ℂ)) (a b : n) (S : Finset n) :
    0 ≤ ∑ σ : Equiv.Perm n, if σ.symm a ∈ S ∧ σ.symm b ∉ S then weight U σ else 0 := by
  let f (J : Finset n) : ℝ := if a ∈ J ∧ b ∉ J then 1 else 0
  have h : 0 ≤ ∑ σ : Equiv.Perm n, weight U σ * f (S.image σ) := by
    rw [fiber_sum]
    exact Finset.sum_nonneg fun J _ => mul_nonneg (image_mass_nonnegative U S J)
      (by unfold f; split <;> norm_num)
  simpa only [f, ← preimage_mem, mul_ite, mul_one, mul_zero] using h

/-- The two-column subset mass is dominated by the one-column subset mass. -/
theorem inverse_subset_domination (U : unitary (Matrix n n ℂ)) (a b : n) (S : Finset n) :
    (∑ σ : Equiv.Perm n, if σ.symm a ∈ S ∧ σ.symm b ∈ S then weight U σ else 0) ≤
      ∑ σ : Equiv.Perm n, if σ.symm a ∈ S then weight U σ else 0 := by
  apply sub_nonneg.mp
  rw [← Finset.sum_sub_distrib]
  refine (inverse_cut_nonnegative U a b S).trans_eq ?_
  apply Finset.sum_congr rfl
  intro σ _
  by_cases ha : σ.symm a ∈ S <;> by_cases hb : σ.symm b ∈ S <;> simp [ha, hb]

/-- Nonnegative cut masses give nonnegative mass against the positive part of any
score difference. The level-set induction follows the proof of the first reduction's H1. -/
theorem pospart_nonnegative_of_cut {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (w : α → ℝ) (x y : α → β)
    (hcut : ∀ K : Finset β, 0 ≤ ∑ a : α, if x a ∈ K ∧ y a ∉ K then w a else 0)
    (f : β → ℝ) : 0 ≤ ∑ a : α, w a * max 0 (f (x a) - f (y a)) := by
  classical
  have aux (V : Finset ℝ) : ∀ g : β → ℝ, (∀ b, g b ∈ V) →
      0 ≤ ∑ a : α, w a * max 0 (g (x a) - g (y a)) := by
    refine Finset.eraseInduction (p := fun V => ∀ g : β → ℝ, (∀ b, g b ∈ V) →
      0 ≤ ∑ a : α, w a * max 0 (g (x a) - g (y a))) ?_ V
    intro V ih g hg
    by_cases hV : V.Nonempty
    · let m := V.max' hV
      have hm : m ∈ V := V.max'_mem hV
      by_cases hE : (V.erase m).Nonempty
      · let m' := (V.erase m).max' hE
        have hm' : m' ∈ V.erase m := (V.erase m).max'_mem hE
        have hle : m' ≤ m := V.le_max' _ (Finset.mem_of_mem_erase hm')
        have hlt (b : β) (hb : g b ≠ m) : g b ≤ m' :=
          (V.erase m).le_max' _ (Finset.mem_erase.mpr ⟨hb, hg b⟩)
        let lower (b : β) : ℝ := if g b = m then m' else g b
        have hlower (b : β) : lower b ∈ V.erase m := by
          by_cases hb : g b = m
          · simpa [lower, hb] using hm'
          · simpa [lower, hb] using Finset.mem_erase.mpr ⟨hb, hg b⟩
        let K := Finset.univ.filter fun b : β => g b = m
        have term (a : α) : max 0 (g (x a) - g (y a)) =
            max 0 (lower (x a) - lower (y a)) +
              (if x a ∈ K ∧ y a ∉ K then m - m' else 0) := by
          by_cases hx : g (x a) = m <;> by_cases hy : g (y a) = m
          · simp [lower, K, hx, hy]
          · have h := hlt _ hy
            rw [hx]
            simp [lower, K, hx, hy, max_eq_right (sub_nonneg.mpr h),
              max_eq_right (sub_nonneg.mpr (h.trans hle))]
          · have h := hlt _ hx
            rw [hy]
            simp [lower, K, hx, hy, max_eq_left (sub_nonpos.mpr h),
              max_eq_left (sub_nonpos.mpr (h.trans hle))]
          · simp [lower, K, hx, hy]
        have hsum : (∑ a : α, w a * max 0 (g (x a) - g (y a))) =
            (∑ a : α, w a * max 0 (lower (x a) - lower (y a))) +
              (m - m') * ∑ a : α, if x a ∈ K ∧ y a ∉ K then w a else 0 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro a _
          rw [term a]
          split_ifs <;> ring
        rw [hsum]
        exact add_nonneg (ih m hm lower hlower) (mul_nonneg (sub_nonneg.mpr hle) (hcut K))
      · have hconst (b : β) : g b = m := by
          by_contra hne
          exact hE ⟨g b, Finset.mem_erase.mpr ⟨hne, hg b⟩⟩
        simp [hconst]
    · have hzero : (∑ a : α, w a * max 0 (g (x a) - g (y a))) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        exact (hV ⟨g (x a), hg (x a)⟩).elim
      simp [hzero]
  exact aux (Finset.univ.image f) f (fun b => Finset.mem_image_of_mem _ (Finset.mem_univ b))

private noncomputable def rowVertex (i j l : n) (x : n → ℂ) : ℂ × ℂ :=
  let P := x i * (1 + x j)
  (P, P * x l)

private def oneNode (a : n) (base u : ℂ) (r : n) : ℂ := if r = a then u else base

private def twoNodes (a b : n) (base u v : ℂ) (r : n) : ℂ :=
  if r = a then u else if r = b then v else base

omit [Fintype n] in
private theorem vertex_exchange (i j l : n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (a b : n) (_hab : a ≠ b) (base u v : ℂ) :
    rowVertex i j l (twoNodes a b base u v) - rowVertex i j l (twoNodes b a base u v) =
      (rowVertex i j l (oneNode a base u) - rowVertex i j l (oneNode a base v)) -
        (rowVertex i j l (oneNode b base u) - rowVertex i j l (oneNode b base v)) := by
  apply Prod.ext <;>
    dsimp only [rowVertex, oneNode, twoNodes, Prod.fst_sub, Prod.snd_sub] <;>
    split_ifs <;> simp_all <;> ring

omit [Fintype n] in
private theorem pair_eq_iff {a b c d : n} (hab : a ≠ b) :
    ({a, b} : Finset n) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a ∈ ({c, d} : Finset n) := h ▸ (by simp)
    have hb : b ∈ ({c, d} : Finset n) := h ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> grind
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm _ _

omit [Fintype n] in
private theorem inverse_image_iff (σ : Equiv.Perm n) (I J : Finset n) :
    I.image σ.symm = J ↔ J.image σ = I := by
  constructor
  · intro h
    rw [← h, Finset.image_image]
    simp [Function.comp_def]
  · intro h
    rw [← h, Finset.image_image]
    simp [Function.comp_def]

/-- If the nodes outside two columns are equal, every ordered triple of distinct
rows has the full lifted support bound. -/
theorem support_of_two_exceptional_columns (U : unitary (Matrix n n ℂ))
    (i j l : n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (c : n → ℂ)
    (β γ : n) (hβγ : β ≠ γ) (base : ℂ) (hbase : ∀ r, r ≠ β → r ≠ γ → c r = base)
    (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) : HasSupport (weight U) i j l c f := by
  classical
  let x (σ : Equiv.Perm n) := σ.symm β
  let y (σ : Equiv.Perm n) := σ.symm γ
  let p (σ : Equiv.Perm n) : Finset n := {x σ, y σ}
  let V (σ : Equiv.Perm n) := f (liftedVertex i j l c σ)
  let H (a b : n) := f (rowVertex i j l (twoNodes a b base (c β) (c γ)))
  let d (a : n) := f (rowVertex i j l (oneNode a base (c β))) -
    f (rowVertex i j l (oneNode a base (c γ)))
  let M (σ : Equiv.Perm n) := max (H (x σ) (y σ)) (H (y σ) (x σ))
  have hxy (σ : Equiv.Perm n) : x σ ≠ y σ := fun h => hβγ (σ.symm.injective h)
  have hV (σ : Equiv.Perm n) : V σ = H (x σ) (y σ) := by
    have hv (r : n) : c (σ r) = twoNodes (x σ) (y σ) base (c β) (c γ) r := by
      simp only [x, y, twoNodes, Equiv.eq_symm_apply]
      split_ifs with hβ hγ
      · rw [hβ]
      · rw [hγ]
      · exact hbase _ hβ hγ
    exact congrArg (fun z : n → ℂ => f (rowVertex i j l z)) (funext hv)
  have hswap (σ : Equiv.Perm n) :
      M σ = max (V σ) (V (Equiv.swap β γ * σ)) := by
    have hx : x (Equiv.swap β γ * σ) = y σ := by
      apply (Equiv.swap β γ * σ).symm_apply_eq.mpr
      simp [Equiv.Perm.mul_apply, y]
    have hy : y (Equiv.swap β γ * σ) = x σ := by
      apply (Equiv.swap β γ * σ).symm_apply_eq.mpr
      simp [Equiv.Perm.mul_apply, x]
    simp only [M, hV, hx, hy]
  have hconst {σ τ : Equiv.Perm n} (he : p σ = p τ) : M σ = M τ := by
    rcases (pair_eq_iff (hxy σ)).mp he with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · simp [M, hx, hy]
    · simp [M, hx, hy, max_comm]
  have hp (J : Finset n) : 0 ≤ ∑ σ : Equiv.Perm n, if p σ = J then weight U σ else 0 := by
    have h (σ : Equiv.Perm n) : p σ = J ↔ J.image σ = {β, γ} := by
      simpa only [p, x, y, Finset.image_insert, Finset.image_singleton] using
        inverse_image_iff σ {β, γ} J
    simpa only [h] using image_mass_nonnegative U J {β, γ}
  obtain ⟨s, _, hs⟩ := Finset.univ.exists_max_image V Finset.univ_nonempty
  have hmax (σ : Equiv.Perm n) : M σ ≤ V s := by
    rw [hswap]
    exact max_le (hs _ (Finset.mem_univ _)) (hs _ (Finset.mem_univ _))
  let g (J : Finset n) := if h : ∃ σ, p σ = J then V s - M (Classical.choose h) else 0
  have hg (J : Finset n) : 0 ≤ g J := by
    unfold g
    split
    · exact sub_nonneg.mpr (hmax _)
    · exact le_rfl
  have hg_apply (σ : Equiv.Perm n) : g (p σ) = V s - M σ := by
    have h : ∃ τ, p τ = p σ := ⟨σ, rfl⟩
    unfold g
    rw [dif_pos h, hconst (Classical.choose_spec h)]
  have hM_nonneg : 0 ≤ ∑ σ, weight U σ * (V s - M σ) := by
    simp_rw [← hg_apply]
    rw [fiber_sum]
    exact Finset.sum_nonneg fun J _ => mul_nonneg (hp J) (hg J)
  have hmass : (∑ σ, weight U σ) = 1 :=
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U
  have hM_le : (∑ σ, weight U σ * M σ) ≤ V s := by
    simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul, sub_nonneg]
      using hM_nonneg
  have hdiff (σ : Equiv.Perm n) : M σ - V σ = max 0 (d (y σ) - d (x σ)) := by
    have he : H (x σ) (y σ) - H (y σ) (x σ) = d (x σ) - d (y σ) := by
      simpa only [H, d, map_sub] using congrArg f
        (vertex_exchange i j l hij hil hjl (x σ) (y σ) (hxy σ) base (c β) (c γ))
    have he' : H (y σ) (x σ) - H (x σ) (y σ) = d (y σ) - d (x σ) := by linarith
    simp only [M, hV]
    rw [← max_sub_sub_right, sub_self, he']
  have hV_le : (∑ σ, weight U σ * V σ) ≤ ∑ σ, weight U σ * M σ := by
    have hpos := pospart_nonnegative_of_cut (weight U) y x
      (fun S => inverse_cut_nonnegative U γ β S) d
    simpa only [← hdiff, mul_sub, Finset.sum_sub_distrib, sub_nonneg] using hpos
  exact ⟨s, hV_le.trans hM_le⟩

/-- A repeated pair among the four nodes suffices for the full lifted support bound. -/
theorem support_of_repeated_nodes (hn : Fintype.card n = 4) (U : unitary (Matrix n n ℂ))
    (i j l : n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (c : n → ℂ)
    (a b : n) (hab : a ≠ b) (he : c a = c b) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) :
    HasSupport (weight U) i j l c f := by
  let S := Finset.univ \ ({a, b} : Finset n)
  have hcard : S.card = 2 := by
    change (Finset.univ \ ({a, b} : Finset n)).card = 2
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn,
      Finset.card_pair hab]
  obtain ⟨β, γ, hβγ, hS⟩ := Finset.card_eq_two.mp hcard
  apply support_of_two_exceptional_columns U i j l hij hil hjl c β γ hβγ (c a) _ f
  intro r hβ hγ
  have hr : r ∉ S := by simp [hS, hβ, hγ]
  by_cases ha : r = a
  · rw [ha]
  · have hb : r = b := by simpa [S, ha] using hr
    rw [hb, ← he]

end OMA.MDO4.Repeated
