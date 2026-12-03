import MDO4.MergedH1
import MDO4.Repeated

/-! The local verification script compiles the unchanged, accepted H1 proof as
`MDO4.MergedH1`. This checks the composition without postulating H2. -/

namespace OMA.MDO4
open scoped BigOperators

theorem four_of_remaining_H2
    (h : R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2) :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1 :=
  R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.main OMA.MDO4.acceptedProjectionH1 h

/-- Conversely, the four-dimensional parent controls every fixed ordered triple for
each unitary, even if the deleted row in the parent's witness is a different row. -/
theorem support_of_four
    (four : R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1)
    {n : Type} [Fintype n] [DecidableEq n] (hn : Fintype.card n = 4)
    (U : unitary (Matrix n n ℂ)) (i j l : n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (c : n → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (s : Equiv.Perm n) (hf : ∃ q : ℂ, f (0,q) ≠ 0) :
    let V (u : Equiv.Perm n) : ℂ × ℂ :=
      let P := c (u i) * (1 + c (u j))
      (P, P * c (u l))
    (∀ u, f (V u) ≤ f (V s)) → (∑ u, weight U u * f (V u)) ≤ f (V s) := by
  classical
  intro V hs
  obtain ⟨k,hk⟩ := four n hn U
  have hsize : 0 < (Finset.univ.erase k).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hn]
    decide
  have full := R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.hull_of_one_erased_row
    (weight U) k (R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.hull_of_real_support
      (weight U) _ hsize hk)
  obtain ⟨d,g,hg⟩ :=
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.factor_support f hf
  let A (r : n) : ℂ := if r = i then 0 else if r = j then 1 else d
  let T : Finset n := {i,j,l}
  let z (u : Equiv.Perm n) := ∏ r ∈ T, (A r + c (u r))
  have heval (u : Equiv.Perm n) : g (z u) = f (V u) := by
    rw [show f (V u) = g (d * (c (u i) * (1 + c (u j))) +
      (c (u i) * (1 + c (u j))) * c (u l)) from hg _ _]
    congr 1
    simp [z,T,A,hij,hil,hjl,Ne.symm hij,Ne.symm hil,Ne.symm hjl]
    ring
  have hz : (∑ u, weight U u • z u) ∈ convexHull ℝ (Set.range z) :=
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.retained_of_full
      (weight U) full A c T
  have hsub : Set.range z ⊆ {x | g x ≤ f (V s)} := by
    rintro _ ⟨u,rfl⟩
    exact (heval u).trans_le (hs u)
  have h : g (∑ u, weight U u • z u) ≤ f (V s) :=
    convexHull_min hsub (convex_halfSpace_le g.isLinear _) hz
  simpa only [map_sum, map_smul, smul_eq_mul, heval] using h

/-- The original H2 with both face hypotheses is equivalent to the four-dimensional
parent in the presence of the merged H1 proof. -/
theorem remaining_H2_iff_four :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 ↔
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1 := by
  refine ⟨four_of_remaining_H2, ?_⟩
  intro four n _ _ hn U
  let e := Fintype.equivFinOfCardEq hn
  refine ⟨e.symm 3, e.symm 0, e.symm 1, e.symm 2, ?_, ?_, ?_, ?_, ?_⟩
  · ext r
    obtain ⟨q,rfl⟩ := e.symm.surjective r
    fin_cases q <;> simp
  · exact fun h => (by decide : (0 : Fin 4) ≠ 1) (e.symm.injective h)
  · exact fun h => (by decide : (0 : Fin 4) ≠ 2) (e.symm.injective h)
  · exact fun h => (by decide : (1 : Fin 4) ≠ 2) (e.symm.injective h)
  · intro c f s w V hf hmax _ _
    exact support_of_four four hn U (e.symm 0) (e.symm 1) (e.symm 2)
      (by simp) (by simp) (by simp) c f s hf hmax

/-- On every ordered triple fixed in advance, signed support for four distinct
Gaussian rational nodes and rational functional coordinates is necessary and sufficient. -/
theorem remaining_H2_iff_rational_support :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 ↔
    ∀ (n : Type) [Fintype n] [DecidableEq n], Fintype.card n = 4 →
      ∀ (U : unitary (Matrix n n ℂ)) (i j l : n), i ≠ j → i ≠ l → j ≠ l →
        ∀ (q : n → ℚ × ℚ), Function.Injective q → ∀ a : Fin 4 → ℚ, DenseNodes.HasSupport (weight U) i j l
          (DenseNodes.gaussianNodes q) (DenseNodes.coordinateFunctional (fun k => a k)) := by
  classical
  constructor
  · intro h n _ _ hn U i j l hij hil hjl q _ a
    let c := DenseNodes.gaussianNodes q
    let f := DenseNodes.coordinateFunctional (fun k => (a k : ℝ))
    let V := DenseNodes.liftedVertex i j l c
    obtain ⟨s, _, hs⟩ := Finset.univ.exists_max_image (fun u => f (V u)) Finset.univ_nonempty
    have hmax (u) : f (V u) ≤ f (V s) := hs u (Finset.mem_univ _)
    refine ⟨s, ?_⟩
    by_cases hf : ∃ z : ℂ, f (0,z) ≠ 0
    · exact support_of_four (four_of_remaining_H2 h) hn U i j l hij hil hjl c f s hf hmax
    · let g := f.comp (LinearMap.inl ℝ ℂ ℂ)
      let P (u : Equiv.Perm n) := c (u i) * (1 + c (u j))
      have he (u) : f (V u) = g (P u) := by
        have hz (z : ℂ) : f (0,z) = 0 := not_ne_iff.mp (fun hn => hf ⟨z, hn⟩)
        have decomp : V u = (P u,0) + (0,P u * c (u l)) := by simp [P, V, DenseNodes.liftedVertex]
        rw [decomp, map_add, hz, add_zero]
        rfl
      obtain ⟨T, _, hT, hmean⟩ := OMA.MDO4.acceptedProjectionH1 n hn U i j hij c
      have sub : (T : Set ℂ) ⊆ {z | g z ≤ f (V s)} := by
        intro z hz
        obtain ⟨u, rfl⟩ := hT hz
        exact (he u).ge.trans (hmax u)
      have bound : g (∑ u, weight U u • P u) ≤ f (V s) :=
        convexHull_min sub (convex_halfSpace_le g.isLinear _) hmean
      change (∑ u, weight U u * f (V u)) ≤ f (V s)
      simpa only [he, map_sum, map_smul, smul_eq_mul] using bound
  · intro h
    apply DenseNodes.h2_of_rational_data
    intro n _ _ hn U
    let e := Fintype.equivFinOfCardEq hn
    refine ⟨e.symm 3, e.symm 0, e.symm 1, e.symm 2, ?_, by simp, by simp, by simp, ?_⟩
    · ext r
      obtain ⟨q,rfl⟩ := e.symm.surjective r
      fin_cases q <;> simp
    · intro q a
      by_cases hq : Function.Injective q
      · exact h n hn U _ _ _ (by simp) (by simp) (by simp) q hq a
      · obtain ⟨b, d, he, hbd⟩ := Function.not_injective_iff.mp hq
        apply Repeated.support_of_repeated_nodes hn U _ _ _ (by simp) (by simp) (by simp)
          _ b d hbd _ _
        simp only [DenseNodes.gaussianNodes, he]

end OMA.MDO4
