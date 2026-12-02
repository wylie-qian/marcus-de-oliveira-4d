import Mathlib

/-! The complete complex score differences determine the finite spectral data. -/

namespace OMA.MDO4.ContactFiber

abbrev Indices := Fin 4

noncomputable def value (c : Indices → ℂ) (α β : ℂ) (i j k : Indices) : ℂ :=
  c i * (1 + c j) * (α + β * c k)

theorem swap_last_rows (c : Indices → ℂ) (α β : ℂ) (i j k : Indices) :
    value c α β i j k - value c α β i k j = (α - β) * c i * (c j - c k) := by
  unfold value
  ring

theorem swap_first_last (c : Indices → ℂ) (α β : ℂ) (i j k : Indices) :
    value c α β j i k - value c α β k i j = α * (1 + c i) * (c j - c k) := by
  unfold value
  ring

theorem swap_with_omitted (c : Indices → ℂ) (α β : ℂ) (i j k l : Indices) :
    value c α β i j k - value c α β i j l = β * c i * (1 + c j) * (c k - c l) := by
  unfold value
  ring

private theorem two_outside : ∀ i j : Indices, i ≠ j →
    ∃ k l : Indices, k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j := by decide

private theorem pair_away : ∀ i : Indices, ∃ j k : Indices, j ≠ k ∧ i ≠ j ∧ i ≠ k := by decide

private theorem exists_nonzero_away (a : Indices → ℂ) (ha : Function.Injective a) (i : Indices) :
    ∃ j : Indices, j ≠ i ∧ a j ≠ 0 := by
  obtain ⟨j, k, h, hij, hik⟩ := pair_away i
  by_cases hj : a j = 0
  · exact ⟨k, hik.symm, fun hk => h (ha (hj.trans hk.symm))⟩
  · exact ⟨j, hij.symm, hj⟩

private theorem add_one_injective {c : Indices → ℂ} (hc : Function.Injective c) :
    Function.Injective (fun i => 1 + c i) := by
  intro i j h
  exact hc (add_left_cancel h)

private theorem coefficient_eq (a c : Indices → ℂ) (ha : Function.Injective a)
    (hc : Function.Injective c) (u v : ℂ) (h : ∀ i j k : Indices,
      i ≠ j → i ≠ k → j ≠ k → u * a i * (c j - c k) = v * a i * (c j - c k)) : u = v := by
  obtain ⟨i, _, hai⟩ := exists_nonzero_away a ha 0
  obtain ⟨j, k, hjk, hij, hik⟩ := pair_away i
  exact mul_right_cancel₀ hai (mul_right_cancel₀ (sub_ne_zero.mpr (hc.ne hjk)) (h i j k hij hik hjk))

private theorem recover_vector (a b c d : Indices → ℂ) (ha : Function.Injective a)
    (hc : Function.Injective c) (u v : ℂ) (hu : u ≠ 0) (h : ∀ i j k : Indices,
      i ≠ j → i ≠ k → j ≠ k → u * a i * (c j - c k) = v * b i * (d j - d k)) :
    Function.Injective d ∧ v ≠ 0 ∧ ∃ t : ℂ, t ≠ 0 ∧ ∀ i, b i = t * a i := by
  have hnonzero (j k : Indices) (hjk : j ≠ k) : v ≠ 0 ∧ d j - d k ≠ 0 := by
    obtain ⟨i, l, hil, hij, hik, hlj, hlk⟩ := two_outside j k hjk
    have hex : ∃ r : Indices, r ≠ j ∧ r ≠ k ∧ a r ≠ 0 := by
      by_cases hai : a i = 0
      · exact ⟨l, hlj, hlk, fun hl => hil (ha (hai.trans hl.symm))⟩
      · exact ⟨i, hij, hik, hai⟩
    obtain ⟨r, hrj, hrk, har⟩ := hex
    have he := h r j k hrj hrk hjk
    have hp : v * b r * (d j - d k) ≠ 0 := by
      rw [← he]
      exact mul_ne_zero (mul_ne_zero hu har) (sub_ne_zero.mpr (hc.ne hjk))
    exact ⟨fun hv => hp (by simp [hv]), fun hv => hp (by simp [hv])⟩
  have hd : Function.Injective d := by
    intro j k he
    by_contra hjk
    exact (hnonzero j k hjk).2 (sub_eq_zero.mpr he)
  have hv := (hnonzero 0 1 (by decide)).1
  obtain ⟨o, _, hao⟩ := exists_nonzero_away a ha 0
  have hbo : b o ≠ 0 := by
    obtain ⟨j, k, hjk, hoj, hok⟩ := pair_away o
    intro hb
    have he := h o j k hoj hok hjk
    rw [hb, mul_zero, zero_mul] at he
    exact (mul_ne_zero (mul_ne_zero hu hao) (sub_ne_zero.mpr (hc.ne hjk))) he
  refine ⟨hd, hv, b o / a o, div_ne_zero hbo hao, fun i => ?_⟩
  by_cases hio : i = o
  · subst i
    exact (div_mul_cancel₀ _ hao).symm
  obtain ⟨j, k, hjk, hji, hjo, hki, hko⟩ := two_outside i o hio
  have hi := h i j k hji.symm hki.symm hjk
  have ho := h o j k hjo.symm hko.symm hjk
  have hh : v * (d j - d k) * (b i * a o - b o * a i) = 0 := by
    linear_combination a i * ho - a o * hi
  have he := (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hv (hnonzero j k hjk).2)
  field_simp [hao]
  exact sub_eq_zero.mp he

/-- A complete matching difference function has a singleton fibre at every
distinct-node, nonzero-functional input. The other input may have repeats. -/
theorem differences_determine_spectrum (c d : Indices → ℂ) (hc : Function.Injective c)
    (α β α' β' : ℂ) (hnz : α ≠ 0 ∨ β ≠ 0)
    (h : ∀ i j k i' j' k' : Indices, i ≠ j → i ≠ k → j ≠ k →
      i' ≠ j' → i' ≠ k' → j' ≠ k' →
      value c α β i j k - value c α β i' j' k' =
        value d α' β' i j k - value d α' β' i' j' k') :
    c = d ∧ α = α' ∧ β = β' := by
  have h₁ (i j k : Indices) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      (α - β) * c i * (c j - c k) = (α' - β') * d i * (d j - d k) := by
    simpa only [swap_last_rows] using h i j k i k j hij hik hjk hik hij hjk.symm
  have h₂ (i j k : Indices) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      α * (1 + c i) * (c j - c k) = α' * (1 + d i) * (d j - d k) := by
    simpa only [swap_first_last] using h j i k k i j hij.symm hjk hik hik.symm hjk.symm hij
  have h₃ (i j k l : Indices) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (hil : i ≠ l) (hjl : j ≠ l) :
      β * c i * (1 + c j) * (c k - c l) = β' * d i * (1 + d j) * (d k - d l) := by
    simpa only [swap_with_omitted] using h i j k i j l hij hik hjk hij hil hjl
  have hc₁ := add_one_injective hc
  have hcd : c = d := by
    by_cases hα : α = 0
    · have hβ : β ≠ 0 := hnz.resolve_left (not_not.mpr hα)
      have hΔ : α - β ≠ 0 := by simpa [hα] using hβ
      obtain ⟨hd, _, t, ht, ht0⟩ := recover_vector c d c d hc hc _ _ hΔ h₁
      have hα' : α' = 0 := by
        apply coefficient_eq (fun i => 1 + d i) d (add_one_injective hd) hd α' 0
        intro i j k hij hik hjk
        simpa [hα] using (h₂ i j k hij hik hjk).symm
      have hcoeff : β = β' * t^2 := by
        apply coefficient_eq c c hc hc β (β' * t^2)
        intro i j k hij hik hjk
        have he := h₁ i j k hij hik hjk
        simp only [hα, hα', zero_sub, ht0] at he
        linear_combination -he
      funext j
      obtain ⟨i, hij, hci⟩ := exists_nonzero_away c hc j
      obtain ⟨k, l, hkl, hki, hkj, hli, hlj⟩ := two_outside i j hij
      have he := h₃ i j k l hij hki.symm hkj.symm hli.symm hlj.symm
      rw [ht0 i, ht0 k, ht0 l] at he
      have hs : (β * c i * (c k - c l)) * (c j - d j) = 0 := by
        linear_combination he - (c i * (1 + d j) * (c k - c l)) * hcoeff
      exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left
        (mul_ne_zero (mul_ne_zero hβ hci) (sub_ne_zero.mpr (hc.ne hkl))))
    · by_cases hΔ : α - β = 0
      · have hβ : β = α := (sub_eq_zero.mp hΔ).symm
        obtain ⟨hd, _, t, ht, ht0⟩ := recover_vector (fun i => 1 + c i) (fun i => 1 + d i)
          c d hc₁ hc _ _ hα h₂
        have hΔ' : α' - β' = 0 := by
          apply coefficient_eq d d hd hd (α' - β') 0
          intro i j k hij hik hjk
          simpa [hΔ] using (h₁ i j k hij hik hjk).symm
        have hβ' : β' = α' := (sub_eq_zero.mp hΔ').symm
        have hdiff (j k : Indices) : d j - d k = t * (c j - c k) := by
          linear_combination ht0 j - ht0 k
        have hcoeff : α = α' * t^2 := by
          apply coefficient_eq (fun i => 1 + c i) c hc₁ hc α (α' * t^2)
          intro i j k hij hik hjk
          have he := h₂ i j k hij hik hjk
          rw [ht0 i, hdiff j k] at he
          linear_combination he
        funext i
        obtain ⟨j, hji, hcj⟩ := exists_nonzero_away (fun j => 1 + c j) hc₁ i
        obtain ⟨k, l, hkl, hki, hkj, hli, hlj⟩ := two_outside i j hji.symm
        have he := h₃ i j k l hji.symm hki.symm hkj.symm hli.symm hlj.symm
        rw [hβ, hβ', ht0 j, hdiff k l] at he
        have hs : (α * (1 + c j) * (c k - c l)) * (c i - d i) = 0 := by
          linear_combination he - (d i * (1 + c j) * (c k - c l)) * hcoeff
        exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left
          (mul_ne_zero (mul_ne_zero hα hcj) (sub_ne_zero.mpr (hc.ne hkl))))
      · obtain ⟨_, _, t, _, ht⟩ := recover_vector c d c d hc hc _ _ hΔ h₁
        obtain ⟨_, _, u, _, hu⟩ := recover_vector (fun i => 1 + c i) (fun i => 1 + d i)
          c d hc₁ hc _ _ hα h₂
        have heq : (t - u) * (c 0 - c 1) = 0 := by
          linear_combination hu 0 - hu 1 - ht 0 + ht 1
        have htu : t = u := sub_eq_zero.mp
          ((mul_eq_zero.mp heq).resolve_right (sub_ne_zero.mpr (hc.ne (by decide))))
        have hu1 : u = 1 := by
          have hh := ht 0
          rw [htu] at hh
          linear_combination hh - hu 0
        funext i
        simpa [htu, hu1] using (ht i).symm
  subst d
  have hα' := coefficient_eq (fun i => 1 + c i) c hc₁ hc α α' h₂
  have hΔ' := coefficient_eq c c hc hc (α - β) (α' - β') h₁
  refine ⟨rfl, hα', ?_⟩
  linear_combination hα' - hΔ'

noncomputable def matchingScore (c : Indices → ℂ) (α β : ℂ) (σ : Equiv.Perm Indices) : ℂ :=
  value c α β (σ 0) (σ 1) (σ 2)

set_option maxRecDepth 8192 in
private theorem realize_assignment : ∀ i j k : Indices, i ≠ j → i ≠ k → j ≠ k →
    ∃ σ : Equiv.Perm Indices, σ 0 = i ∧ σ 1 = j ∧ σ 2 = k := by decide

/-- The complete differences of the 24 complex permutation scores recover all
six parameters, even if the proposed second data set has repeated nodes. -/
theorem matching_differences_determine_spectrum (c d : Indices → ℂ) (hc : Function.Injective c)
    (α β α' β' : ℂ) (hnz : α ≠ 0 ∨ β ≠ 0)
    (h : ∀ σ τ : Equiv.Perm Indices,
      matchingScore c α β σ - matchingScore c α β τ =
        matchingScore d α' β' σ - matchingScore d α' β' τ) :
    c = d ∧ α = α' ∧ β = β' := by
  apply differences_determine_spectrum c d hc α β α' β' hnz
  intro i j k l m n hij hik hjk hlm hln hmn
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := realize_assignment i j k hij hik hjk
  obtain ⟨τ, hτ0, hτ1, hτ2⟩ := realize_assignment l m n hlm hln hmn
  simpa only [matchingScore, hσ0, hσ1, hσ2, hτ0, hτ1, hτ2] using h σ τ

end OMA.MDO4.ContactFiber
