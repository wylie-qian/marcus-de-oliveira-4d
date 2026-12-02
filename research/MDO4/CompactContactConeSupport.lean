import MDO4.BlockGapCoordinates

/-! A cut certificate needs only containment of positive supports. -/
namespace OMA.MDO4.CompactContactConeSupport

open scoped BigOperators NNReal

section Support

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]

def Feasible (ℓ : ι → V →ₗ[ℝ] ℝ) (s : Finset ι) (x : V) : Prop :=
  ∀ i ∈ s, 0 ≤ ℓ i x

def Supported (ℓ : ι → V →ₗ[ℝ] ℝ) (s : Finset ι) (r x : V) : Prop :=
  ∀ i ∈ s, 0 < ℓ i r → 0 < ℓ i x

omit [DecidableEq ι] in
/-- Subtract a positive multiple of a supported ray up to the first new zero. -/
theorem span_of_supported {κ : Type*} (ℓ : ι → V →ₗ[ℝ] ℝ) (s : Finset ι) (K : Submodule ℝ V)
    (r : κ → V) (hr : ∀ k, r k ∈ K ∧ Feasible ℓ s (r k))
    (choose : ∀ x ∈ K, Feasible ℓ s x → x ≠ 0 →
      ∃ k, (∃ i ∈ s, 0 < ℓ i (r k)) ∧ Supported ℓ s (r k) x)
    {x : V} (hx : x ∈ K) (h : Feasible ℓ s x) : x ∈ Submodule.span ℝ≥0 (Set.range r) := by
  classical
  let supp (v : V) := s.filter fun i => 0 < ℓ i v
  let C := Submodule.span ℝ≥0 (Set.range r)
  suffices hAux : ∀ n : ℕ, ∀ y ∈ K, Feasible ℓ s y → (supp y).card = n → y ∈ C from
    hAux _ x hx h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hyK hy hn
    by_cases hz : y = 0
    · rw [hz]
      exact C.zero_mem
    obtain ⟨k,⟨i,hi,hpi⟩,hcover⟩ := choose y hyK hy hz
    let ratio (j : ι) := ℓ j y / ℓ j (r k)
    have hnonempty : (supp (r k)).Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hpi⟩⟩
    obtain ⟨j,hj,hMin⟩ := Finset.exists_min_image (supp (r k)) ratio hnonempty
    let t := ratio j
    let z := y-t • r k
    have hjs := Finset.mem_filter.mp hj
    have ht : 0 < t := div_pos (hcover j hjs.1 hjs.2) hjs.2
    have hzK : z ∈ K := K.sub_mem hyK (K.smul_mem _ (hr k).1)
    have hzVal (a : ι) : ℓ a z = ℓ a y-t*ℓ a (r k) := by simp [z]
    have hzNonneg : Feasible ℓ s z := by
      intro a ha
      rw [hzVal,sub_nonneg]
      by_cases hp : 0 < ℓ a (r k)
      · exact (le_div_iff₀ hp).mp (hMin a (Finset.mem_filter.mpr ⟨ha,hp⟩))
      · have ha0 : ℓ a (r k) = 0 := le_antisymm (le_of_not_gt hp) ((hr k).2 a ha)
        rw [ha0,mul_zero]
        exact hy a ha
    have hsub : supp z ⊆ supp y := by
      intro a ha
      obtain ⟨haS,haP⟩ := Finset.mem_filter.mp ha
      rw [hzVal] at haP
      exact Finset.mem_filter.mpr ⟨haS,lt_of_le_of_lt (mul_nonneg ht.le ((hr k).2 a haS)) (sub_pos.mp haP)⟩
    have hj0 : ℓ j z = 0 := by
      rw [hzVal,show t = ℓ j y / ℓ j (r k) from rfl,div_mul_cancel₀ _ hjs.2.ne',sub_self]
    have hjmem : j ∈ supp y := Finset.mem_filter.mpr ⟨hjs.1,hcover j hjs.1 hjs.2⟩
    have hjnot : j ∉ supp z := fun hmem => hj0.symm.not_lt (Finset.mem_filter.mp hmem).2
    have hlt : (supp z).card < n := by
      rw [← hn]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub,fun he => hjnot (he.symm ▸ hjmem)⟩)
    have hzmem := ih _ hlt z hzK hzNonneg rfl
    have hrmem : r k ∈ C := Submodule.subset_span (Set.mem_range_self k)
    have hm := C.add_mem hzmem (C.smul_mem (⟨t,ht.le⟩ : ℝ≥0) hrmem)
    change z + t • r k ∈ C at hm
    simpa only [z,sub_add_cancel] using hm

variable {κ η : Type*} [Fintype κ]

private theorem positive_summand (a : κ → ℝ) (h : 0 < ∑ j, a j) : ∃ j, 0 < a j := by
  by_contra! hh
  exact (not_lt_of_ge (Finset.sum_nonpos fun j _ => hh j)) h

/-- Verify a conic cut using only the supports of the surviving rays and of opposite-sign pairs. -/
theorem cut_by_support (ℓ : ι → V →ₗ[ℝ] ℝ) (s : Finset ι) (p : ι) (K : Submodule ℝ V)
    (old : κ → V) (new : η → V)
    (hold : ∀ i, Feasible ℓ s (old i))
    (hspan : ∀ x ∈ K, Feasible ℓ s x → x ∈ Submodule.span ℝ≥0 (Set.range old))
    (hnew : ∀ j, new j ∈ K ∧ Feasible ℓ (insert p s) (new j))
    (hkeep : ∀ i, 0 ≤ ℓ p (old i) → ∃ j, (∃ q ∈ insert p s, 0 < ℓ q (new j)) ∧
      Supported ℓ (insert p s) (new j) (old i))
    (hcross : ∀ a b, 0 < ℓ p (old a) → ℓ p (old b) < 0 →
      ∃ j, (∃ q ∈ insert p s, 0 < ℓ q (new j)) ∧
        ∀ q ∈ insert p s, 0 < ℓ q (new j) → q ∈ s ∧ (0 < ℓ q (old a) ∨ 0 < ℓ q (old b)))
    {x : V} (hx : x ∈ K) (hp : Feasible ℓ (insert p s) x) :
    x ∈ Submodule.span ℝ≥0 (Set.range new) := by
  refine span_of_supported ℓ (insert p s) K new hnew ?_ hx hp
  intro y hyK hy hne
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ≥0).mp
    (hspan y hyK fun q hq => hy q (Finset.mem_insert_of_mem hq))
  have hsum (q : ι) : (∑ i, (c i : ℝ)*ℓ q (old i)) = ℓ q y := by
    simpa only [map_sum, NNReal.smul_def, map_smul, smul_eq_mul] using congrArg (ℓ q) hc
  have hsupport (i : κ) (hi : 0 < (c i : ℝ)) : Supported ℓ s (old i) y := by
    intro q hq hn
    rw [← hsum]
    exact (mul_pos hi hn).trans_le (Finset.single_le_sum
      (f := fun j => (c j : ℝ)*ℓ q (old j)) (fun j _ => mul_nonneg (c j).2 (hold j q hq)) (Finset.mem_univ i))
  have split_positive {i : κ} (h : 0 < (c i : ℝ)*ℓ p (old i)) :
      0 < (c i : ℝ) ∧ 0 < ℓ p (old i) := by
    have hn : (c i : ℝ) ≠ 0 := fun he => by rw [he,zero_mul] at h; exact (lt_irrefl _ h)
    have hi := lt_of_le_of_ne (c i).2 hn.symm
    exact ⟨hi,(mul_pos_iff_of_pos_left hi).mp h⟩
  by_cases hP : 0 < ℓ p y
  · obtain ⟨i,hi⟩ := positive_summand _ ((hsum p).symm ▸ hP)
    obtain ⟨hcip,hip⟩ := split_positive hi
    obtain ⟨j,hj,hr⟩ := hkeep i hip.le
    refine ⟨j,hj,?_⟩
    intro q hq hn
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · exact hP
    · exact hsupport i hcip q hqs (hr q hq hn)
  · have hp0 : ℓ p y = 0 := le_antisymm (le_of_not_gt hP) (hy p (Finset.mem_insert_self _ _))
    by_cases hNeg : ∃ i, 0 < (c i : ℝ) ∧ ℓ p (old i) < 0
    · obtain ⟨b,hcb,hbp⟩ := hNeg
      have h0 : ∑ i, (c i : ℝ)*ℓ p (old i) = 0 := (hsum p).trans hp0
      obtain ⟨a,_,hap⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero _ h0
        ⟨b,Finset.mem_univ b,(mul_neg_of_pos_of_neg hcb hbp).ne⟩
      obtain ⟨hca,hap⟩ := split_positive hap
      obtain ⟨j,hj,hpair⟩ := hcross a b hap hbp
      refine ⟨j,hj,?_⟩
      intro q hq hn
      obtain ⟨hqs,ha | hb⟩ := hpair q hq hn
      · exact hsupport a hca q hqs ha
      · exact hsupport b hcb q hqs hb
    · have hnonneg (i : κ) : 0 ≤ (c i : ℝ)*ℓ p (old i) := by
        by_cases hi : 0 < (c i : ℝ)
        · have hv := le_of_not_gt (fun h => hNeg ⟨i,hi,h⟩)
          exact mul_nonneg hi.le hv
        · have hz := le_antisymm (le_of_not_gt hi) (c i).2
          rw [hz,zero_mul]
      have hci : ∃ i, 0 < (c i : ℝ) := by
        by_contra! hz
        have he (i : κ) : c i = 0 := NNReal.eq (le_antisymm (hz i) (c i).2)
        simp only [he,zero_smul,Finset.sum_const_zero] at hc
        exact hne hc.symm
      obtain ⟨i,hi⟩ := hci
      have hi0 : ℓ p (old i) = 0 := by
        have hh := Finset.single_le_sum (f := fun j => (c j : ℝ)*ℓ p (old j))
          (fun j _ => hnonneg j) (Finset.mem_univ i)
        rw [hsum p,hp0] at hh
        exact (mul_eq_zero.mp (le_antisymm hh (hnonneg i))).resolve_left hi.ne'
      obtain ⟨j,hj,hr⟩ := hkeep i hi0.ge
      refine ⟨j,hj,?_⟩
      intro q hq hn
      have hp' := hr q hq hn
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · rw [hi0] at hp'
        exact (lt_irrefl _ hp').elim
      · exact hsupport i hi q hqs hp'

end Support

end OMA.MDO4.CompactContactConeSupport
