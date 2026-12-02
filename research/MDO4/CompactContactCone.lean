import MDO4.CompactContactConeChecked

/-! Extract the canonical negative exceptional ray from the support-cover certificate. -/
namespace OMA.MDO4.CompactContactCone

open scoped BigOperators NNReal Matrix
open BlockGapCoordinates (K expectation blockIndicator blockIndicatorInt)
open RelaxedOrders (permutation)
open CompactContactConeCertificate (entry rays family)
open CompactContactConeChecked (final_generated final_valid)

abbrev RayIndex := (Fin 4 × Fin 4) ⊕ ((Fin 3 × Fin 6) ⊕ (Fin 24 × Bool))

private def pairSets : Fin 6 → Finset (Fin 4) := ![{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}]

/-- The exceptional ray at the specified permutation and sign. -/
def movedExceptionalInt (center : Fin 24) (plus : Bool) (p : Fin 24) : ℤ :=
  let shifted := (permutation center)⁻¹ * permutation p
  let swap := Equiv.swap (1 : Fin 4) 2
  SpectralOrbit.exceptional (if plus then swap * shifted * swap else shifted)

/-- Both signs and all centers can be moved to the fixed exceptional ray. -/
theorem movedExceptional_canonical_labels (center : Fin 24) (plus : Bool) :
    ∃ left right : SpectralOrbit.Perm, ∀ p q : Fin 24,
      permutation q = left * permutation p * right →
        movedExceptionalInt center plus p = BlockGapCoordinates.exceptionalInt q := by
  let swap := Equiv.swap (1 : Fin 4) 2
  cases plus
  · refine ⟨swap * (permutation center)⁻¹, swap, ?_⟩
    intro p q hq
    rw [BlockGapCoordinates.exceptionalInt_eq_conjugate, hq]
    simp only [movedExceptionalInt, Bool.false_eq_true, if_false]
    congr 1
    ext i
    simp [swap, Equiv.Perm.mul_apply]
  · refine ⟨(permutation center)⁻¹, 1, ?_⟩
    intro p q hq
    rw [BlockGapCoordinates.exceptionalInt_eq_conjugate, hq, mul_one]
    rfl

private def rayInt (i : RayIndex) (p : Fin 24) : ℤ :=
  match i with
  | .inl (r,c) => blockIndicatorInt {r} {c} p
  | .inr (.inl (r,c)) => blockIndicatorInt (pairSets (Fin.castLE (by decide) r)) (pairSets c) p
  | .inr (.inr (center,plus)) => movedExceptionalInt center plus p

private def ray (i : RayIndex) (p : Fin 24) : ℝ := rayInt i p

private def label (i : ℕ) : RayIndex :=
  let z := (CompactContactConeData.labels >>> (7*i)) &&& 127
  if z < 16 then .inl (⟨(z/4)%4,Nat.mod_lt _ (by decide)⟩,⟨z%4,Nat.mod_lt _ (by decide)⟩)
  else if z < 34 then .inr (.inl (⟨((z-16)/6)%3,Nat.mod_lt _ (by decide)⟩,
    ⟨(z-16)%6,Nat.mod_lt _ (by decide)⟩))
  else .inr (.inr (⟨((z-34)/2)%24,Nat.mod_lt _ (by decide)⟩,decide ((z-34)%2=1)))

private def checkLabels : Bool := (rays 10).zipIdx.all fun (r,i) =>
  (List.finRange 24).all fun p => entry r p == rayInt (label i) p

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem labels_valid : checkLabels = true := by decide +kernel

private theorem final_label (i : Fin (rays 10).length) : family 10 i = ray (label i.val) := by
  funext p
  have hm : ((rays 10).get i,i.val) ∈ (rays 10).zipIdx := by
    apply List.mk_mem_zipIdx_iff_getElem?.mpr
    exact List.getElem?_eq_getElem i.isLt
  have h := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp labels_valid _ hm) p (List.mem_finRange p))
  exact congrArg (fun z : ℤ => (z : ℝ)) h

private theorem nonnegative_block (U : SpectralOrbit.Unitary4) (I J : Finset (Fin 4)) :
    0 ≤ expectation (weight U) (blockIndicator I J) := by
  rw [BlockGapCoordinates.expectation_blockIndicator]
  by_cases he : I.card = J.card
  · let e : I ≃ J := Fintype.equivOfCardEq (by simpa using he)
    rw [show blockMass (weight U) I J = _ from blockMarginal_eq_normSq_det U I J (Equiv.refl I) e]
    exact Complex.normSq_nonneg _
  · rw [blockMass_zero_of_card_ne _ _ _ he]

/-- A strictly negative expected gap has a negative exceptional ray vanishing on its contact set. -/
theorem exists_negative_exceptional (U : SpectralOrbit.Unitary4) (g : Fin 24 → ℝ)
    (hg : g ∈ K) (hn : ∀ p, 0 ≤ g p) (hf : expectation (weight U) g < 0) :
    ∃ center plus, expectation (weight U) (fun p => (movedExceptionalInt center plus p : ℝ)) < 0 ∧
      ∀ p, g p = 0 → movedExceptionalInt center plus p = 0 := by
  classical
  let E := expectation (weight U)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ≥0).mp (final_generated g hg hn)
  simp only [NNReal.smul_def] at hc
  have he : (∑ i, (c i : ℝ)*E (family 10 i)) < 0 := by
    change E g < 0 at hf
    rw [← hc,map_sum] at hf
    simpa only [map_smul,smul_eq_mul] using hf
  have hi : ∃ i, (c i : ℝ)*E (family 10 i) < 0 := by
    by_contra! hb
    exact (Finset.sum_nonneg fun i _ => hb i).not_gt he
  obtain ⟨i,hi⟩ := hi
  have hE : E (family 10 i) < 0 := by
    by_contra! hb
    exact (mul_nonneg (c i).2 hb).not_gt hi
  have hci : 0 < (c i : ℝ) := by
    have hne : (c i : ℝ) ≠ 0 := fun hh => by rw [hh,zero_mul] at hi; exact lt_irrefl _ hi
    exact lt_of_le_of_ne (c i).2 hne.symm
  have hzero (p : Fin 24) (hp : g p = 0) : family 10 i p = 0 := by
    have hle := Finset.single_le_sum (f := fun j => (c j : ℝ)*family 10 j p)
      (fun j _ => mul_nonneg (c j).2 (final_valid j p)) (Finset.mem_univ i)
    have hv := congrFun hc p
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hp] at hv
    rw [hv] at hle
    exact (mul_eq_zero.mp (le_antisymm hle (mul_nonneg hci.le (final_valid i p)))).resolve_left hci.ne'
  rw [final_label i] at hE hzero
  generalize hk : label i.val = k at hE hzero
  rcases k with ⟨r,c⟩ | ⟨r,c⟩ | ⟨center,plus⟩
  · exact False.elim ((nonnegative_block U {r} {c}).not_gt hE)
  · exact False.elim ((nonnegative_block U (pairSets (Fin.castLE (by decide) r)) (pairSets c)).not_gt hE)
  · refine ⟨center,plus,hE,fun p hp => ?_⟩
    have hz : (movedExceptionalInt center plus p : ℝ) = 0 := hzero p hp
    exact_mod_cast hz

end OMA.MDO4.CompactContactCone
