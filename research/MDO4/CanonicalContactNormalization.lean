import MDO4.SevenContactTarget

/-! Normalization of a failed seven-contact support test. The canonical block
indicators are written on permutations, as in the registry statement. -/
namespace OMA.MDO4.CanonicalContactNormalization

open scoped BigOperators Matrix
open BlockGapCoordinates (blockSets blockIndicatorInt exceptional exceptionalInt ordinary
  ordinaryCost expectation normalized exceptionalCoefficient zeroPermutations)
open BlockGapRelabel (Mat permutationEquiv rankTwoGap relabelUnitary contactsAt)
open RelaxedOrders (permutation)
open SpectralOrbit (Perm Unitary4)

def indicator (I J : Finset (Fin 4)) (s : Perm) : ℝ :=
  if I.image s = J then 1 else 0

noncomputable def ray (s : Perm) : ℝ :=
  ((∑ i, indicator {i} {i} s) + indicator {0,1} {0,2} s + indicator {0,1} {1,3} s
    - indicator {0,2} {0,1} s - indicator {0,2} {2,3} s) / 2

def axis (i : Fin 13) := indicator (blockSets i).1 (blockSets i).2

private theorem indicator_at (q : Fin 24) (I J : Finset (Fin 4)) :
    (blockIndicatorInt I J q : ℝ) = indicator I J (permutation q) := by
  unfold blockIndicatorInt indicator
  split <;> norm_num

theorem ordinary_at (i : Fin 13) (q : Fin 24) : ordinary i q = axis i (permutation q) := by
  unfold ordinary axis
  rw [BlockGapCoordinates.ordinaryInt_eq_blockIndicator]
  exact indicator_at q _ _

theorem exceptional_at (q : Fin 24) : exceptional q = ray (permutation q) := by
  have h := congrArg (fun a : ℤ => (a : ℝ)) (BlockGapCoordinates.exceptionalInt_eq_blocks q)
  push_cast at h
  simp only [indicator_at] at h
  unfold exceptional ray
  linarith only [h]

theorem mean_ray (V : Unitary4) :
    expectation (weight V) exceptional = ∑ s, ray s * weight V s := by
  change (∑ q, exceptional q * weight V (permutation q)) = _
  simp_rw [exceptional_at]
  exact Equiv.sum_comp permutationEquiv (fun s => ray s * weight V s)

private theorem realize (c : Fin 4 → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) :
    ∃ A : Mat, A.rank ≤ 2 ∧ ∀ s : Perm,
      (∏ i, A i (s i)).re = f (DenseNodes.liftedVertex 0 1 2 c s) := by
  obtain ⟨α, β, hf⟩ := SpectralContact.exists_coefficients f
  let x : ContactGrowth.Params := ![c 0, c 1, c 2, c 3, α, β]
  have hnodes : x ∘ ContactGrowth.nodeIndex = c := by funext i; fin_cases i <;> rfl
  obtain ⟨A, hA, hs⟩ := ContactGrowth.matching_realization x
  refine ⟨A, hA, fun s => ?_⟩
  change (ProductCone.products A s).re = _
  obtain ⟨i, rfl⟩ := permutationEquiv.surjective s
  rw [hs, ContactGrowth.eval_matching, hnodes, show x 4 = α from rfl, show x 5 = β from rfl]
  exact (hf c i).symm

/-- A strict violation at seven finite contacts yields a genuine rank-two gap
with at most six ordinary coefficients violating the canonical lower bound. -/
theorem normalize (U : Unitary4) (p : Perm) (c : Fin 4 → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) :
    let h (s : Perm) := f (DenseNodes.liftedVertex 0 1 2 c s)
    (∀ s, h s ≤ h p) → 7 ≤ (Finset.univ.filter (fun s => h s = h p)).card →
    h p < ∑ s, weight U s * h s →
    ∃ (V : Unitary4) (B : Mat) (M μ : ℝ) (x : Fin 13 → ℝ),
      B.rank ≤ 2 ∧ 0 < μ ∧ (∀ i, 0 ≤ x i) ∧
      (∀ s : Perm, M - (∏ r, B r (s r)).re = μ * (ray s + ∑ i, x i * axis i s)) ∧
      (SevenContactTarget.positiveSupport x).card ≤ 6 ∧ (∑ s, ray s * weight V s) < 0 ∧
      (∑ i, x i * ordinaryCost (weight V) i) < -(∑ s, ray s * weight V s) := by
  classical
  intro h hm hc fail
  obtain ⟨A, hA, ha⟩ := realize c f
  let M := h p
  have hn (q : Fin 24) : 0 ≤ rankTwoGap A M q := by
    change 0 ≤ M - (∏ i, A i (permutation q i)).re
    rw [ha]
    exact sub_nonneg.mpr (hm _)
  have neg : expectation (weight U) (rankTwoGap A M) < 0 := by
    rw [BlockGapRelabel.expectation_rankTwoGap]
    simp_rw [ha]
    exact sub_neg.mpr fail
  have card : 7 ≤ (zeroPermutations (rankTwoGap A M)).card := by
    rw [BlockGapRelabel.card_zeroPermutations_rankTwoGap]
    simpa only [contactsAt, ha, M, h] using hc
  obtain ⟨r, s, hr, he, hμ, hx, hg, hb, hs⟩ :=
    BlockGapRelabel.exists_canonical_seven_contact_budget U A M hA hn neg card
  let V := relabelUnitary r s U
  let B := A.submatrix r s
  let g := rankTwoGap B M
  refine ⟨V, B, M, exceptionalCoefficient g, normalized g, hr, hμ, hx, ?_, hs, ?_, ?_⟩
  · intro t
    obtain ⟨q, rfl⟩ := permutationEquiv.surjective t
    change rankTwoGap B M q = exceptionalCoefficient g *
      (ray (permutation q) + ∑ i, normalized g i * axis i (permutation q))
    rw [← exceptional_at]
    simp_rw [← ordinary_at]
    exact hg q
  · exact mean_ray V ▸ he
  · exact mean_ray V ▸ hb

/-- The section budget implies the same inequality in the intrinsic permutation coordinates. -/
theorem from_budget (budget : SevenContactTarget.CanonicalBudgetSupport)
    (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ s : Perm, M - (∏ r, A r (s r)).re = μ * (ray s + ∑ i, x i * axis i s))
    (hs : (SevenContactTarget.positiveSupport x).card ≤ 6)
    (he : (∑ s, ray s * weight V s) < 0) :
    -(∑ s, ray s * weight V s) ≤ ∑ i, x i * ordinaryCost (weight V) i := by
  have hm := budget V A M μ x hA hμ hx (fun q => by
    have hq := hg (permutation q)
    change rankTwoGap A M q = μ * (ray (permutation q) + ∑ i, x i * axis i (permutation q)) at hq
    rw [← exceptional_at] at hq
    simp_rw [← ordinary_at] at hq
    exact hq) hs ((mean_ray V).symm ▸ he)
  rwa [mean_ray] at hm

end OMA.MDO4.CanonicalContactNormalization
