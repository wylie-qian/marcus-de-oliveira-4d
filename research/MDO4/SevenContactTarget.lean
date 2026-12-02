import MDO4.BlockGapRelabel
import MDO4.CurveContactGrowth
import MDO4.RankTwoSupport

/-! A canonical unitary budget target for the final seven-contact support tests. -/
namespace OMA.MDO4.SevenContactTarget

open scoped BigOperators
open BlockGapCoordinates (expectation exceptional ordinary ordinaryCost exceptional_nonneg ordinary_nonneg
  expectation_ordinary exceptionalCoefficient normalized zeroPermutations)
open BlockGapRelabel (Mat rankTwoGap permutationEquiv relabelUnitary)
open ContactGrowth (Params matching centered excess height contacts)
open MvPolynomial (aeval)
open SpectralOrbit (Perm Unitary4)

/-- One step of contact growth in the original chart with the unitary and reference matching fixed. -/
def ContactGrowthStep : Prop :=
  ∀ (U : Unitary4) (p : Perm) (x : Params),
    (∀ s, height p s x ≤ 0) → 0 < (aeval x (excess U p)).re → (contacts p x).card < 7 →
      ∃ y, (∀ s, height p s y ≤ 0) ∧ 0 < (aeval y (excess U p)).re ∧ contacts p x ⊂ contacts p y

/-- The indices of strictly positive ordinary block coefficients. -/
noncomputable def positiveSupport (x : Fin 13 → ℝ) : Finset (Fin 13) := by
  classical
  exact Finset.univ.filter fun i => 0 < x i

/-- A genuine rank-two gap with at most six positive ordinary coefficients meets
the canonical lower budget when the exceptional ray has negative expectation. -/
def CanonicalBudgetSupport : Prop :=
  ∀ (U : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 → 0 < μ → (∀ i, 0 ≤ x i) →
    (∀ p, rankTwoGap A M p = μ * (exceptional p + ∑ i, x i * ordinary i p)) →
    (positiveSupport x).card ≤ 6 → expectation (weight U) exceptional < 0 →
      -expectation (weight U) exceptional ≤ ∑ i, x i * ordinaryCost (weight U) i

private theorem canonical_budget_support_of_universal (h : RankTwoSupport.Universal) :
    CanonicalBudgetSupport := by
  intro U A M μ x hA hμ hx hgap _ _
  have hn (p : Fin 24) : 0 ≤ rankTwoGap A M p := by
    rw [hgap]
    exact mul_nonneg hμ.le (add_nonneg (exceptional_nonneg p)
      (Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (ordinary_nonneg i p)))
  obtain ⟨s, hs⟩ := h U A hA
  obtain ⟨p, hp⟩ := permutationEquiv.surjective s
  have hmax : RankTwoSupport.score A s ≤ M := by
    have hp' : RelaxedOrders.permutation p = s := hp
    have hpp := hn p
    change 0 ≤ M - RankTwoSupport.score A (RelaxedOrders.permutation p) at hpp
    rw [hp'] at hpp
    exact sub_nonneg.mp hpp
  have he : 0 ≤ expectation (weight U) (rankTwoGap A M) := by
    rw [BlockGapRelabel.expectation_rankTwoGap]
    exact sub_nonneg.mpr (hs.trans hmax)
  have hfun : rankTwoGap A M = μ • (exceptional + ∑ i, x i • ordinary i) := by
    funext j
    simpa only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul] using hgap j
  rw [hfun, map_smul, map_add, map_sum] at he
  simp only [map_smul, smul_eq_mul, expectation_ordinary] at he
  apply le_of_not_gt
  intro hstrict
  have hbad : expectation (weight U) exceptional + ∑ i, x i * ordinaryCost (weight U) i < 0 := by
    linarith only [hstrict]
  exact (not_lt_of_ge he) (mul_neg_of_pos_of_neg hμ hbad)

/-- The original H2 implies the canonical budget target. -/
theorem canonical_budget_support_of_remaining_H2
    (h : R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2) : CanonicalBudgetSupport :=
  canonical_budget_support_of_universal (RankTwoSupport.remaining_H2_iff_universal.mp h)

private theorem excess_as_support (U : Unitary4) (p : Perm) (x : Params) :
    (aeval x (excess U p)).re = (∑ s, weight U s * (aeval x (matching s)).re) -
      (aeval x (matching p)).re := by
  have hm : (∑ s, weight U s) = 1 :=
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U
  rw [ContactGrowth.eval_excess]
  simp only [centered, map_sub, Complex.sub_re, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm, one_mul]

/-- A strict violation in the fixed chart grows to a realized rank-two gap
and its canonical strict budget, which contradicts the budget target. -/
theorem chart_support_of_canonical_budget (grow : ContactGrowthStep) (target : CanonicalBudgetSupport)
    (U : Unitary4) (p : Perm) (x : Params) (hmax : ∀ s, height p s x ≤ 0) :
    (aeval x (excess U p)).re ≤ 0 := by
  by_contra! hpos
  let bad (z : Params) : Prop := (∀ s, height p s z ≤ 0) ∧ 0 < (aeval z (excess U p)).re
  obtain ⟨y, hy, hseven⟩ := ContactGrowth.reach_seven (contacts p) bad
    (fun z hz hs => by
      obtain ⟨v, hv, hvpos, hvcontacts⟩ := grow U p z hz.1 hz.2 hs
      exact ⟨v, ⟨hv, hvpos⟩, hvcontacts⟩) ⟨x, hmax, hpos⟩
  obtain ⟨A, hA, hAeq⟩ := ContactGrowth.matching_realization y
  let M := (aeval y (matching p)).re
  have hProduct (s : Perm) : RankTwoSupport.score A s = (aeval y (matching s)).re :=
    congrArg Complex.re (hAeq s)
  have hheight (s : Perm) : height p s y = RankTwoSupport.score A s - M := by
    simp only [height, centered, map_sub, Complex.sub_re, hProduct, M]
  have hn (i : Fin 24) : 0 ≤ rankTwoGap A M i := by
    change 0 ≤ M - RankTwoSupport.score A (RelaxedOrders.permutation i)
    exact sub_nonneg.mpr (sub_nonpos.mp (hheight _ ▸ hy.1 _))
  have hE : expectation (weight U) (rankTwoGap A M) < 0 := by
    rw [BlockGapRelabel.expectation_rankTwoGap]
    change M - (∑ s, weight U s * RankTwoSupport.score A s) < 0
    have hh := hy.2
    rw [excess_as_support, sub_pos] at hh
    exact sub_neg.mpr (by simpa only [← hProduct, M] using hh)
  have hC : contacts p y = BlockGapRelabel.contactsAt A M := by
    classical
    ext s
    simp only [ContactGrowth.mem_contacts, hheight, sub_eq_zero, BlockGapRelabel.contactsAt,
      Finset.mem_filter, Finset.mem_univ, true_and, RankTwoSupport.score]
  have hseven' : 7 ≤ (zeroPermutations (rankTwoGap A M)).card := by
    rwa [BlockGapRelabel.card_zeroPermutations_rankTwoGap, ← hC]
  obtain ⟨row, col, hB, hneg, hμ, hx, hgap, hbudget, haxes⟩ :=
    BlockGapRelabel.exists_canonical_seven_contact_budget U A M hA hn hE hseven'
  let V := relabelUnitary row col U
  let B := A.submatrix row col
  let g := rankTwoGap B M
  have hb := target V B M (exceptionalCoefficient g) (normalized g) hB hμ hx hgap haxes hneg
  exact (not_lt_of_ge hb) hbudget

/-- Contact growth and the canonical budget give support on the original fixed lifted order. -/
theorem fixed_lift_support_of_canonical_budget (grow : ContactGrowthStep) (target : CanonicalBudgetSupport)
    (U : Unitary4) (c : Fin 4 → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) :
    DenseNodes.HasSupport (weight U) 0 1 2 c f := by
  let v (s : Perm) := f (DenseNodes.liftedVertex 0 1 2 c s)
  obtain ⟨p, _, hp⟩ := Finset.univ.exists_max_image v Finset.univ_nonempty
  obtain ⟨α, β, hf⟩ := SpectralContact.exists_coefficients f
  let x : Params := ![c 0, c 1, c 2, c 3, α, β]
  have hnodes : x ∘ ContactGrowth.nodeIndex = c := by
    funext i
    fin_cases i <;> rfl
  have hx4 : x 4 = α := rfl
  have hx5 : x 5 = β := rfl
  have hscore (s : Perm) : (aeval x (matching s)).re = v s := by
    obtain ⟨i, rfl⟩ := permutationEquiv.surjective s
    rw [ContactGrowth.eval_matching, hnodes, hx4, hx5]
    exact (hf c i).symm
  have hmax (s : Perm) : height p s x ≤ 0 := by
    simp only [height, centered, map_sub, Complex.sub_re, hscore, sub_nonpos]
    exact hp s (Finset.mem_univ _)
  have hs := chart_support_of_canonical_budget grow target U p x hmax
  rw [excess_as_support] at hs
  simp only [hscore, sub_nonpos] at hs
  exact ⟨p, hs⟩

/-- With fixed-unitary contact growth, the canonical budget target implies H2. -/
theorem remaining_H2_of_canonical_budget_support (grow : ContactGrowthStep) (target : CanonicalBudgetSupport) :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 :=
  RankTwoSupport.remaining_H2_of_fixed_lift_support (fixed_lift_support_of_canonical_budget grow target)

/-- The conditional equivalence between H2 and the finite-contact budget target. -/
theorem remaining_H2_iff_canonical_budget_support_of_growth (grow : ContactGrowthStep) :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 ↔ CanonicalBudgetSupport :=
  ⟨canonical_budget_support_of_remaining_H2, remaining_H2_of_canonical_budget_support grow⟩

/-- The corresponding conditional equivalence for the four-dimensional parent. -/
theorem four_iff_canonical_budget_support_of_growth (grow : ContactGrowthStep) :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1 ↔ CanonicalBudgetSupport :=
  remaining_H2_iff_four.symm.trans (remaining_H2_iff_canonical_budget_support_of_growth grow)

/-- The original H2 is equivalent to the canonical seven-contact budget target. -/
theorem remaining_H2_iff_canonical_budget_support :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 ↔ CanonicalBudgetSupport :=
  remaining_H2_iff_canonical_budget_support_of_growth CurveContactGrowth.grow_below_seven

/-- The four-dimensional parent is equivalent to the same canonical budget target. -/
theorem four_iff_canonical_budget_support :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1 ↔ CanonicalBudgetSupport :=
  four_iff_canonical_budget_support_of_growth CurveContactGrowth.grow_below_seven

end OMA.MDO4.SevenContactTarget
