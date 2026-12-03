import MDO4.Paired96Comparison
import MDO4.GaleNumeratorBudget
import MDO4.SixRow96Scalar

/-! Apply the paired sign on the ordered charts to a genuine unitary budget. -/
namespace OMA.MDO4.Paired96Budget

open Matrix SpectralCubic
open scoped BigOperators Matrix
open BlockGapCoordinates (exceptional ordinary expectation ordinaryCost)
open BlockGapRelabel (Mat rankTwoGap)
open BudgetSymmetry (BudgetOn stabilizerMatrix stabilizerUnitary)
open ContactOrbitData (axis vertex)
open GaleNumeratorBudget (SectionIdentity)
open SevenContactTarget (positiveSupport)
open SectionPolynomial (value)
open SixRow96Radial (axes terms)
open SpectralOrbit (Unitary4)

private def reorder (r : Fin 6) : Fin 6 → Fin 6 :=
  ![![0,1,2,3,4,5],![0,2,1,3,5,4],![1,0,2,5,4,3],
    ![1,2,0,5,3,4],![2,0,1,4,5,3],![2,1,0,4,3,5]] r

private theorem reorder_injective : ∀ r, Function.Injective (reorder r) := by decide +kernel

private noncomputable def permute (r : Fin 6) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (reorder r) (Finite.injective_iff_bijective.mp (reorder_injective r))

private theorem permute_eq (r : Fin 6) (i : Fin 6) : permute r i = reorder r i := rfl
private def action (r : Fin 6) : Fin 24 := ![0,2,6,8,12,14] r
private theorem action_axes : ∀ (r : Fin 6) (i : Fin 6), axis (action r) (axes i) = axes (reorder r i) := by
  decide +kernel

private theorem order (x : Fin 6 → ℝ) : ∃ r, x (reorder r 2) ≤ x (reorder r 1) ∧ x (reorder r 1) ≤ x (reorder r 0) := by
  rcases le_total (x 1) (x 0) with h₁|h₁
  · rcases le_total (x 2) (x 1) with h₂|h₂
    · exact ⟨0,h₂,h₁⟩
    · rcases le_total (x 2) (x 0) with h₃|h₃
      · exact ⟨1,h₂,h₃⟩
      · exact ⟨4,h₁,h₃⟩
  · rcases le_total (x 2) (x 0) with h₂|h₂
    · exact ⟨2,h₂,h₁⟩
    · rcases le_total (x 2) (x 1) with h₃|h₃
      · exact ⟨3,h₂,h₃⟩
      · exact ⟨5,h₁,h₃⟩

private def lift (x : Fin 6 → ℝ) (a : Fin 13) : ℝ := ∑ i, if axes i = a then x i else 0
private theorem lift_at (x : Fin 6 → ℝ) (i : Fin 6) : lift x (axes i) = x i := by
  simp [lift,axes.injective.eq_iff]

private theorem lift_dot (x : Fin 6 → ℝ) (f : Fin 13 → ℝ) : (∑ a, lift x a*f a) = ∑ i, x i*f (axes i) := by
  simp only [lift,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

private theorem zero_of_matching (hid : SectionIdentity axes (fun y => value y terms)) (A : Mat) (hA : A.rank ≤ 2)
    (m : ℝ) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : ∀ p, (products A p).re = m-(exceptional p+∑ i, x i*ordinary (axes i) p)) : value x terms = 0 := by
  have hl (i : Fin 13) : 0 ≤ lift x i := Finset.sum_nonneg fun j _ => by
    split
    · exact hx j
    · exact le_rfl
  have hs : positiveSupport (lift x) ⊆ Finset.univ.map axes := by
    intro i hi
    by_contra hp
    have hz : lift x i = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact if_neg fun he => hp (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,he⟩)
    have ht := (Finset.mem_filter.mp hi).2
    rw [hz] at ht
    exact (lt_irrefl _ ht)
  have hg (p : Fin 24) : rankTwoGap A m p = 1*(exceptional p+∑ i, lift x i*ordinary i p) := by
    change m-(products A p).re = _
    rw [h, lift_dot]
    ring
  have hq := GaleNumeratorBudget.zero_of_realized axes hid A hA m 1 zero_lt_one (lift x) hl hs hg
  have he : lift x ∘ axes = x := funext (lift_at x)
  rwa [he] at hq

/-- Any source of the signed root equation on normalized matching scores suffices. -/
def MatchingRoot : Prop := ∀ (A : Mat) (m : ℝ) (x : Fin 6 → ℝ), A.rank ≤ 2 → (∀ i, 0 ≤ x i) →
  (∀ p, (products A p).re = m-(exceptional p+∑ i, x i*ordinary (axes i) p)) → value x terms = 0

/-- The four sign checks exclude the row with its original, genuine unitary cost. -/
theorem excluded_of_charts_from_root (hSigns : ∀ c, Paired96Comparison.GaugeMonotone c)
    (hroot : MatchingRoot) (U : Unitary4) (A : Mat) (m : ℝ)
    (x : Fin 6 → ℝ) (hA : A.rank ≤ 2) (hx : ∀ i, 0 ≤ x i)
    (hU : (∑ i, x i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional)
    (h : ∀ p, (products A p).re = m-(exceptional p+∑ i, x i*ordinary (axes i) p)) : False := by
  obtain ⟨r,hr⟩ := order x
  let y := x ∘ reorder r
  let W := stabilizerUnitary (action r) U
  let B := stabilizerMatrix (action r) A
  have hy (i : Fin 6) : 0 ≤ y i := hx (reorder r i)
  have hB : B.rank ≤ 2 := by
    change (stabilizerMatrix (action r) A).rank ≤ 2
    rw [BudgetSymmetry.rank_stabilizerMatrix]
    exact hA
  have hcost : (∑ i, y i*ordinaryCost (weight W) (axes i)) = ∑ i, x i*ordinaryCost (weight U) (axes i) := by
    simp only [y,W,Function.comp_apply,BudgetSymmetry.ordinaryCost_stabilizer,action_axes]
    simpa only [permute_eq] using
      Equiv.sum_comp (permute r) (fun i => x i*ordinaryCost (weight U) (axes i))
  have hu : (∑ i, y i*ordinaryCost (weight W) (axes i)) < -expectation (weight W) exceptional := by
    rw [hcost]
    change _ < -expectation (weight (stabilizerUnitary (action r) U)) exceptional
    rw [BudgetSymmetry.exceptional_stabilizer]
    exact hU
  have hc := SixRow96Scalar.caps_of_budget W y hy hu
  have hb (p : Fin 24) : rankTwoGap B m p = exceptional p+∑ i, y i*ordinary (axes i) p := by
    change rankTwoGap (stabilizerMatrix (action r) A) m p = _
    rw [BudgetSymmetry.gap_stabilizer]
    change m-(products A (vertex (action r) p)).re = _
    rw [h,ContactOrbitData.exceptional_vertex,sub_sub_cancel]
    congr 1
    rw [← Equiv.sum_comp (permute r) (fun i => x i*ordinary (axes i) (vertex (action r) p))]
    simp only [permute_eq,← action_axes,ContactOrbitData.ordinary_vertex,y,Function.comp_apply]
  have hs (p : Fin 24) : (products B p).re = m-(exceptional p+∑ i, y i*ordinary (axes i) p) := by
    have h₀ := hb p
    change m-(products B p).re = _ at h₀
    linarith only [h₀]
  have hn := Paired96Matching.nonneg_of_matching B hB m y hs
  have hz := hroot B m y hB hy hs
  have hp := Paired96Comparison.positive_on_ordered_caps hSigns y hy hr hc
  rw [Paired96Polynomial.margin_value,hz] at hp
  linarith only [hp,hn]

/-- The signed numerator gives one source of the root equation. -/
theorem excluded_of_charts (hSigns : ∀ c, Paired96Comparison.GaugeMonotone c)
    (hid : SectionIdentity axes (fun y => value y terms)) (U : Unitary4) (A : Mat) (m : ℝ)
    (x : Fin 6 → ℝ) (hA : A.rank ≤ 2) (hx : ∀ i, 0 ≤ x i)
    (hU : (∑ i, x i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional)
    (h : ∀ p, (products A p).re = m-(exceptional p+∑ i, x i*ordinary (axes i) p)) : False :=
  excluded_of_charts_from_root hSigns (fun B t y hB hy hs => zero_of_matching hid B hB t y hy hs)
    U A m x hA hx hU h

/-- The checked row passes with every support contained in its six ordinary axes. -/
theorem budgetOn_of_charts (hSigns : ∀ c, Paired96Comparison.GaugeMonotone c)
    (hid : SectionIdentity axes (fun y => value y terms)) {S : Finset (Fin 13)}
    (hS : S ⊆ Finset.univ.map axes) : BudgetOn S := by
  apply GaleNumeratorBudget.budgetOn_of_excluded axes hS hid
  intro U A m x hA hx _ hc hm _
  exact excluded_of_charts hSigns hid U A m x hA hx hc hm

end OMA.MDO4.Paired96Budget
