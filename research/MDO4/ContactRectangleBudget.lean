import MDO4.ContactRectangleIdentity
import MDO4.BudgetSymmetry

/-! A common four-matching rectangle settles the canonical nine-axis face and its boundaries. -/
namespace OMA.MDO4.ContactRectangleBudget

open scoped Matrix BigOperators
open BlockGapCoordinates (exceptional exceptionalInt ordinary ordinaryInt)
open BlockGapRelabel (Mat rankTwoGap relabelPerm)
open ContactRectangleIdentity (product)
open RelaxedOrders (permutation)
open SpectralCubic (coordinates cubic quadratic polar ones)
open SpectralMatching (basisIndex)
open SpectralOrbit (Perm)

/-- These ordinary axes preserve all four contacts of the canonical rectangle. -/
def rectangleSupport : Finset (Fin 13) := {2,3,4,5,6,9,10,11,12}

private def corner : Fin 4 → Perm := ![1, Equiv.swap 0 1, Equiv.swap 2 3,
  Equiv.swap 0 1 * Equiv.swap 2 3]

private def contactPoint : Fin 4 → Fin 24 := ![7,13,10,16]

private def rowOrder : Perm := permutation 4
private def colOrder : Perm := permutation 8

private theorem contactPoint_perm :
    ∀ k, permutation (contactPoint k) = relabelPerm rowOrder colOrder (corner k) := by
  decide +kernel

private theorem rectangle_values :
    (∀ k, exceptionalInt (contactPoint k) = 0) ∧
    (∀ i ∈ rectangleSupport, ∀ k, ordinaryInt i (contactPoint k) = 0) := by
  decide +kernel

private def movedIdentity (s : Bool) : Fin 24 := if s then 21 else 2

private theorem movedIdentity_perm : ∀ s : Bool,
    permutation (movedIdentity s) = if s then Equiv.swap 0 3 else Equiv.swap 1 2 := by
  decide +kernel

private theorem movedIdentity_lt :
    (∀ s, exceptionalInt (movedIdentity s) < exceptionalInt 0) ∧
    (∀ s, ∀ i ∈ rectangleSupport, ordinaryInt i (movedIdentity s) ≤ ordinaryInt i 0) := by
  decide +kernel

private def basisGap (m a b c d e f g h i : ℝ) : Fin 14 → ℝ :=
  ![a+b+c+d+e+2*m,b+c+f+m,a+b+e+m,b+f+h+m,b,d+e+g+m,0,e,h,0,e+g+i+m,0,0,i]

private theorem cubic_basisGap (m a b c d e f g h i : ℝ) :
    cubic (basisGap m a b c d e f g h i) =
      6*(m^3+m^2*(b+c+d+e+f+g+h+i)+
        m*(b*(c+d+e+g+i)+c*(d+e+g+h)+d*(e+f+i)+e*(f+h)+f*(g+h+i)+g*(h+i)+h*i)+
        b*c*(d+e+g)+b*d*(e+i)+b*g*i+c*d*e+c*e*h+c*g*h+d*f*(e+i)+e*f*h+f*g*(h+i)+(f+g)*h*i) := by
  simp [basisGap, cubic, polar, SpectralMatching.hessian, Matrix.mulVec, dotProduct, SpectralMatching.sum14]
  ring

private def basisMask : Fin 14 → Finset (Fin 13) :=
  ![{2,3,4,5,6}, {3,4,9}, {2,3,6}, {3,9,11}, {3}, {5,6,10}, ∅, {6}, {11}, ∅,
    {6,10,12}, ∅, ∅, {12}]

private def basisExceptional : Fin 14 → ℤ := ![2,1,1,1,0,1,0,0,0,0,1,0,0,0]

private theorem basis_values :
    (∀ i, exceptionalInt (basisIndex i) = basisExceptional i) ∧
    (∀ i j, j ∈ rectangleSupport → ordinaryInt j (basisIndex i) = if j ∈ basisMask i then 1 else 0) := by
  decide +kernel

private theorem basisGap_eq (m : ℝ) (x : Fin 13 → ℝ) (hzero : ∀ j ∉ rectangleSupport, x j = 0) :
    (fun i => m * (exceptional (basisIndex i) + ∑ j, x j * ordinary j (basisIndex i))) =
      basisGap m (m*x 2) (m*x 3) (m*x 4) (m*x 5) (m*x 6) (m*x 9) (m*x 10) (m*x 11) (m*x 12) := by
  funext i
  have hsum : ∑ j, x j * ordinary j (basisIndex i) = ∑ j ∈ basisMask i, x j := by
    rw [show basisMask i = Finset.univ.filter (fun j => j ∈ basisMask i) by ext j; simp, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j ∈ rectangleSupport
    · rw [ordinary, basis_values.2 i j h]
      split_ifs <;> simp
    · simp [hzero j h]
  rw [hsum, exceptional, basis_values.1]
  fin_cases i <;>
    simp (disch := decide) [basisGap, basisMask, basisExceptional, Finset.sum_insert] <;> ring

private theorem symmetry_at_rectangle (A : Mat) (M : ℝ) (hM : M ≠ 0) (hA : A.rank ≤ 2)
    (hc : ∀ k, rankTwoGap A M (contactPoint k) = 0) :
    ∃ s, rankTwoGap A M (movedIdentity s) = rankTwoGap A M 0 := by
  let B := A.submatrix rowOrder colOrder
  have hr : ∀ p ∈ ({1, Equiv.swap (0 : Fin 4) 1, Equiv.swap 2 3,
      Equiv.swap 0 1 * Equiv.swap 2 3} : Finset Perm), (product B p).re = M := by
    have he : ({1, Equiv.swap (0 : Fin 4) 1, Equiv.swap 2 3,
        Equiv.swap 0 1 * Equiv.swap 2 3} : Finset Perm) = Finset.univ.image corner := by
      decide +kernel
    intro p hp
    rw [he] at hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
    have h := sub_eq_zero.mp (hc k)
    change M = (product A (permutation (contactPoint k))).re at h
    rw [show product B (corner k) = product A (relabelPerm rowOrder colOrder (corner k)) from
      BlockGapRelabel.prod_submatrix _ _ _ _, ← contactPoint_perm]
    exact h.symm
  have hs (s : Bool)
      (he : product A (if s then Equiv.swap 0 3 else Equiv.swap 1 2) = product A 1) :
      rankTwoGap A M (movedIdentity s) = rankTwoGap A M 0 := by
    change M - (product A (permutation (movedIdentity s))).re = M - (product A (permutation 0)).re
    rw [movedIdentity_perm, he, show permutation 0 = 1 by decide +kernel]
  rcases ContactRectangleIdentity.zero_minor_of_rectangle B M hM hr with ⟨h0,h01⟩ | ⟨h2,h23⟩
  · rcases ContactRectangleIdentity.symmetries_of_minor A hA 0 3 1 2 (by decide) (by decide)
      h0 h01 with hrow | hcol
    · exact ⟨true, hs true (by simpa using hrow 1)⟩
    · exact ⟨false, hs false (by simpa using hcol 1)⟩
  · rcases ContactRectangleIdentity.symmetries_of_minor A hA 1 2 0 3 (by decide) (by decide)
      h2 h23 with hrow | hcol
    · exact ⟨false, hs false (by simpa using hrow 1)⟩
    · exact ⟨true, hs true (by simpa using hcol 1)⟩

/-- The full canonical rectangle face excludes rank-at-most-two matching realizations. -/
theorem no_matching_gap (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ p, rankTwoGap A M p = μ * (exceptional p + ∑ i, x i * ordinary i p))
    (hzero : ∀ i ∉ rectangleSupport, x i = 0) : False := by
  have hc (k : Fin 4) : rankTwoGap A M (contactPoint k) = 0 := by
    rw [hg, exceptional, rectangle_values.1 k]
    have hsum : ∑ i, x i * ordinary i (contactPoint k) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ rectangleSupport
      · simp [ordinary, rectangle_values.2 i hi k]
      · rw [hzero i hi, zero_mul]
    simp [hsum]
  let G := rankTwoGap A M ∘ basisIndex
  have hG : 0 < cubic G := by
    have h : G = basisGap μ (μ*x 2) (μ*x 3) (μ*x 4) (μ*x 5) (μ*x 6)
        (μ*x 9) (μ*x 10) (μ*x 11) (μ*x 12) := by
      exact (funext fun i => hg (basisIndex i)).trans (basisGap_eq μ x hzero)
    rw [h, cubic_basisGap]
    have h3 := hx 3
    have h4 := hx 4
    have h5 := hx 5
    have h6 := hx 6
    have h9 := hx 9
    have h10 := hx 10
    have h11 := hx 11
    have h12 := hx 12
    positivity
  have hM : M ≠ 0 := by
    intro hz
    have h := (SpectralCubic.real_constraints_of_rank_le_two A hA).1
    have he : (fun i => (coordinates A i).re) = M • ones - G := by
      funext i
      simp [ones, G, rankTwoGap, coordinates]
    rw [he, SpectralCubic.cubic_negShift, hz] at h
    linarith
  obtain ⟨s, hv⟩ := symmetry_at_rectangle A M hM hA hc
  have he : exceptional (movedIdentity s) < exceptional 0 := by
    change (exceptionalInt (movedIdentity s) : ℝ) < (exceptionalInt 0 : ℝ)
    exact_mod_cast movedIdentity_lt.1 s
  have ho : ∑ i, x i * ordinary i (movedIdentity s) ≤ ∑ i, x i * ordinary i 0 := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ rectangleSupport
    · apply mul_le_mul_of_nonneg_left _ (hx i)
      change (ordinaryInt i (movedIdentity s) : ℝ) ≤ (ordinaryInt i 0 : ℝ)
      exact_mod_cast movedIdentity_lt.2 s i hi
    · simp [hzero i hi]
  have hlt : rankTwoGap A M (movedIdentity s) < rankTwoGap A M 0 := by
    rw [hg, hg]
    exact mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le he ho) hμ
  exact hlt.ne hv

/-- All supports contained in the canonical rectangle face satisfy the genuine unitary budget. -/
theorem budgetOn {S : Finset (Fin 13)} (hs : S ⊆ rectangleSupport) : BudgetSymmetry.BudgetOn S := by
  intro _ A M μ x hA hμ hx hg hS _
  exfalso
  apply no_matching_gap A M μ x hA hμ hx hg
  intro i hi
  refine le_antisymm (le_of_not_gt fun hp => hi (hs ?_)) (hx i)
  rw [← hS]
  simpa [SevenContactTarget.positiveSupport] using hp

end OMA.MDO4.ContactRectangleBudget
