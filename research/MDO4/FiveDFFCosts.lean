import MDO4.SixChamberProjection
import MDO4.SixDisjointCosts
import MDO4.PrincipalNumerator

/-! The raw and projected unitary costs on two principal axes and a DCF/DFF pair. -/
namespace OMA.MDO4.FiveDFFCosts

open scoped BigOperators Matrix
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open FiveChamberCosts (joint crossed)
open FiveFractionalBudget (spectralDff singletonTotal_zero)
open SixChamberProjection (projected projected_budget)

def axes : Fin 5 ↪ Fin 13 := ⟨![0,1,3,9,10], by decide +kernel⟩

abbrev Budget (U : Unitary4) (x : Fin 5 → ℝ) : Prop :=
  (∑ i, x i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional

structure Signs (x : Fin 5 → ℝ) : Prop where
  joint_nonneg : 0 ≤ joint (x 0) (x 2) (x 3)
  crossed_pos : 0 < crossed (x 0) (x 3) (x 4)
  spectral_pos : 0 < spectralDff (x 0) (x 3) (x 4)
  shifted_pos : 0 < crossed (x 0) (x 3) (x 4+x 2)
  shifted_spectral_pos : 0 < spectralDff (x 0) (x 3) (x 4+x 2)

private noncomputable abbrev cost (U : Unitary4) := ordinaryCost (weight U)
private noncomputable abbrev limit (U : Unitary4) := -expectation (weight U) exceptional

/-- The ordinary crossed bound and the clipped cost on the same unitary. -/
theorem signs (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : Budget U x) : Signs x := by
  have hC : x 0*cost U 0+x 1*cost U 1+x 2*cost U 3+x 3*cost U 9+x 4*cost U 10 < limit U := by
    unfold Budget at hc
    rw [Fin.sum_univ_five] at hc
    exact hc
  have hsmall : x 0*cost U 0+x 2*cost U 3+x 3*cost U 9+x 4*cost U 10 < limit U := by
    linarith only [hC,mul_nonneg (hx 1) (ordinaryCost_nonneg U 1)]
  have hJ := FiveChamberCosts.dcf_nonneg U (hx 0) (hx 2) (hx 3)
    (by linarith only [hsmall, mul_nonneg (hx 4) (ordinaryCost_nonneg U 10)])
  have hT := FiveChamberCosts.dff_pos U (hx 0) (hx 3) (hx 4)
    (by linarith only [hsmall, mul_nonneg (hx 2) (ordinaryCost_nonneg U 3)])
  have hS := SixDisjointCosts.spectral_pos_of_crossed (hx 0) (hx 3) (hx 4) hT
  have hShift : 0 < crossed (x 0) (x 3) (x 4+x 2) := by
    have h := SixDisjointCosts.shifted_pos U 0 false (hx 0) (hx 2) (le_refl 0) (le_refl 0)
      (hx 3) (hx 4) (by simpa only [zero_mul,add_zero] using hsmall)
    simpa only [SixDisjointCosts.shiftedFactor,Bool.false_eq_true,if_false,singletonTotal_zero] using h
  have hSS := SixDisjointCosts.spectral_pos_of_crossed (hx 0) (hx 3) (add_nonneg (hx 4) (hx 2)) hShift
  exact ⟨hJ,hT,hS,hShift,hSS⟩

/-- The recorded chart coordinate on the deleted principal axis stays nonnegative.
The true matrix inequalities only use the four surviving coefficients. -/
theorem project_signs (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : Budget U x) :
    ∃ u z, PrincipalNumerator.Coordinates x z u ∧ (∀ i, 0 ≤ z i) ∧ Signs z := by
  obtain ⟨hu,hy,hc'⟩ := projected_budget U axes 0 1 (by decide) (by decide +kernel) x hx hc
  let u := 1-x 0*x 1
  let y := projected axes 1 x u
  let z (i : Fin 5) := if i = 0 then x i else x i/u
  have hu' : 0 < u := hu
  have h0 : z 0 = x 0 := rfl
  have h1 : z 1 = x 1/u := rfl
  have hd : u*(1+z 0*z 1) = 1 := by
    rw [h0,h1]
    field_simp [hu'.ne']
    dsimp only [u]
    ring
  have hz (i : Fin 5) : 0 ≤ z i := by
    unfold z
    split
    · exact hx i
    · exact div_nonneg (hx i) hu'.le
  have hsigns := signs U y hy hc'
  refine ⟨u,z,⟨hu',h0.symm,?_,hd⟩,hz,⟨?_,?_,?_,?_,?_⟩⟩
  · intro i hi
    simp only [z,if_neg hi]
    field_simp [hu'.ne']
  · exact hsigns.joint_nonneg
  · exact hsigns.crossed_pos
  · exact hsigns.spectral_pos
  · exact hsigns.shifted_pos
  · exact hsigns.shifted_spectral_pos

end OMA.MDO4.FiveDFFCosts
