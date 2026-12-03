import MDO4.FiveDFFCosts
import MDO4.NineMaximizers
import MDO4.SixSectionData

/-! Raw principal restrictions and the enlarged four surviving costs. -/
namespace OMA.MDO4.CompactRow4Projection

open scoped BigOperators Matrix
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open CanonicalMatrixBudget (canonicalObstruction unitary_principal_product)

abbrev Budget (U : Unitary4) (x : Fin 6 → ℝ) : Prop :=
  (∑ i, x i*ordinaryCost (weight U) (SixSectionData.axes 4 i)) < -expectation (weight U) exceptional

private def keepFour : Fin 4 ↪ Fin 6 := ⟨![2,3,4,5],by decide +kernel⟩
private def keepFive : Fin 5 ↪ Fin 6 := ⟨![2,0,3,4,5],by decide +kernel⟩

structure Facts (x : Fin 6 → ℝ) : Prop where
  slack : 0 < 1-x 2*(x 0+x 1)
  firstStar : x 0*(x 2+x 1) < 1
  secondStar : x 1*(x 2+x 0) < 1
  smallSum : x 2 < 1 → x 0 < 1 → x 1 < 1 → x 2+(x 0+x 1) < 2
  mixed : 0 < 2*x 2*x 0*x 1-x 2*x 0-x 2*x 1-x 0*x 1+1
  dff : let u := 1-x 2*(x 0+x 1)
    FiveDFFCosts.Signs ![x 2,0,x 3/u,x 4/u,x 5/u]
  four : let u := 1-x 2*(x 0+x 1)
    0 < SectionPolynomial.value (![x 2,x 3/u,x 4/u,x 5/u] : Fin 4 → ℝ) (FourSectionData.terms 28)

theorem facts (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (hb : Budget U x) : Facts x := by
  let m := ordinaryCost (weight U)
  let τ := canonicalObstruction (weight U)
  let a := x 2
  let b := x 0
  let c := x 1
  let A := m 2
  let B := m 0
  let C := m 1
  let R := x 3*m 3+x 4*m 7+x 5*m 8
  let u := 1-a*(b+c)
  have hm (i : Fin 13) : 0 ≤ m i := ordinaryCost_nonneg U i
  have hR : 0 ≤ R := add_nonneg (add_nonneg (mul_nonneg (hx 3) (hm 3))
    (mul_nonneg (hx 4) (hm 7))) (mul_nonneg (hx 5) (hm 8))
  have hFull : a*A+b*B+c*C+R < 2*τ := by
    unfold Budget at hb
    rw [Fin.sum_univ_six] at hb
    change x 0*m 0+x 1*m 1+x 2*m 2+x 3*m 3+x 4*m 7+x 5*m 8 < _ at hb
    dsimp only [a,b,c,A,B,C,R,τ,canonicalObstruction]
    linarith only [hb]
  have hcost : a*A+b*B+c*C < 2*τ := by linarith only [hFull,hR]
  have hτ : 0 < τ := by linarith only [hcost,mul_nonneg (hx 2) (hm 2),mul_nonneg (hx 0) (hm 0),mul_nonneg (hx 1) (hm 1)]
  have hab : τ^2 ≤ A*B := unitary_principal_product U 3 1 (by decide) (by decide) (by decide) hτ.le
  have hac : τ^2 ≤ A*C := unitary_principal_product U 3 2 (by decide) (by decide) (by decide) hτ.le
  have hbc : τ^2 ≤ B*C := unitary_principal_product U 1 2 (by decide) (by decide) (by decide) hτ.le
  have ha := hx 2
  have hb' := hx 0
  have hc := hx 1
  have pos_of_pair {X Y : ℝ} (hX : 0 ≤ X) (hXY : τ^2 ≤ X*Y) : 0 < X := by
    rcases hX.eq_or_lt with he | hp
    · rw [← he,zero_mul] at hXY
      linarith only [sq_pos_of_pos hτ,hXY]
    · exact hp
  have pair {X Y : ℝ} (hX : 0 ≤ X) (hXY : τ^2 ≤ X*Y) : 2*τ ≤ X+Y := by
    simpa using SpectralOrbit.reserve_principal_pair (pos_of_pair hX hXY) hXY 1
  obtain ⟨hu,hred⟩ := SpectralOrbit.compress_principal_budget hτ (pos_of_pair (hm 2) hab) ha hb' hc hR hab hac hFull
  let y : Fin 6 → ℝ := ![0,0,a,x 3/u,x 4/u,x 5/u]
  have hy (i : Fin 6) : 0 ≤ y i := by
    fin_cases i <;> first | exact ha | exact le_rfl | exact div_nonneg (hx _) hu.le
  have hyBudget : Budget U y := by
    unfold Budget
    rw [Fin.sum_univ_six]
    change 0*B+0*C+a*A+(x 3/u)*m 3+(x 4/u)*m 7+(x 5/u)*m 8 < _
    change a*A+R/u < 2*τ at hred
    simp only [zero_mul,zero_add,canonicalObstruction,τ,R,add_div,div_mul_eq_mul_div] at hred ⊢
    linarith only [hred]
  have hfour := SectionEmbedding.restrict_budget U 4 (FourSectionData.axes 28) (SixSectionData.axes 4)
    keepFour (by decide +kernel) y hy hyBudget
  have hfive := SectionEmbedding.restrict_budget U 4 FiveDFFCosts.axes (SixSectionData.axes 4)
    keepFive (by decide +kernel) y hy hyBudget
  have hp := NineMaximizers.evaluate_pos_table (BudgetSymmetry.stabilizerUnitary 4 U) 28
    (y ∘ keepFour) (fun i => hy (keepFour i)) hfour
  have hD := FiveDFFCosts.signs (BudgetSymmetry.stabilizerUnitary 4 U) (y ∘ keepFive) (fun i => hy (keepFive i)) hfive
  have heFour : y ∘ keepFour = (![a,x 3/u,x 4/u,x 5/u] : Fin 4 → ℝ) := by
    funext i
    fin_cases i <;> rfl
  have heFive : y ∘ keepFive = (![a,0,x 3/u,x 4/u,x 5/u] : Fin 5 → ℝ) := by
    funext i
    fin_cases i <;> rfl
  rw [heFour,SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial] at hp
  rw [heFive] at hD
  refine ⟨hu,?_,?_,?_,?_,hD,hp⟩
  · exact SpectralOrbit.principal_star_budget (B := A) (C := C) hτ (hm 0) hb' ha hc
      (by simpa only [mul_comm] using hab) hbc (by linarith only [hcost])
  · exact SpectralOrbit.principal_star_budget (B := A) (C := B) hτ (hm 1) hc ha hb'
      (by simpa only [mul_comm] using hac) (by simpa only [mul_comm] using hbc) (by linarith only [hcost])
  · intro ha' hb'' hc'
    change a < 1 at ha'
    change b < 1 at hb''
    change c < 1 at hc'
    change a+(b+c) < 2
    by_contra! h
    have h₁ : 0 ≤ a+b-c := by linarith only [h,hc']
    have h₂ : 0 ≤ a+c-b := by linarith only [h,hb'']
    have h₃ : 0 ≤ b+c-a := by linarith only [h,ha']
    nlinarith only [h,hcost,mul_nonneg hτ.le (show 0 ≤ a+(b+c)-2 by linarith only [h]),
      mul_le_mul_of_nonneg_right (pair (hm 2) hab) h₁,
      mul_le_mul_of_nonneg_right (pair (hm 2) hac) h₂,
      mul_le_mul_of_nonneg_right (pair (hm 0) hbc) h₃]
  · have cost : b*m 0+c*m 1+a*m 2 < -expectation (weight U) exceptional := by
      dsimp only [B,C,A,τ,canonicalObstruction] at hcost
      linarith only [hcost]
    have h := ThreeAxisPositivity.mixedFactor_pos U 0 b c a hb' hc ha cost
    change 0 < 2*b*c*a-b*c-b*a-c*a+1 at h
    change 0 < 2*a*b*c-a*b-a*c-b*c+1
    nlinarith only [h]

end OMA.MDO4.CompactRow4Projection
