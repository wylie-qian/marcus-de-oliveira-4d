import MDO4.FiveDFFCosts
import MDO4.NineMaximizers
import MDO4.SixSectionData

/-! Principal compression and the strict anchors for six-axis section 4. -/
namespace OMA.MDO4.SixPrincipalDFFCapParameters

open scoped BigOperators Matrix
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open CanonicalMatrixBudget (canonicalObstruction unitary_principal_product)
open BudgetSymmetry (stabilizerUnitary ordinaryCost_stabilizer exceptional_stabilizer)

abbrev Budget (U : Unitary4) (x : Fin 6 → ℝ) : Prop :=
  (∑ i, x i*ordinaryCost (weight U) (SixSectionData.axes 4 i)) < -expectation (weight U) exceptional

noncomputable section

/-- The pivot is first during compression and retains its original coefficient. -/
def pivotFirst (x : Fin 6 → ℝ) : Fin 6 → ℝ := ![x 2,x 0,x 1,x 3,x 4,x 5]

def enlarged (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let u := 1-x 2*(x 0+x 1)
  ![x 2,x 0/u,x 1/u,x 3/u,x 4/u,x 5/u]

structure Costs (x p : Fin 6 → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  dff : FiveDFFCosts.Signs ![p 0,0,p 3,p 4,p 5]
  four : 0 < SectionPolynomial.value (![p 0,p 3,p 4,p 5] : Fin 4 → ℝ) (FourSectionData.terms 28)
  principal : 0 < ThreeAxisPositivity.mixedFactor 0 (x 2) (x 0) (x 1)
  pair : 0 < (1+p 0*(p 1+p 2))^2-p 1*p 2
  first : 0 < (1+p 0*(p 1+p 2))*(1+p 0*p 2)-p 1*p 2
  second : 0 < (1+p 0*(p 1+p 2))*(1+p 0*p 1)-p 1*p 2
  mixed : 0 < (1+p 0*(p 1+p 2))+(2*p 0-1)*p 1*p 2

private theorem positive_of_normalization {u q f : ℝ} (hu : 0 < u) (hf : 0 < f) (he : u^2*q = f) : 0 < q :=
  (mul_pos_iff_of_pos_left (pow_pos hu 2)).1 (he ▸ hf)

/-- Removing both other principal costs enlarges the three nonprincipal coefficients. -/
theorem projected_costs (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (h : Budget U x) :
    0 < 1-x 2*(x 0+x 1) ∧ Costs x (enlarged x) := by
  let m := ordinaryCost (weight U)
  let τ := canonicalObstruction (weight U)
  let V := stabilizerUnitary 4 U
  let a := x 2
  let b := x 0
  let c := x 1
  let u := 1-a*(b+c)
  let p := enlarged x
  let Y := x 3/u
  let F := x 4/u
  let G := x 5/u
  let R := x 3*m 3+x 4*m 7+x 5*m 8
  have hm (i : Fin 13) : 0 ≤ m i := ordinaryCost_nonneg U i
  have ha : 0 ≤ a := hx 2
  have hb : 0 ≤ b := hx 0
  have hc : 0 ≤ c := hx 1
  have hR : 0 ≤ R := add_nonneg (add_nonneg (mul_nonneg (hx 3) (hm 3))
    (mul_nonneg (hx 4) (hm 7))) (mul_nonneg (hx 5) (hm 8))
  have hb0 : a*m 2+b*m 0+c*m 1+R < 2*τ := by
    change (∑ i, x i*ordinaryCost (weight U) (SixSectionData.axes 4 i)) < _ at h
    rw [Fin.sum_univ_succ,Fin.sum_univ_five] at h
    change x 0*m 0+(x 1*m 1+x 2*m 2+x 3*m 3+x 4*m 7+x 5*m 8) < _ at h
    dsimp only [τ,canonicalObstruction]
    linarith only [h]
  have hτ : 0 < τ := by linarith only [hb0,hR,mul_nonneg ha (hm 2),mul_nonneg hb (hm 0),mul_nonneg hc (hm 1)]
  have hab : τ^2 ≤ m 2*m 0 := unitary_principal_product U 3 1 (by decide) (by decide) (by decide) hτ.le
  have hac : τ^2 ≤ m 2*m 1 := unitary_principal_product U 3 2 (by decide) (by decide) (by decide) hτ.le
  have hbc : τ^2 ≤ m 0*m 1 := unitary_principal_product U 1 2 (by decide) (by decide) (by decide) hτ.le
  have hma : 0 < m 2 := by
    rcases (hm 2).eq_or_lt with hz | hp
    · rw [← hz,zero_mul] at hab
      linarith only [hab,sq_pos_of_pos hτ]
    · exact hp
  obtain ⟨hu,hproject⟩ := SpectralOrbit.compress_principal_budget hτ hma ha hb hc hR hab hac hb0
  have hu' : 0 < u := hu
  have hp (i : Fin 6) : 0 ≤ p i := by
    fin_cases i <;> first | exact ha | exact div_nonneg (hx _) hu'.le
  have hfBudget : a*m 2+Y*m 3+F*m 7+G*m 8 < -expectation (weight U) exceptional := by
    change a*m 2+R/u < 2*τ at hproject
    simp only [R,Y,F,G,add_div,div_mul_eq_mul_div,τ,canonicalObstruction] at hproject ⊢
    linarith only [hproject]
  have hTransport : ∀ i : Fin 4, ContactOrbitData.axis 4 ((![0,3,9,10] : Fin 4 → Fin 13) i) =
      (![2,3,7,8] : Fin 4 → Fin 13) i := by decide +kernel
  have hVFour : (∑ i, (![a,Y,F,G] : Fin 4 → ℝ) i *
      ordinaryCost (weight V) (FourSectionData.axes 28 i)) < -expectation (weight V) exceptional := by
    rw [Fin.sum_univ_four]
    simp only [V,ordinaryCost_stabilizer,exceptional_stabilizer,
      show FourSectionData.axes 28 0 = 0 by decide +kernel,
      show FourSectionData.axes 28 1 = 3 by decide +kernel,
      show FourSectionData.axes 28 2 = 9 by decide +kernel,
      show FourSectionData.axes 28 3 = 10 by decide +kernel]
    change a*m (ContactOrbitData.axis 4 0)+Y*m (ContactOrbitData.axis 4 3)+
      F*m (ContactOrbitData.axis 4 9)+G*m (ContactOrbitData.axis 4 10) < _
    rw [show ContactOrbitData.axis 4 0 = 2 from hTransport 0,
      show ContactOrbitData.axis 4 3 = 3 from hTransport 1,
      show ContactOrbitData.axis 4 9 = 7 from hTransport 2,
      show ContactOrbitData.axis 4 10 = 8 from hTransport 3]
    exact hfBudget
  have hFour := NineMaximizers.evaluate_pos_table V 28 (![a,Y,F,G] : Fin 4 → ℝ) (by
    intro i
    fin_cases i <;> first | exact ha | exact div_nonneg (hx _) hu'.le) hVFour
  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial] at hFour
  have hDFF : FiveDFFCosts.Budget V (![a,0,Y,F,G] : Fin 5 → ℝ) := by
    unfold FiveDFFCosts.Budget
    rw [Fin.sum_univ_five]
    change a*ordinaryCost (weight V) 0+0*ordinaryCost (weight V) 1+Y*ordinaryCost (weight V) 3+
      F*ordinaryCost (weight V) 9+G*ordinaryCost (weight V) 10 < -expectation (weight V) exceptional
    rw [zero_mul,add_zero]
    rw [Fin.sum_univ_four] at hVFour
    exact hVFour
  have hSigns := FiveDFFCosts.signs V (![a,0,Y,F,G] : Fin 5 → ℝ) (by
    intro i
    fin_cases i <;> first | exact ha | exact le_rfl | exact div_nonneg (hx _) hu'.le) hDFF
  have hThree : 0 < ThreeAxisPositivity.mixedFactor 0 a b c := by
    apply ThreeAxisPositivity.mixedFactor_pos V 0 a b c ha hb hc
    simp only [V,ordinaryCost_stabilizer,exceptional_stabilizer]
    change a*m 2+b*m 0+c*m 1 < -expectation (weight U) exceptional
    dsimp only [τ,canonicalObstruction] at hb0
    linarith only [hb0,hR]
  have hsB : 0 < 1-b*(a+c) := sub_pos.mpr (SpectralOrbit.principal_star_budget (B := m 2) hτ (hm 0) hb ha hc
    (by simpa only [mul_comm] using hab) hbc (by linarith only [hb0,hR]))
  have hsC : 0 < 1-c*(a+b) := sub_pos.mpr (SpectralOrbit.principal_star_budget (B := m 2) (C := m 0) hτ (hm 1) hc ha hb
    (by simpa only [mul_comm] using hac) (by simpa only [mul_comm] using hbc) (by linarith only [hb0,hR]))
  have hbcp : 0 < 1-b*c := by
    nlinarith only [hsB,mul_nonneg hb ha]
  have hδ : 1+p 0*(p 1+p 2) = 1/u := by
    change 1+a*(b/u+c/u) = 1/u
    field_simp [hu'.ne']
    dsimp only [u]
    ring
  refine ⟨hu,⟨hp,hSigns,hFour,hThree,?_,?_,?_,?_⟩⟩
  · apply positive_of_normalization hu' hbcp
    rw [hδ]
    change u^2*((1/u)^2-b/u*(c/u)) = _
    field_simp [hu'.ne']
  · apply positive_of_normalization hu' hsB
    rw [hδ]
    change u^2*(1/u*(1+a*(c/u))-b/u*(c/u)) = _
    field_simp [hu'.ne']
    dsimp only [u]
    ring
  · apply positive_of_normalization hu' hsC
    rw [hδ]
    change u^2*(1/u*(1+a*(b/u))-b/u*(c/u)) = _
    field_simp [hu'.ne']
    dsimp only [u]
    ring
  · apply positive_of_normalization hu' (show 0 < 2*a*b*c-a*b-a*c-b*c+1 from hThree)
    rw [hδ]
    change u^2*(1/u+(2*a-1)*(b/u)*(c/u)) = _
    field_simp [hu'.ne']
    dsimp only [u]
    ring

end

end OMA.MDO4.SixPrincipalDFFCapParameters
