import MDO4.PrincipalCharts
import MDO4.CanonicalCrossedBudget
import MDO4.SixSectionData

/-! The merged harmonic and shifted CCF bounds for six-axis section 2. -/

namespace OMA.MDO4.SixPrincipalSingletonCosts

open scoped BigOperators
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open CanonicalMatrixBudget (canonicalObstruction unitary_principal_product)

/-- The six ordinary axes in the order of the signed matching polynomial. -/
abbrev axes : Fin 6 ↪ Fin 13 := SixSectionData.axes 2

theorem axes_entry : ∀ i, axes i = (![0,1,2,3,4,9] : Fin 6 → Fin 13) i := by decide +kernel

/-- A strict cost budget on the six selected blocks. -/
abbrev Within (U : Unitary4) (x : Fin 6 → ℝ) : Prop :=
  (∑ i, x i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional

private theorem sum_six {T : Type*} [AddCommMonoid T] (f : Fin 6 → T) :
    (∑ i, f i) = f 0+(f 1+f 2+f 3+f 4+f 5) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_five]
  rfl

private theorem cost_form (U : Unitary4) (x : Fin 6 → ℝ) (h : Within U x) :
    let m := ordinaryCost (weight U)
    x 0*m 0+x 1*m 1+x 2*m 2+x 3*m 3+x 4*m 4+x 5*m 9 < 2*canonicalObstruction (weight U) := by
  change (∑ i, x i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional at h
  rw [sum_six] at h
  change x 0*ordinaryCost (weight U) 0 + (x 1*ordinaryCost (weight U) 1+
    x 2*ordinaryCost (weight U) 2+x 3*ordinaryCost (weight U) 3+x 4*ordinaryCost (weight U) 4+
      x 5*ordinaryCost (weight U) 9) < -expectation (weight U) exceptional at h
  dsimp only [canonicalObstruction]
  linarith only [h]

private theorem principal_products (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (h : Within U x) :
    let m := ordinaryCost (weight U)
    let τ := canonicalObstruction (weight U)
    0 < τ ∧ 0 < m 0 ∧ τ^2 ≤ m 0*m 1 ∧ τ^2 ≤ m 0*m 2 := by
  let m := ordinaryCost (weight U)
  let τ := canonicalObstruction (weight U)
  have hcost : x 0*m 0+x 1*m 1+x 2*m 2+x 3*m 3+x 4*m 4+x 5*m 9 < 2*τ := cost_form U x h
  have hτ : 0 < τ := by
    linarith only [hcost,mul_nonneg (hx 0) (ordinaryCost_nonneg U 0),mul_nonneg (hx 1) (ordinaryCost_nonneg U 1),
      mul_nonneg (hx 2) (ordinaryCost_nonneg U 2),mul_nonneg (hx 3) (ordinaryCost_nonneg U 3),
      mul_nonneg (hx 4) (ordinaryCost_nonneg U 4),mul_nonneg (hx 5) (ordinaryCost_nonneg U 9)]
  have hab : τ^2 ≤ m 0*m 1 := unitary_principal_product U 1 2 (by decide) (by decide) (by decide) hτ.le
  have hac : τ^2 ≤ m 0*m 2 := unitary_principal_product U 1 3 (by decide) (by decide) (by decide) hτ.le
  have ha : 0 < m 0 := by
    rcases (ordinaryCost_nonneg U 0).eq_or_lt with hz | hp
    · change 0 = m 0 at hz
      rw [← hz,zero_mul] at hab
      exact False.elim ((not_lt_of_ge hab) (sq_pos_of_pos hτ))
    · exact hp
  exact ⟨hτ,ha,hab,hac⟩

/-- The principal compression leaves both shifted CCF inequalities strict. -/
theorem compressed_ccf (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (h : Within U x) :
    let a := x 0
    let u := 1-a*(x 1+x 2)
    let D := x 3/u
    let E := x 4/u
    let F := x 5/u
    0 < u ∧ 0 < (1+D)*(1+E+a)+F*(1-D*(E+a)) ∧
      0 < (1+E)*(1+D+a)+F*(1-E*(D+a)) := by
  let m := ordinaryCost (weight U)
  let τ := canonicalObstruction (weight U)
  let R := x 3*m 3+x 4*m 4+x 5*m 9
  let u := 1-x 0*(x 1+x 2)
  obtain ⟨hτ,ha,hab,hac⟩ := principal_products U x hx h
  have hR : 0 ≤ R := add_nonneg
    (add_nonneg (mul_nonneg (hx 3) (ordinaryCost_nonneg U 3)) (mul_nonneg (hx 4) (ordinaryCost_nonneg U 4)))
    (mul_nonneg (hx 5) (ordinaryCost_nonneg U 9))
  have hc : x 0*m 0+x 1*m 1+x 2*m 2+R < 2*τ := by
    dsimp only [R]
    linarith only [cost_form U x h]
  obtain ⟨hu,hcost⟩ := SpectralOrbit.compress_principal_budget hτ ha (hx 0) (hx 1) (hx 2) hR hab hac hc
  change 0 < u at hu
  have hcost' : x 0*m 0+(x 3/u)*m 3+(x 4/u)*m 4+(x 5/u)*m 9 < 2*τ := by
    simpa only [R,add_div,mul_div_right_comm,← add_assoc] using hcost
  obtain ⟨hleft,hright⟩ := CanonicalCrossedBudget.unitary_shifted_ccf U (x 0) (x 3/u) (x 4/u) (x 5/u)
    (hx 0) (div_nonneg (hx 3) hu.le) (div_nonneg (hx 4) hu.le) (div_nonneg (hx 5) hu.le) hcost'
  exact ⟨hu,by simpa only [← add_assoc] using hleft,by simpa only [← add_assoc] using hright⟩

/-- The merged singleton and the central crossed block reserve their harmonic cost. -/
theorem harmonic (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (h : Within U x) :
    x 0*(x 1+x 2+(x 3+x 4)*x 5/(x 3+x 4+x 5)) < 1 := by
  let m := ordinaryCost (weight U)
  let τ := canonicalObstruction (weight U)
  let A := Real.sqrt (m 0)
  let F := Real.sqrt (m 9)
  obtain ⟨hτ,ha,hab,hac⟩ := principal_products U x (fun i => (hx i).le) h
  have hA : A^2 = m 0 := Real.sq_sqrt ha.le
  have hF : F^2 = m 9 := Real.sq_sqrt (ordinaryCost_nonneg U 9)
  have hcost := cost_form U x h
  have hw : ∃ Y : ℝ, 0 ≤ Y ∧ τ ≤ A*(Y+F) ∧ (x 3+x 4)*Y^2 ≤ x 3*m 3+x 4*m 4 := by
    rcases le_total (m 3) (m 4) with hm | hm
    · refine ⟨Real.sqrt (m 3),Real.sqrt_nonneg _,CanonicalMatrixBudget.unitary_dcf U,?_⟩
      rw [Real.sq_sqrt (ordinaryCost_nonneg U 3)]
      nlinarith only [mul_le_mul_of_nonneg_left hm (hx 4).le]
    · refine ⟨Real.sqrt (m 4),Real.sqrt_nonneg _,CanonicalCrossedBudget.unitary_dcf_other_singleton U,?_⟩
      rw [Real.sq_sqrt (ordinaryCost_nonneg U 4)]
      nlinarith only [mul_le_mul_of_nonneg_left hm (hx 3).le]
  obtain ⟨Y,hY,hroot,hYcost⟩ := hw
  apply SpectralOrbit.principal_harmonic_star (A := A) (B := m 1) (C := m 2) (Y := Y) (F := F)
    hτ (Real.sqrt_pos.mpr ha) hY (Real.sqrt_nonneg _) (hx 0).le (hx 1).le (hx 2).le
    (add_nonneg (hx 3).le (hx 4).le) (hx 5).le (add_pos (add_pos (hx 3) (hx 4)) (hx 5))
  · simpa only [hA] using hab
  · simpa only [hA] using hac
  · exact hroot
  · rw [hA,hF]
    linarith only [hYcost,hcost]

end OMA.MDO4.SixPrincipalSingletonCosts
