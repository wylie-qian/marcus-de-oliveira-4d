import MDO4.PrincipalCharts

/-! Reserve a harmonic cost from a singleton and crossed block under one principal mass. -/
namespace OMA.MDO4.HarmonicPrincipalBudget

open scoped BigOperators Matrix
open SpectralOrbit (Unitary4)
open CanonicalMatrixBudget (canonicalObstruction unitary_principal_product)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open BudgetSymmetry (stabilizerUnitary ordinaryCost_stabilizer exceptional_stabilizer)

def axes : Fin 5 ↪ Fin 13 := ⟨![0,1,2,3,7],by decide +kernel⟩

private theorem root_bound (U : Unitary4) :
    canonicalObstruction (weight U) ≤ Real.sqrt (ordinaryCost (weight U) 2) *
      (Real.sqrt (ordinaryCost (weight U) 3) + Real.sqrt (ordinaryCost (weight U) 7)) := by
  have h := CanonicalMatrixBudget.unitary_dcf (stabilizerUnitary 4 U)
  have h₀ : ContactOrbitData.axis 4 0 = 2 := by decide +kernel
  have h₃ : ContactOrbitData.axis 4 3 = 3 := by decide +kernel
  have h₉ : ContactOrbitData.axis 4 9 = 7 := by decide +kernel
  simpa only [canonicalObstruction, exceptional_stabilizer, ordinaryCost_stabilizer, h₀, h₃, h₉] using h

/-- The harmonic mean here is half the usual harmonic mean. Its coefficient reserves
the cost of both indicated nonprincipal axes on an actual unitary budget. -/
theorem reserve (U : Unitary4) (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i)
    (hc : (∑ i, z i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    z 2*(z 0+z 1+z 3*z 4/(z 3+z 4)) < 1 := by
  let τ := canonicalObstruction (weight U)
  let m := ordinaryCost (weight U)
  have hm (i : Fin 13) : 0 ≤ m i := ordinaryCost_nonneg U i
  have hh : z 0*m 0+z 1*m 1+z 2*m 2+z 3*m 3+z 4*m 7 < 2*τ := by
    have h : z 0*m 0+z 1*m 1+z 2*m 2+z 3*m 3+z 4*m 7 < -expectation (weight U) exceptional := by
      simpa only [Fin.sum_univ_five, show axes 0 = 0 by decide, show axes 1 = 1 by decide,
        show axes 2 = 2 by decide, show axes 3 = 3 by decide, show axes 4 = 7 by decide, m] using hc
    dsimp only [τ,canonicalObstruction]
    linarith
  have ht : 0 < τ := by
    linarith only [hh,mul_nonneg (hz 0).le (hm 0),mul_nonneg (hz 1).le (hm 1),
      mul_nonneg (hz 2).le (hm 2),mul_nonneg (hz 3).le (hm 3),mul_nonneg (hz 4).le (hm 7)]
  have h20 : τ^2 ≤ m 2*m 0 := unitary_principal_product U 3 1 (by decide) (by decide) (by decide) ht.le
  have h21 : τ^2 ≤ m 2*m 1 := unitary_principal_product U 3 2 (by decide) (by decide) (by decide) ht.le
  have hp : 0 < m 2 := by
    rcases (hm 2).eq_or_lt with h | h
    · rw [← h,zero_mul] at h20
      exact False.elim ((not_lt_of_ge h20) (sq_pos_of_pos ht))
    · exact h
  apply SpectralOrbit.principal_harmonic_star (A := Real.sqrt (m 2)) (B := m 0) (C := m 1)
    (Y := Real.sqrt (m 3)) (F := Real.sqrt (m 7)) ht (Real.sqrt_pos.mpr hp) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (hz 2).le (hz 0).le (hz 1).le (hz 3).le (hz 4).le (add_pos (hz 3) (hz 4))
  · simpa only [Real.sq_sqrt (hm 2)] using h20
  · simpa only [Real.sq_sqrt (hm 2)] using h21
  · exact root_bound U
  · rw [Real.sq_sqrt (hm 2), Real.sq_sqrt (hm 3), Real.sq_sqrt (hm 7)]
    linarith only [hh]

/-- Positive chart parameters for the two nonprincipal ordinates, including their common denominator. -/
theorem parameters {a b c y f : ℝ} (ha : 0 < a) (hy : 0 < y) (hf : 0 < f)
    (h : a*(b+c+y*f/(y+f)) < 1) :
    ∃ t r : ℝ, 0 < t ∧ 0 < r ∧
      y*(a*(1+t)) = (1-a*(b+c))*t*(1+r) ∧
      f*(a*(1+t))*r = (1-a*(b+c))*t*(1+r) := by
  let H := y*f/(y+f)
  let δ := 1-a*(b+c)-a*H
  have hH : 0 < H := div_pos (mul_pos hy hf) (add_pos hy hf)
  have hδ : 0 < δ := by dsimp only [δ,H]; linarith only [h]
  refine ⟨a*H/δ,y/f,div_pos (mul_pos ha hH) hδ,div_pos hy hf,?_,?_⟩
  all_goals
    field_simp [hδ.ne',hf.ne']
    dsimp only [δ,H]
    field_simp [(add_pos hy hf).ne']
    ring

end OMA.MDO4.HarmonicPrincipalBudget
