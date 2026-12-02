import MDO4.ThreeAxisPositivity

/-! Crossed-pair inequalities after assigning either singleton cost to the second minor. -/

namespace OMA.MDO4.SixTwoSingletonCosts

open SpectralOrbit (Unitary4 crossed_pair_cost_pos)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open CanonicalMatrixBudget (canonicalObstruction)

private theorem clip_bound {τ A F G X : ℝ} (hF : 0 ≤ F) (hX : 0 ≤ X)
    (hpair : 2*τ ≤ A^2+2*A*(F+G)+2*F*G) (hsingle : τ ≤ A*(X+F)) :
    2*τ ≤ A^2+2*A*(F+min G X)+2*F*min G X := by
  rcases le_total G X with h | h
  · rwa [min_eq_left h]
  · rw [min_eq_right h]
    nlinarith only [hsingle, sq_nonneg A, mul_nonneg hF hX]

/-- Any selected singleton charges can be assigned to the second crossed minor.
The three actual matrix bounds continue to hold after clipping its root. -/
theorem shifted_dff_pos (U : Unitary4) (first second : Bool) {a c d f g : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hcost : let m := ordinaryCost (weight U)
      a*m 0+c*m 3+d*m 4+f*m 9+g*m 10 < -expectation (weight U) exceptional) :
    let H := g+(if first then c else 0)+(if second then d else 0)
    0 < (1+f)*(1+H)+a*(1-f*H) ∧
    0 < (a^2+a+1)*(f+H)+1+a+(1+a-2*a^2)*f*H := by
  let m := ordinaryCost (weight U)
  let τ := canonicalObstruction (weight U)
  let A := Real.sqrt (m 0)
  let X := Real.sqrt (m 3)
  let Y := Real.sqrt (m 4)
  let F := Real.sqrt (m 9)
  let G := Real.sqrt (m 10)
  let T := if first then min G X else G
  let Z := if second then min T Y else T
  let H := g+(if first then c else 0)+(if second then d else 0)
  have hm (i : Fin 13) : 0 ≤ m i := ordinaryCost_nonneg U i
  have hA : A^2 = m 0 := Real.sq_sqrt (hm 0)
  have hX : X^2 = m 3 := Real.sq_sqrt (hm 3)
  have hY : Y^2 = m 4 := Real.sq_sqrt (hm 4)
  have hF : F^2 = m 9 := Real.sq_sqrt (hm 9)
  have hG : G^2 = m 10 := Real.sq_sqrt (hm 10)
  have hnX : 0 ≤ X := Real.sqrt_nonneg _
  have hnY : 0 ≤ Y := Real.sqrt_nonneg _
  have hnF : 0 ≤ F := Real.sqrt_nonneg _
  have hnG : 0 ≤ G := Real.sqrt_nonneg _
  have hnT : 0 ≤ T := by
    cases first <;> simp [T,hnG,hnX]
  have hnZ : 0 ≤ Z := by
    cases second <;> simp [Z,hnT,hnY]
  have hTG : T ≤ G := by
    cases first <;> simp [T]
  have hZT : Z ≤ T := by
    cases second <;> simp [Z]
  have hpair : 2*τ ≤ A^2+2*A*(F+G)+2*F*G := by
    rw [hA]
    exact CanonicalCrossedBudget.unitary_dff U
  have hT : 2*τ ≤ A^2+2*A*(F+T)+2*F*T := by
    cases first
    · exact hpair
    · exact clip_bound hnF hnX hpair (CanonicalMatrixBudget.unitary_dcf U)
  have hZ : 2*τ ≤ A^2+2*A*(F+Z)+2*F*Z := by
    cases second
    · exact hT
    · exact clip_bound hnF hnY hT (CanonicalCrossedBudget.unitary_dcf_other_singleton U)
  have hcut (q R : ℝ) (hq : 0 ≤ q) (hqn : Z ≤ R) : q*Z^2 ≤ q*R^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnZ hqn 2) hq
  have hG' : g*Z^2 ≤ g*m 10 := by
    rw [← hG]
    exact hcut g G hg (hZT.trans hTG)
  have hX' : (if first then c else 0)*Z^2 ≤ c*m 3 := by
    cases first
    · simpa using mul_nonneg hc (hm 3)
    · rw [← hX]
      exact hcut c X hc (hZT.trans (min_le_right G X))
  have hY' : (if second then d else 0)*Z^2 ≤ d*m 4 := by
    cases second
    · simpa using mul_nonneg hd (hm 4)
    · rw [← hY]
      exact hcut d Y hd (min_le_right T Y)
  have hτ : -expectation (weight U) exceptional = 2*τ := by
    dsimp [τ, canonicalObstruction]
    ring
  have hcost' : a*A^2+f*F^2+H*Z^2 < 2*τ := by
    rw [hA,hF,← hτ]
    dsimp only [H]
    simp only [add_mul]
    linarith only [hcost,hG',hX',hY']
  have hH : 0 ≤ H := by cases first <;> cases second <;> simp [H] <;> positivity
  have hδ := crossed_pair_cost_pos ha hf hH hZ hcost'
  have hΨ := ThreeAxisPositivity.dff_factor_pos ha hf hH hδ
  refine ⟨hδ,?_⟩
  change 0 < (a^2+a+1)*(f+H)+1+a+(1+a-2*a^2)*f*H
  nlinarith only [hΨ]

end OMA.MDO4.SixTwoSingletonCosts
