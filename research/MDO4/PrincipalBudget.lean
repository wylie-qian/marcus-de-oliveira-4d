import MDO4.SpectralOrbit

/-! Restrictions on principal coefficients of a strictly violating gap. -/

namespace OMA.MDO4.SpectralOrbit

/-- With two pair-product lower bounds, a strict budget bounds one coefficient
times the sum of the other two. The second or third coefficient may vanish. -/
theorem principal_star_budget {τ A B C x y z : ℝ} (hτ : 0 < τ) (hA : 0 ≤ A)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hAB : τ^2 ≤ A*B) (hAC : τ^2 ≤ A*C)
    (hcost : x*A + y*B + z*C < 2*τ) : x*(y+z) < 1 := by
  have hA' : 0 < A := by
    rcases hA.eq_or_lt with h | h
    · rw [← h, zero_mul] at hAB
      nlinarith only [hAB, sq_pos_of_pos hτ]
    · exact h
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  · have hsum : x*A^2+(y+z)*τ^2 < 2*τ*A := by
      nlinarith only [mul_lt_mul_of_pos_right hcost hA',
        mul_le_mul_of_nonneg_left hAB hy, mul_le_mul_of_nonneg_left hAC hz]
    by_contra! hbig
    nlinarith only [mul_lt_mul_of_pos_left hsum h, sq_nonneg (x*A-τ),
      mul_le_mul_of_nonneg_right hbig (sq_nonneg τ)]

/-- For a genuine unitary and three principal block masses, strict support
failure forces the stated inequality in the ordinary block coordinates. -/
theorem unitary_principal_star_budget (U : Unitary4) (i j k : Fin 4)
    (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hij : i ≠ j) (hik : i ≠ k)
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hτ : 0 < obstruction (weight U))
    (hcost : x*principal (weight U) i + y*principal (weight U) j +
      z*principal (weight U) k < 2*obstruction (weight U)) : x*(y+z) < 1 := by
  have hP (n : Fin 4) (hn : n ≠ 0) (hin : i ≠ n) :
      obstruction (weight U)^2 ≤ principal (weight U) i * principal (weight U) n := by
    have hp := mul_nonneg (principal_nonnegative U i hi) (principal_nonnegative U n hn)
    rw [← Real.sq_sqrt hp]
    exact (sq_le_sq₀ hτ.le (Real.sqrt_nonneg _)).2
      (obstruction_le_principal_of_indices U i n hi hn hin)
  exact principal_star_budget hτ (principal_nonnegative U i hi)
    hx hy hz (hP j hj hij) (hP k hk hik) hcost

end OMA.MDO4.SpectralOrbit
