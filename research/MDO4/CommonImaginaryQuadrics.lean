import MDO4.SpectralCubic

/-! Obstructions to lifting real matching scores through the common imaginary quadrics. -/
namespace OMA.MDO4.CommonImaginaryQuadrics

open scoped BigOperators Matrix
open Matrix SpectralCubic
open SpectralMatching (hessian)

/-- The imaginary coordinates of a rank-at-most-two lift obey both Hessian equations. -/
theorem quadrics_of_rank_le_two (M : Matrix (Fin 4) (Fin 4) ℂ) (hM : M.rank ≤ 2)
    {x : Fin 14 → ℝ} (hx : (fun i => (coordinates M i).re) = x) :
    let y := fun i => (coordinates M i).im
    hessian x *ᵥ y = 0 ∧ hessian y *ᵥ y = hessian x *ᵥ x := by
  have h := real_imag_quadrics (coordinates M) (hessian_coordinates_of_rank_le_two M hM)
  dsimp only at h ⊢
  rw [hx] at h
  exact ⟨h.1, h.2.symm⟩

/-- The real and imaginary parts must have the same fixed quadratic value.
An orientation `ε` permits either sign to exclude a lift. -/
theorem no_rank_two_of_quadratic_sign (x : Fin 14 → ℝ) (ε : ℝ)
    (hx : 0 < ε * quadratic x)
    (hkernel : ∀ y : Fin 14 → ℝ, hessian x *ᵥ y = 0 → ε * quadratic y ≤ 0)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (hM : M.rank ≤ 2) :
    (fun i => (coordinates M i).re) ≠ x := by
  intro hreal
  obtain ⟨hk, hq⟩ := quadrics_of_rank_le_two M hM hreal
  have he : quadratic (fun i => (coordinates M i).im) = quadratic x :=
    polar_eq_of_quadrics _ _ hq ones
  have hy := hkernel _ hk
  rw [he] at hy
  exact hx.not_ge hy

/-- A negative oriented first Gram entry and nonnegative Gram determinant
give a nonpositive oriented quadratic on a spanning pair for the kernel. -/
theorem quadratic_kernel_nonpos_of_gram (x u v : Fin 14 → ℝ) (ε : ℝ)
    (hspan : ∀ y : Fin 14 → ℝ, hessian x *ᵥ y = 0 → ∃ s t : ℝ, y = s • u + t • v)
    (hu : ε * quadratic u < 0)
    (hdet : 0 ≤ quadratic u * quadratic v - (polar u ones v)^2) :
    ∀ y : Fin 14 → ℝ, hessian x *ᵥ y = 0 → ε * quadratic y ≤ 0 := by
  intro y hk
  obtain ⟨s, t, rfl⟩ := hspan y hk
  have hvalue : quadratic (s • u + t • v) =
      s^2 * quadratic u + 2*s*t*polar u ones v + t^2 * quadratic v := by
    have hsym := polar_exchange_outer u (ones : Fin 14 → ℝ) v
    unfold quadratic
    simp only [polar, add_dotProduct, smul_dotProduct, mulVec_add, mulVec_smul,
      dotProduct_add, dotProduct_smul, smul_eq_mul] at hsym ⊢
    rw [← hsym]
    ring
  apply nonpos_of_mul_nonneg_right _ hu
  calc
    0 ≤ ε^2 * ((quadratic u * s + polar u ones v * t)^2 +
        (quadratic u * quadratic v - (polar u ones v)^2)*t^2) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _)))
    _ = (ε * quadratic u) * (ε * quadratic (s • u + t • v)) := by
      rw [hvalue]
      ring

/-- The coefficients of `s²`, `s*t`, `t²` and the right-hand side on a kernel plane. -/
def coefficientTable {R : Type*} [CommRing R] (x v w : Fin 14 → R) : Matrix (Fin 14) (Fin 4) R :=
  fun i => ![(hessian v *ᵥ v) i, 2 * (hessian v *ᵥ w) i, (hessian w *ᵥ w) i, (hessian x *ᵥ x) i]

theorem coefficientTable_mulVec {R : Type*} [CommRing R] (x v w : Fin 14 → R) (s t : R) :
    coefficientTable x v w *ᵥ ![s^2, s*t, t^2, -1] =
      hessian (s • v + t • w) *ᵥ (s • v + t • w) - hessian x *ᵥ x := by
  funext i
  simp only [hessian_add, hessian_smul, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul,
    hessian_mulVec_swap w v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp [coefficientTable, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.cons_val_two, Matrix.cons_val_three]
  ring

/-- Multiplication by this matrix selects two actual rows. -/
def selectRows {R : Type*} [Zero R] [One R] (i j : Fin 14) : Matrix (Fin 2) (Fin 14) R :=
  (1 : Matrix (Fin 14) (Fin 14) R).submatrix ![i,j] id

@[simp] theorem selectRows_mul (i j : Fin 14) (T : Matrix (Fin 14) (Fin 4) ℝ) :
    (selectRows i j * T : Matrix (Fin 2) (Fin 4) ℝ) = T.submatrix ![i,j] id := by
  ext r c
  change (∑ k : Fin 14, (if (![i,j] : Fin 2 → Fin 14) r = k then (1 : ℝ) else 0) * T k c) = T (![i,j] r) c
  simp [ite_mul]

/-- Take two linear combinations of the original equations and read off their scalar forms. -/
theorem equations_of_rows {x v w : Fin 14 → ℝ} {s t a b α β : ℝ}
    (L : Matrix (Fin 2) (Fin 14) ℝ)
    (hrows : L * coefficientTable x v w = !![1,0,-α,a; 0,1,-β,b])
    (hq : hessian (s • v + t • w) *ᵥ (s • v + t • w) = hessian x *ᵥ x) :
    s^2 = a + α*t^2 ∧ s*t = b + β*t^2 := by
  have hzero : coefficientTable x v w *ᵥ ![s^2, s*t, t^2, -1] = 0 := by
    rw [coefficientTable_mulVec, hq, sub_self]
  have hpair : (!![1,0,-α,a; 0,1,-β,b] : Matrix (Fin 2) (Fin 4) ℝ) *ᵥ ![s^2, s*t, t^2, -1] = 0 := by
    rw [← hrows, ← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]
  have h₀ := congrFun hpair 0
  have h₁ := congrFun hpair 1
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three] at h₀ h₁
  exact ⟨by linear_combination h₀, by linear_combination h₁⟩

theorem completed_square {s t a b α β : ℝ} (hs : s^2 = a + α*t^2) (hst : s*t = b + β*t^2) :
    (s - β*t)^2 + (β^2 - α)*t^2 = a - 2*β*b := by
  linear_combination hs - (2*β)*hst

/-- Two certified row combinations and a nonnegative completed square exclude a matching lift. -/
theorem no_rank_two_of_rows (x v w : Fin 14 → ℝ) (L : Matrix (Fin 2) (Fin 14) ℝ)
    {a b α β : ℝ}
    (hkernel : ∀ y, hessian x *ᵥ y = 0 → ∃ s t : ℝ, y = s • v + t • w)
    (hrows : L * coefficientTable x v w = !![1,0,-α,a; 0,1,-β,b])
    (hcoeff : 0 ≤ β^2 - α) (hneg : a - 2*β*b < 0)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (hM : M.rank ≤ 2) :
    (fun i => (coordinates M i).re) ≠ x := by
  intro hx
  obtain ⟨hk, hq⟩ := quadrics_of_rank_le_two M hM hx
  obtain ⟨s, t, hy⟩ := hkernel _ hk
  rw [hy] at hq
  obtain ⟨hs, hst⟩ := equations_of_rows L hrows hq
  rw [← completed_square hs hst] at hneg
  exact (not_lt_of_ge (add_nonneg (sq_nonneg _) (mul_nonneg hcoeff (sq_nonneg _)))) hneg

end OMA.MDO4.CommonImaginaryQuadrics
