import MDO4.CommonImaginaryQuadrics

/-! Sign of a two-dimensional kernel form from its determinant pencil. -/
namespace OMA.MDO4.KernelPencilSign

open scoped Matrix
open Matrix SpectralCubic
open SpectralMatching (hessian)

/-- A nonnegative determinant and a nonpositive oriented mixed coefficient with a
positive definite form imply that the oriented quadratic form is nonpositive. -/
theorem quadratic_nonpos_of_pencil {e f h u v w : ℝ} (ε : ℝ)
    (he : 0 < e) (hE : 0 < e*h - f^2) (hG : 0 ≤ u*w - v^2)
    (hmix : ε * (e*w + h*u - 2*f*v) ≤ 0) (s t : ℝ) :
    ε * (u*s^2 + 2*v*s*t + w*t^2) ≤ 0 := by
  let a := ε*u
  let b := ε*v
  let c := ε*w
  have hdet : 0 ≤ a*c - b^2 := calc
    0 ≤ ε^2 * (u*w - v^2) := mul_nonneg (sq_nonneg _) hG
    _ = a*c - b^2 := by dsimp [a, b, c]; ring
  have htrace : e*c + h*a - 2*f*b ≤ 0 := calc
    _ = ε * (e*w + h*u - 2*f*v) := by dsimp [a, b, c]; ring
    _ ≤ 0 := hmix
  have ha : a ≤ 0 := by
    by_contra! hp
    have hpos : 0 < (e*b - f*a)^2 + (e*h - f^2)*a^2 + e^2*(a*c - b^2) :=
      add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hE (sq_pos_of_pos hp)))
        (mul_nonneg (sq_nonneg _) hdet)
    have heq : e*a*(e*c + h*a - 2*f*b) =
        (e*b - f*a)^2 + (e*h - f^2)*a^2 + e^2*(a*c - b^2) := by ring
    rw [← heq] at hpos
    exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg he.le hp.le) htrace)
  calc
    ε * (u*s^2 + 2*v*s*t + w*t^2) = a*s^2 + 2*b*s*t + c*t^2 := by
      dsimp [a, b, c]
      ring
    _ ≤ 0 := by
      rcases lt_or_eq_of_le ha with hn | hz
      · apply nonpos_of_mul_nonneg_right _ hn
        calc
          0 ≤ (a*s + b*t)^2 + (a*c - b^2)*t^2 :=
            add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
          _ = a*(a*s^2 + 2*b*s*t + c*t^2) := by ring
      · rw [hz, zero_mul, zero_sub] at hdet
        have hb : b = 0 := by
          by_contra hne
          linarith only [hdet, sq_pos_of_ne_zero hne]
        have hc : c ≤ 0 := nonpos_of_mul_nonpos_right (by simpa [hz, hb] using htrace) he
        simpa [hz, hb] using mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg t)

/-- The two-dimensional pencil signs on a spanning pair of the Hessian kernel exclude
a matching lift when the real coordinates have strictly positive oriented quadratic value. -/
theorem no_rank_two_of_kernel_pencil (x p q : Fin 14 → ℝ) (ε : ℝ) {e f h : ℝ}
    (hx : 0 < ε * quadratic x)
    (hspan : ∀ y : Fin 14 → ℝ, hessian x *ᵥ y = 0 → ∃ s t : ℝ, y = s • p + t • q)
    (he : 0 < e) (hE : 0 < e*h - f^2)
    (hG : 0 ≤ quadratic p * quadratic q - (polar p ones q)^2)
    (hmix : ε * (e*quadratic q + h*quadratic p - 2*f*polar p ones q) ≤ 0)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (hM : M.rank ≤ 2) :
    (fun i => (coordinates M i).re) ≠ x := by
  apply CommonImaginaryQuadrics.no_rank_two_of_quadratic_sign x ε hx _ M hM
  intro y hk
  obtain ⟨s, t, rfl⟩ := hspan y hk
  have hform : quadratic (s • p + t • q) =
      quadratic p * s^2 + 2*polar p ones q*s*t + quadratic q * t^2 := by
    have hsym := polar_exchange_outer p (ones : Fin 14 → ℝ) q
    unfold quadratic
    simp only [polar, add_dotProduct, smul_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul,
      dotProduct_add, dotProduct_smul, smul_eq_mul] at hsym ⊢
    rw [← hsym]
    ring
  rw [hform]
  exact quadratic_nonpos_of_pencil ε he hE hG hmix s t

end OMA.MDO4.KernelPencilSign
