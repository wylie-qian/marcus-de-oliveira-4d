import MDO4.MatchingDetCertificate

/-! Integral simultaneous triangular forms on two principal and nonprincipal block slices. -/
namespace OMA.MDO4.MixedPairFlags

open Matrix SpectralMatching SpectralCubic
open MatchingDetCertificate (map_hessian)

abbrev VZ := Fin 14 → ℤ
abbrev MZ := Matrix (Fin 14) (Fin 14) ℤ

def castV (u : VZ) : Fin 14 → ℝ := (Int.castRingHom ℝ) ∘ u

private def conjugated (L R : MZ) (v : VZ) : MZ := Matrix.mulᵣ (Matrix.mulᵣ L (hessian v)) R

/-- Two-sided integer changes of basis make all three summands upper triangular
and make the reference strictly positive on the diagonal. -/
private structure PositiveFlag (L R : MZ) (u v w : VZ) : Prop where
  lower : ∀ i j, ¬ j < i ∨ conjugated L R u i j = 0 ∧
    conjugated L R v i j = 0 ∧ conjugated L R w i j = 0
  diagonal : ∀ i, 0 < conjugated L R u i i ∧
    0 ≤ conjugated L R v i i ∧ 0 ≤ conjugated L R w i i

private theorem det_ne_zero_of_flag {L R : MZ} {u v w : VZ} (h : PositiveFlag L R u v w)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (hessian (castV u + x • castV v + y • castV w)).det ≠ 0 := by
  let f := Int.castRingHom ℝ
  let A := hessian (castV u + x • castV v + y • castV w)
  let B := (L.map f) * A * (R.map f)
  have heq : B = (conjugated L R u).map f + x • (conjugated L R v).map f +
      y • (conjugated L R w).map f := by
    dsimp only [B, A, castV, f, conjugated]
    simp only [hessian_add, hessian_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mulᵣ_eq, Matrix.map_mul, map_hessian]
  have he (i j : Fin 14) : B i j = (conjugated L R u i j : ℝ) +
      x * (conjugated L R v i j : ℝ) + y * (conjugated L R w i j : ℝ) := by
    rw [heq]
    rfl
  have hupper : B.IsUpperTriangular := by
    intro i j hij
    obtain ⟨h₀,h₁,h₂⟩ := (h.lower i j).resolve_left (not_not_intro hij)
    simp [he, h₀, h₁, h₂]
  have hdiag (i : Fin 14) : 0 < B i i := by
    rw [he]
    obtain ⟨h₀,h₁,h₂⟩ := h.diagonal i
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (Int.cast_pos.mpr h₀) (mul_nonneg hx (Int.cast_nonneg h₁)))
      (mul_nonneg hy (Int.cast_nonneg h₂))
  have hdet : B.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hupper]
    exact (Finset.prod_pos fun i _ => hdiag i).ne'
  intro hn
  apply hdet
  simp [B, Matrix.det_mul, A, hn]

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

def atReference : VZ := ![-1,0,0,0,1,0,1,1,1,1,0,1,1,1]
def atPrincipal : VZ := ![-1,-1,0,0,0,-1,-1,0,0,0,0,0,0,0]

def other3 : VZ := ![0,0,0,0,0,1,1,1,1,1,1,1,1,1]

private def left3 : MZ :=
  !![0, 0, 0, 1, -1, 0, 0, 1, 1, -1, -1, 1, 0, -1;
    0, 0, -2, -1, -1, 0, 0, -1, -1, -1, -1, 1, 0, -1;
    0, 0, 0, 1, -1, 0, 0, -1, 1, -1, 1, 1, 0, 1;
    0, 0, 0, -1, -1, 0, 0, 1, 1, -1, -1, -1, -2, -1;
    1, 0, 2, 1, 0, 0, 1, 0, 2, 0, 1, 0, -1, 2;
    1, 0, 0, -1, 0, 0, -1, 0, -2, 0, -1, 0, 1, -2;
    -1, -2, 0, -1, 0, 0, -1, 0, -2, 0, 1, 0, 1, 0;
    0, 0, -2, 0, 0, 0, 0, 0, -2, 2, 0, 2, 4, -2;
    0, 0, 0, 0, -2, 0, 0, 0, 2, -2, -2, -2, -4, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1, -1, 0;
    0, 1, 0, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 0;
    1, 3, 0, 0, 2, 1, 3, 0, 0, 1, 1, 0, 0, 3;
    -1, 1, 0, 0, 2, -1, 1, 0, 0, 1, 1, 0, 0, 3;
    1, 1, 0, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1]

private def right3 : MZ :=
  !![1, 0, 1, 1, 1, 1, 2, 1, 0, 3, 1, 1, 0, 0;
    1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0;
    1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1;
    1, 0, -1, -1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 1, 1, 0, 1, 0, -1, 2, 0, 0, 0, 0;
    0, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0;
    0, 1, -1, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem flag3 : PositiveFlag left3 right3 atReference atPrincipal other3 := by
  constructor
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel

/-- Strict nonsingularity on the ordinary pair with second axis 3. -/
theorem nonsingular3 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (hessian (castV atReference + x • castV atPrincipal + y • castV other3)).det ≠ 0 :=
  det_ne_zero_of_flag flag3 hx hy

def other7 : VZ := ![0,0,-1,-1,0,0,0,0,0,0,-1,-1,0,0]

private def left7 : MZ :=
  !![0, 0, 0, 1, -1, 0, 0, 1, 1, -1, -1, 1, 0, -1;
    1, 0, 0, -1, 0, 0, 1, 0, 0, 0, -1, 0, -1, 0;
    0, 0, 0, -1, 1, 0, 0, -1, -1, -1, -1, -1, -2, 1;
    -1, -2, 0, -2, -1, 0, -1, 1, -1, -1, 0, -1, -1, -1;
    0, 0, 0, 1, -1, 0, 0, -1, 1, -1, 1, 1, 0, 1;
    0, 0, 2, 1, 1, 0, 0, 1, 1, 1, 1, -1, 0, 1;
    1, 0, 0, -1, 0, 0, -1, 0, -2, 0, -1, 0, 1, -2;
    0, 0, 0, 1, 1, 0, 0, -1, -1, 1, 1, 1, 2, 1;
    1, 2, 2, 2, 3, 0, 1, 1, 1, 3, 2, 1, 3, 1;
    -1, -2, -2, -2, -1, 0, -1, -1, -1, -1, -2, -1, -1, -1;
    2, 4, 2, 2, 4, 0, 2, 0, 2, 2, 2, 0, 2, 2;
    2, 4, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0;
    0, 2, 0, 0, 2, -2, 0, -2, 0, 0, 0, 0, 0, 0;
    0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0]

private def right7 : MZ :=
  !![1, 1, 0, 1, 1, 1, 0, 1, 1, 2, 0, 1, 0, 0;
    1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1;
    1, 0, 0, 1, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0;
    1, 0, 0, 0, -1, 1, 0, 1, -1, 0, 0, 0, 1, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 1, 1, -1, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]

private theorem flag7 : PositiveFlag left7 right7 atReference atPrincipal other7 := by
  constructor
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel

/-- Strict nonsingularity on the ordinary pair with second axis 7. -/
theorem nonsingular7 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (hessian (castV atReference + x • castV atPrincipal + y • castV other7)).det ≠ 0 :=
  det_ne_zero_of_flag flag7 hx hy

end OMA.MDO4.MixedPairFlags
