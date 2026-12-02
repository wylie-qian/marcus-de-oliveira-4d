import MDO4.Closure
import MDO4.LiftedBlocks
import MDO4.RealEndpoints
import MDO4.FourPhase
import MDO4.ThreePhase

/-! The exact H2 reduces to real orthogonal matrices. The endpoints and
their common mixing coefficient are chosen before any spectral data. -/

namespace OMA.MDO4

open scoped BigOperators Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Include a real orthogonal matrix in the complex unitary group. -/
noncomputable def complexOrthogonal (O : Matrix.orthogonalGroup n ℝ) :
    unitary (Matrix n n ℂ) := by
  refine ⟨O.val.map Complex.ofReal, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  let F : Matrix n n ℝ →+* Matrix n n ℂ := Complex.ofRealHom.mapMatrix
  have ht : star (F O.val) = F O.val.transpose := by
    ext i j
    change star ((O.val j i : ℝ) : ℂ) = (O.val j i : ℂ)
    simp
  change F O.val * star (F O.val) = 1
  rw [ht, ← map_mul, (Matrix.mem_orthogonalGroup_iff n ℝ).mp O.property, map_one]

private def restrictUnitary {m : Type*} [Fintype m] [DecidableEq m] (e : m ≃ n)
    (U : unitary (Matrix n n ℂ)) : unitary (Matrix m m ℂ) := by
  refine ⟨U.val.submatrix e e, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  change U.val.submatrix e e * (star U.val).submatrix e e = 1
  have h : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
  rw [Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]

private theorem phaseData (hn : Fintype.card n = 4) (U : unitary (Matrix n n ℂ)) :
    ∃ (p q : n → ℂ) (s t : n → ℝ), (∀ i, Complex.normSq (p i) = 1) ∧
      (∀ j, Complex.normSq (q j) = 1) ∧ t ⬝ᵥ t = 1 ∧
      ∀ i j, (p i * U.val i j * q j).im = s i * t j := by
  let e := Fintype.equivFinOfCardEq hn
  obtain ⟨p, q, s, t, hp, hq, ht, _, _, h⟩ := FourPhase.exists_phases_rank_one_im_of_three
    ThreePhase.exists_row_phases_rank_one_im (restrictUnitary e.symm U)
  refine ⟨p ∘ e, q ∘ e, s ∘ e, t ∘ e, fun i => hp _, fun j => hq _, ?_, ?_⟩
  · exact (Equiv.sum_comp e (fun j => t j * t j)).trans ht
  · intro i j
    simpa [restrictUnitary, Function.comp_def] using h (e i) (e j)

/-- Two real orthogonal matrices and one coefficient reproduce all block masses
of a four-dimensional unitary at once. -/
theorem exists_two_real_block_laws (hn : Fintype.card n = 4) (U : unitary (Matrix n n ℂ)) :
    ∃ (P Q : Matrix.orthogonalGroup n ℝ) (a : ℝ), a ∈ Set.Icc 0 1 ∧
      ∀ I J : Finset n, blockMass (weight U) I J =
        a * blockMass (weight (complexOrthogonal P)) I J +
        (1 - a) * blockMass (weight (complexOrthogonal Q)) I J := by
  obtain ⟨p, q, s, t, hp, hq, ht, hi⟩ := phaseData hn U
  let V := FourPhase.phaseDiagonal p hp * U * FourPhase.phaseDiagonal q hq
  have hV (i j : n) : V.val i j = p i * U.val i j * q j := by
    change (Matrix.diagonal p * U.val * Matrix.diagonal q) i j = _
    simp
  have hweight : weight V = weight U := funext (weight_eq_of_phase_gauge U V p q hp hq hV)
  obtain ⟨A, u, z, hz, hA, hP, hQ⟩ := RealEndpoints.real_endpoints_of_rank_one_im V s t ht
    (fun i j => (congrArg Complex.im (hV i j)).trans (hi i j))
  let P : Matrix.orthogonalGroup n ℝ := ⟨_, hP⟩
  let Q : Matrix.orthogonalGroup n ℝ := ⟨_, hQ⟩
  have hz2 : z.re * z.re + z.im * z.im = 1 := hz
  have hzle : z.re ≤ 1 := by nlinarith [sq_nonneg z.im, sq_nonneg (z.re - 1)]
  have hzge : -1 ≤ z.re := by nlinarith [sq_nonneg z.im, sq_nonneg (z.re + 1)]
  refine ⟨P, Q, (1 + z.re) / 2, ⟨by linarith, by linarith⟩, fun I J => ?_⟩
  rw [← hweight, show 1 - (1 + z.re) / 2 = (1 - z.re) / 2 by ring]
  exact blockMass_of_phase_pencil V (complexOrthogonal P) (complexOrthogonal Q) A u t z hz
    (fun i j => congrArg (fun M : Matrix n n ℂ => M i j) hA)
    (fun _ _ => rfl) (fun _ _ => rfl) I J

/-- With the accepted H1, the original H2 is equivalent to rational support
tests on real orthogonal matrices and every ordered triple fixed in advance. -/
theorem remaining_H2_iff_real_rational_support :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 ↔
    ∀ (n : Type) [Fintype n] [DecidableEq n], Fintype.card n = 4 →
      ∀ (O : Matrix.orthogonalGroup n ℝ) (i j l : n), i ≠ j → i ≠ l → j ≠ l →
        ∀ q : n → ℚ × ℚ, Function.Injective q → ∀ a : Fin 4 → ℚ,
          DenseNodes.HasSupport (weight (complexOrthogonal O)) i j l
            (DenseNodes.gaussianNodes q) (DenseNodes.coordinateFunctional (fun k => a k)) := by
  rw [remaining_H2_iff_rational_support]
  constructor
  · intro H n _ _ hn O
    exact H n hn (complexOrthogonal O)
  · intro H n _ _ hn U i j l hij hil hjl q hq a
    obtain ⟨P, Q, b, hb, h⟩ := exists_two_real_block_laws hn U
    exact hasSupport_of_block_mixture _ _ _ b (1 - b) hb.1 (sub_nonneg.mpr hb.2) (by ring)
      h i j l hij hil hjl _ _ (H n hn P i j l hij hil hjl q hq a)
      (H n hn Q i j l hij hil hjl q hq a)

end OMA.MDO4
