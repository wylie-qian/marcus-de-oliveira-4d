import MDO4.RealReduction

/-! A three-dimensional unitary can be made real on a two-dimensional real
plane by multiplying its rows by unit phases. -/

namespace OMA.MDO4.ThreePhase

open scoped BigOperators Matrix ComplexConjugate
open Matrix

private def realRow (A : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) (j : Fin 3) : ℝ := (A i j).re

private def imagRow (A : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) (j : Fin 3) : ℝ := (A i j).im

private def rowNormal (A : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) : Fin 3 → ℝ :=
  realRow A i ⨯₃ imagRow A i

private theorem exists_unit_perpendicular (v : Fin 3 → Fin 3 → ℝ) (hv : (∑ i, v i) = 0) :
    ∃ t : Fin 3 → ℝ, t ⬝ᵥ t = 1 ∧ ∀ i, t ⬝ᵥ v i = 0 := by
  obtain ⟨x, hx0, hx⟩ := RealReduction.exists_common_normal_of_sum_zero v hv
  have hpos : 0 < x ⬝ᵥ x := by
    have hn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
    exact lt_of_le_of_ne hn (Ne.symm (mt dotProduct_self_eq_zero.mp hx0))
  let r := Real.sqrt (x ⬝ᵥ x)
  have hr : r ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : r ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hpos.le
  refine ⟨r⁻¹ • x, ?_, ?_⟩
  · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, ← hsq]
    field_simp [hr]
  · intro i
    rw [smul_dotProduct, hx i, smul_zero]

private theorem exists_row_phase {a b t : Fin 3 → ℝ}
    (ht : t ≠ 0) (h : t ⬝ᵥ (a ⨯₃ b) = 0) :
    ∃ p : ℂ, Complex.normSq p = 1 ∧
      ∃ s : ℝ, ∀ j, (p * (⟨a j, b j⟩ : ℂ)).im = s * t j := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![t, a, b]
  have hd : M.det = 0 := (triple_product_eq_det t a b).symm.trans h
  have hnot : ¬ Function.Injective M.vecMul := by
    rw [Matrix.vecMul_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det M, hd]
    exact not_isUnit_zero
  obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp hnot
  let w := u - v
  have hw0 : w ≠ 0 := sub_ne_zero.mpr hne
  have hwM : w ᵥ* M = 0 := by
    change (u - v) ᵥ* M = 0
    rw [Matrix.sub_vecMul, huv, sub_self]
  have hw (j : Fin 3) : w 0 * t j + w 1 * a j + w 2 * b j = 0 := by
    have he := congrFun hwM j
    change (∑ i, w i * M i j) = 0 at he
    rw [Fin.sum_univ_three] at he
    exact he
  let z : ℂ := ⟨w 2, w 1⟩
  have hz : z ≠ 0 := by
    intro he
    have h2 : w 2 = 0 := congrArg Complex.re he
    have h1 : w 1 = 0 := congrArg Complex.im he
    have h0 : w 0 = 0 := by
      by_contra h0
      apply ht
      funext j
      have hj : w 0 * t j = 0 := by simpa only [h1, h2, zero_mul, add_zero] using hw j
      exact (mul_eq_zero.mp hj).resolve_left h0
    apply hw0
    funext j
    fin_cases j <;> assumption
  let r := Real.sqrt (Complex.normSq z)
  have hpos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hr : r ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : r ^ 2 = Complex.normSq z := Real.sq_sqrt hpos.le
  refine ⟨((r⁻¹ : ℝ) : ℂ) * z, ?_, -(r⁻¹) * w 0, ?_⟩
  · rw [Complex.normSq_mul, Complex.normSq_ofReal, ← hsq]
    field_simp [hr]
  · intro j
    rw [mul_assoc]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    change r⁻¹ * (w 2 * b j + w 1 * a j) = -(r⁻¹) * w 0 * t j
    linear_combination r⁻¹ * hw j

/-- After multiplying by a unit phase in each row, the imaginary part of a
three-dimensional unitary is the outer product of two real vectors. -/
theorem exists_row_phases_rank_one_im (U : unitary (Matrix (Fin 3) (Fin 3) ℂ)) :
    ∃ (t : Fin 3 → ℝ) (p : Fin 3 → ℂ) (s : Fin 3 → ℝ),
      t ⬝ᵥ t = 1 ∧ (∀ i, Complex.normSq (p i) = 1) ∧
        ∀ i j, (p i * U.val i j).im = s i * t j := by
  classical
  have hsum : ∑ i, rowNormal U.val i = 0 := RealReduction.sum_unitary_row_normals U
  obtain ⟨t, ht, hperp⟩ := exists_unit_perpendicular (rowNormal U.val) hsum
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have hu (i : Fin 3) : ∃ p : ℂ, Complex.normSq p = 1 ∧
      ∃ s : ℝ, ∀ j, (p * U.val i j).im = s * t j := by
    have h : t ⬝ᵥ (realRow U.val i ⨯₃ imagRow U.val i) = 0 := hperp i
    obtain ⟨p, hp, s, hs⟩ := exists_row_phase ht0 h
    refine ⟨p, hp, s, fun j => ?_⟩
    have he : (⟨realRow U.val i j, imagRow U.val i j⟩ : ℂ) = U.val i j := by
      apply Complex.ext <;> rfl
    simpa only [he] using hs j
  choose p hp s hs using hu
  exact ⟨t, p, s, ht, hp, hs⟩

/-- The same phases make the restriction to the plane perpendicular to `t` real. -/
theorem exists_row_phases_real_plane (U : unitary (Matrix (Fin 3) (Fin 3) ℂ)) :
    ∃ (t : Fin 3 → ℝ) (p : Fin 3 → ℂ),
      t ⬝ᵥ t = 1 ∧ (∀ i, Complex.normSq (p i) = 1) ∧
        ∀ x : Fin 3 → ℝ, t ⬝ᵥ x = 0 →
          ∀ i, (∑ j, p i * U.val i j * (x j : ℂ)).im = 0 := by
  obtain ⟨t, p, s, ht, hp, hs⟩ := exists_row_phases_rank_one_im U
  refine ⟨t, p, ht, hp, fun x hx i => ?_⟩
  rw [Complex.im_sum]
  calc
    _ = ∑ j, s i * (t j * x j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add, Complex.ofReal_re, hs, mul_assoc]
    _ = 0 := by
      rw [← Finset.mul_sum]
      change s i * (t ⬝ᵥ x) = 0
      rw [hx, mul_zero]

end OMA.MDO4.ThreePhase
