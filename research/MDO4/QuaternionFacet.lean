import MDO4.QuaternionCover
import MDO4.RealSupport

/-! A quaternion polynomial certificate transfers to a fixed support inequality. -/

namespace OMA.MDO4.QuaternionFacet

open scoped Quaternion Matrix BigOperators
open QuaternionCover

abbrev Perm := Equiv.Perm (Fin 4)

/-- The signed Leibniz term of the unnormalized quaternion matrix. -/
noncomputable def spinWeight (q r : Quat) (σ : Perm) : ℝ :=
  ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, spin q r false i (σ i)

theorem spinWeight_eq (q r : Quat) (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1)
    (σ : Perm) : spinWeight q r σ = weight (complexOrthogonal (orthogonalSpin q r false hq hr)) σ := by
  let M := spin q r false
  let U := complexOrthogonal (orthogonalSpin q r false hq hr)
  have hU (i j : Fin 4) : U.val i j = (M i j : ℂ) := rfl
  have hdetM : M.det = 1 := det_spin q r hq hr
  have hdet : (star U.val).det = 1 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
    change star ((Complex.ofRealHom.mapMatrix M).det) = 1
    rw [← RingHom.map_det Complex.ofRealHom M, hdetM]
    simp
  change _ = weight U σ
  simp only [weight, hU, hdet, mul_one, spinWeight, M]
  norm_cast

private theorem exists_spin_weight (O : Matrix.orthogonalGroup (Fin 4) ℝ) :
    ∃ q r : Quat, Quaternion.normSq q = 1 ∧ Quaternion.normSq r = 1 ∧
      ∀ σ : Perm, weight (complexOrthogonal O) σ = spinWeight q r σ := by
  obtain ⟨q, r, b, hq, hr, hO⟩ := exists_spin_of_orthogonal O
  let V := complexOrthogonal (orthogonalSpin q r false hq hr)
  let d : Fin 4 → ℝ := if b then ![1, -1, -1, -1] else 1
  have hd (j : Fin 4) : Complex.normSq (d j : ℂ) = 1 := by
    cases b <;> fin_cases j <;> norm_num [d, Complex.normSq_ofReal]
  have hrel : O.val = spin q r false * Matrix.diagonal d := by
    rw [hO]
    cases b
    · simp [d]
    · simpa [d] using spin_conj_eq_mul_diagonal q r
  have hum (i j : Fin 4) : (complexOrthogonal O).val i j = 1 * V.val i j * (d j : ℂ) := by
    change ((O.val i j : ℝ) : ℂ) = 1 * ((spin q r false i j : ℝ) : ℂ) * (d j : ℂ)
    rw [hrel, Matrix.mul_diagonal]
    simp
  refine ⟨q, r, hq, hr, fun σ => ?_⟩
  rw [spinWeight_eq q r hq hr]
  exact weight_eq_of_phase_gauge V (complexOrthogonal O) (fun _ => 1) (fun j => (d j : ℂ))
    (fun _ => Complex.normSq_one) hd hum σ

/-- The bidegree-(6,6) polynomial used by the quaternion certificate. -/
noncomputable def gap (h : Perm → ℝ) (M : ℝ) (q r : Quat) : ℝ :=
  (Quaternion.normSq q * Quaternion.normSq r) * (∑ σ, spinWeight q r σ * (M - h σ))

/-- Nonnegativity of the quaternion polynomial gives the support bound on every
unitary, for the specified node data and maximizing permutation. -/
theorem unitary_support_of_gap (i j l : Fin 4) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (c : Fin 4 → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (s : Perm)
    (hs : ∀ t : Perm, f (DenseNodes.liftedVertex i j l c t) ≤ f (DenseNodes.liftedVertex i j l c s))
    (hp : ∀ q r : Quat, Quaternion.normSq q = 1 → Quaternion.normSq r = 1 →
      0 ≤ gap (fun t => f (DenseNodes.liftedVertex i j l c t)) (f (DenseNodes.liftedVertex i j l c s)) q r)
    (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) :
    (∑ t, weight U t * f (DenseNodes.liftedVertex i j l c t)) ≤ f (DenseNodes.liftedVertex i j l c s) := by
  have support (O : Matrix.orthogonalGroup (Fin 4) ℝ) :
      DenseNodes.HasSupport (weight (complexOrthogonal O)) i j l c f := by
    obtain ⟨q, r, hq, hr, hw⟩ := exists_spin_weight O
    have hm : (∑ t, weight (complexOrthogonal O) t) = 1 :=
      OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one _
    refine ⟨s, ?_⟩
    have he := hp q r hq hr
    simp only [gap, ← hw, hq, hr, one_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hm, sub_nonneg] at he
    exact he
  obtain ⟨P, Q, a, ha, hm⟩ := exists_two_real_block_laws (by decide : Fintype.card (Fin 4) = 4) U
  obtain ⟨t, ht⟩ := hasSupport_of_block_mixture _ _ _ a (1 - a) ha.1 (sub_nonneg.mpr ha.2)
    (by ring) hm i j l hij hil hjl c f (support P) (support Q)
  exact ht.trans (hs t)

end OMA.MDO4.QuaternionFacet
