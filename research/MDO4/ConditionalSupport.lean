import MDO4.DenseNodes
import MDO4.Certificate

/-! The maximum at each possible deleted column, averaged with its true
singleton probability, can be smaller than the unitary score. -/

namespace OMA.MDO4.ConditionalSupport

open scoped BigOperators Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Map an exactly orthogonal rational matrix into the complex unitary group. -/
noncomputable def ofRational (M : Matrix n n ℚ) (hM : M * M.transpose = 1) :
    unitary (Matrix n n ℂ) := by
  let F : Matrix n n ℚ →+* Matrix n n ℂ := (Rat.castHom ℂ).mapMatrix
  refine ⟨F M, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  have ht : star (F M) = F M.transpose := by
    ext i j
    change star ((M j i : ℚ) : ℂ) = (M j i : ℂ)
    simp
  rw [ht, ← map_mul, hM, map_one]

def rationalWeight (M : Matrix n n ℚ) (σ : Equiv.Perm n) : ℚ :=
  ((Equiv.Perm.sign σ : ℤ) : ℚ) * (∏ i, M i (σ i)) * M.det

theorem weight_ofRational (M : Matrix n n ℚ) (hM : M * M.transpose = 1) (σ : Equiv.Perm n) :
    weight (ofRational M hM) σ = (rationalWeight M σ : ℝ) := by
  let F : Matrix n n ℚ →+* Matrix n n ℂ := (Rat.castHom ℂ).mapMatrix
  have hd : (F M).det = (M.det : ℂ) := ((Rat.castHom ℂ).map_det M).symm
  change ((Equiv.Perm.sign σ : ℤ) * (∏ i, (M i (σ i) : ℂ)) * (star (F M)).det).re = _
  rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hd]
  rw [← Complex.ratCast_re (rationalWeight M σ)]
  simp only [rationalWeight, Rat.cast_mul, Rat.cast_prod, Rat.cast_intCast, star_ratCast]

abbrev Perm := Equiv.Perm (Fin 4)

private def entries : Fin 4 → Fin 4 → ℤ :=
  ![![1, 4, 4, 4], ![-4, 4, -4, 1], ![-4, 1, 4, -4], ![-4, -4, 1, 4]]

private def mat : Matrix (Fin 4) (Fin 4) ℚ := fun i j => (entries i j : ℚ) / 7

private theorem orthogonal : mat * mat.transpose = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num [mat, entries, Matrix.transpose_apply, Fin.sum_univ_succ]

noncomputable def exampleUnitary := ofRational mat orthogonal

private def nodeData : Fin 4 → ℤ × ℤ := ![(0,-1), (-1,0), (1,0), (0,0)]

noncomputable def nodes (j : Fin 4) : ℂ := ⟨(nodeData j).1, (nodeData j).2⟩

noncomputable def score : (ℂ × ℂ) →ₗ[ℝ] ℝ :=
  Complex.imLm.comp (LinearMap.fst ℝ ℂ ℂ) + Complex.reLm.comp (LinearMap.snd ℝ ℂ ℂ)

def height (σ : Perm) : ℤ :=
  let b := nodeData (σ 1)
  let p := _root_.MDO4.Certificate.multiply (nodeData (σ 0)) (1 + b.1, b.2)
  p.2 + (_root_.MDO4.Certificate.multiply p (nodeData (σ 2))).1

theorem height_eq (σ : Perm) : score (DenseNodes.liftedVertex 0 1 2 nodes σ) = (height σ : ℝ) := by
  simp [score, DenseNodes.liftedVertex, nodes, height, _root_.MDO4.Certificate.multiply,
    Complex.mul_re, Complex.mul_im]

def groupMax (a : Fin 4) : ℤ := if a = 2 then 1 else 0

theorem groupMax_exact : ∀ a : Fin 4, (∀ σ : Perm, σ 3 = a → height σ ≤ groupMax a) ∧
    ∃ σ : Perm, σ 3 = a ∧ height σ = groupMax a := by decide

set_option maxRecDepth 8192 in
private theorem det_sum : ∑ σ : Perm, (Equiv.Perm.sign σ : ℤ) * ∏ i, entries (σ i) i = 2401 := by
  decide

set_option maxRecDepth 8192 in
private theorem height_sum :
    ∑ σ : Perm, ((Equiv.Perm.sign σ : ℤ) * ∏ i, entries i (σ i)) * height σ = 63 := by
  decide

private theorem det_mat : mat.det = 1 := by
  rw [Matrix.det_apply']
  simp only [mat, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Int.cast_prod, ← mul_div_assoc, ← Int.cast_mul, ← Finset.sum_div, ← Int.cast_sum, det_sum]
  norm_num

private theorem rational_mean : ∑ σ : Perm, rationalWeight mat σ * (height σ : ℚ) = 9/343 := by
  simp only [rationalWeight, det_mat, mul_one, mat, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Int.cast_prod, ← mul_div_assoc, div_mul_eq_mul_div,
    ← Int.cast_mul, ← Finset.sum_div, ← Int.cast_sum, height_sum]
  norm_num

theorem unitary_mean :
    (∑ σ : Perm, weight exampleUnitary σ * score (DenseNodes.liftedVertex 0 1 2 nodes σ)) =
      9/343 := by
  simp only [exampleUnitary, weight_ofRational, height_eq]
  have h := congrArg (fun x : ℚ => (x : ℝ)) rational_mean
  push_cast at h
  exact h

theorem conditional_bound :
    (∑ a : Fin 4, rowMarginal exampleUnitary 3 a * (groupMax a : ℝ)) = 1/49 := by
  simp only [groupMax, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, rowMarginal_eq_normSq]
  change Complex.normSq ((mat 3 2 : ℚ) : ℂ) = _
  have he : mat 3 2 = 1/7 := by
    change ((1 : ℤ) : ℚ) / 7 = _
    norm_num
  rw [he]
  norm_num [Complex.normSq_apply]

theorem conditional_maxima_insufficient :
    (∑ a : Fin 4, rowMarginal exampleUnitary 3 a * (groupMax a : ℝ)) <
    ∑ σ : Perm, weight exampleUnitary σ * score (DenseNodes.liftedVertex 0 1 2 nodes σ) := by
  rw [conditional_bound, unitary_mean]
  norm_num

end OMA.MDO4.ConditionalSupport
