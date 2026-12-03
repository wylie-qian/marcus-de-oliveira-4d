import MDO4.Weights
import Mathlib.Analysis.Matrix.PosDef

/-! Weighted Hadamard bounds for entrywise tests of the real determinant weights. -/
namespace OMA.MDO4.WeightedRowBound

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem unit_rows (A : Matrix n n ℂ)
    (hrow : ∀ i, ∑ j, Complex.normSq (A i j) = 1) : Complex.normSq A.det ≤ 1 := by
  let G := A * A.conjTranspose
  have hp : G.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose A
  let e := hp.isHermitian.eigenvalues
  have hd (i : n) : (G i i).re = 1 := by
    simpa [G, Matrix.mul_apply, Complex.mul_conj] using hrow i
  have ht : (∑ i, e i) = (Fintype.card n : ℝ) := by
    have h := congrArg Complex.re hp.isHermitian.trace_eq_sum_eigenvalues
    simpa [Matrix.trace, Complex.re_sum, hd, e] using h.symm
  have hprod : ∏ i, e i ≤ 1 := by
    calc
      _ ≤ ∏ i, Real.exp (e i - 1) := by
        apply Finset.prod_le_prod (fun i _ => hp.eigenvalues_nonneg i)
        intro i _
        linarith only [Real.add_one_le_exp (e i - 1)]
      _ = 1 := by rw [← Real.exp_sum, Finset.sum_sub_distrib, ht]; simp
  have hdet : G.det = ((∏ i, e i : ℝ) : ℂ) :=
    hp.isHermitian.det_eq_prod_eigenvalues.trans (Complex.ofReal_prod Finset.univ e).symm
  have heq : Complex.normSq A.det = ∏ i, e i := by
    simpa only [G, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re] using congrArg Complex.re hdet
  exact heq.trans_le hprod

private theorem det_le_rows (A : Matrix n n ℂ) :
    Complex.normSq A.det ≤ ∏ i, ∑ j, Complex.normSq (A i j) := by
  let m (i : n) := ∑ j, Complex.normSq (A i j)
  have hm (i : n) : 0 ≤ m i := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  by_cases hz : ∃ i, m i = 0
  · obtain ⟨i,hi⟩ := hz
    have hrow (j : n) : A i j = 0 := by
      apply Complex.normSq_eq_zero.mp
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (A i j))).mp hi j
        (Finset.mem_univ j)
    rw [Matrix.det_eq_zero_of_row_eq_zero i hrow, Complex.normSq_zero]
    exact Finset.prod_nonneg (fun i _ => hm i)
  have hpos (i : n) : 0 < m i := lt_of_le_of_ne (hm i) (fun h => hz ⟨i,h.symm⟩)
  let d (i : n) := Real.sqrt (m i)
  let N : Matrix n n ℂ := Matrix.of fun i j => A i j / (d i : ℂ)
  have hs (i : n) : Complex.normSq (d i : ℂ) = m i := by
    simpa [d, Complex.normSq_ofReal, ← pow_two] using Real.sq_sqrt (hm i)
  have hn (i : n) : ∑ j, Complex.normSq (N i j) = 1 := by
    simp only [N, Matrix.of_apply, Complex.normSq_div, hs, ← Finset.sum_div]
    exact div_self (hpos i).ne'
  have hA : A = Matrix.diagonal (fun i => (d i : ℂ)) * N := by
    ext i j
    rw [Matrix.diagonal_mul]
    change A i j = (d i : ℂ) * (A i j / d i)
    have hd : (d i : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (hpos i)).ne'
    field_simp
  calc
    _ = (∏ i, m i) * Complex.normSq N.det := by
      conv_lhs => rw [hA, Matrix.det_mul, Matrix.det_diagonal, Complex.normSq_mul, map_prod]
      simp only [hs]
    _ ≤ (∏ i, m i) * 1 := mul_le_mul_of_nonneg_left (unit_rows N hn)
      (Finset.prod_nonneg (fun i _ => hm i))
    _ = _ := mul_one _

private noncomputable def atom (U : unitary (Matrix n n ℂ)) (σ : Equiv.Perm n) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det

private theorem atom_bound (U : unitary (Matrix n n ℂ)) (t : n → n → ℂ) :
    Complex.normSq (∑ σ : Equiv.Perm n, atom U σ * ∏ i, t i (σ i)) ≤
      ∏ i, ∑ j, rowMarginal U i j * Complex.normSq (t i j) := by
  let A : Matrix n n ℂ := Matrix.of fun i j => t i j * U.val i j
  have he : A.det * (star U.val).det = ∑ σ : Equiv.Perm n, atom U σ * ∏ i, t i (σ i) := by
    rw [← Matrix.det_transpose A, Matrix.det_apply', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [A, atom, Matrix.transpose_apply, Matrix.of_apply, Finset.prod_mul_distrib]
    ring
  have hu : (star U.val).det ∈ unitary ℂ := Matrix.det_of_mem_unitary (Unitary.star_mem U.property)
  have hd : Complex.normSq (star U.val).det = 1 := by
    have h := (Unitary.mem_iff.mp hu).2
    rw [Complex.star_def, Complex.mul_conj] at h
    simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re h
  rw [← he, Complex.normSq_mul, hd, mul_one]
  simpa only [A, Matrix.of_apply, Complex.normSq_mul, rowMarginal_eq_normSq,
    mul_comm (Complex.normSq (t _ _))] using det_le_rows A

/-- A complex test applies directly to the permutation products of a spectral matrix. -/
theorem weighted_complex_product_sq_le (U : unitary (Matrix n n ℂ)) (t : n → n → ℂ) :
    Complex.normSq (∑ σ : Equiv.Perm n, (weight U σ : ℂ) * ∏ i, t i (σ i)) ≤
      ∏ i, ∑ j, rowMarginal U i j * Complex.normSq (t i j) := by
  let z := ∑ σ : Equiv.Perm n, atom U σ * ∏ i, t i (σ i)
  let v := conj (∑ σ : Equiv.Perm n, atom U σ * ∏ i, conj (t i (σ i)))
  have hv : v = ∑ σ : Equiv.Perm n, conj (atom U σ) * ∏ i, t i (σ i) := by simp [v]
  have hsum : (∑ σ : Equiv.Perm n, (weight U σ : ℂ) * ∏ i, t i (σ i)) = (z + v) / 2 := by
    rw [hv]
    unfold z
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro σ _
    change ((atom U σ).re : ℂ) * _ = _
    rw [Complex.re_eq_add_conj]
    ring
  have hz := atom_bound U t
  have hvb := atom_bound U (fun i j => conj (t i j))
  change Complex.normSq z ≤ _ at hz
  have hv' : Complex.normSq v ≤ ∏ i, ∑ j, rowMarginal U i j * Complex.normSq (t i j) := by
    simpa only [v, Complex.normSq_conj] using hvb
  rw [hsum, Complex.normSq_div]
  have hmid : Complex.normSq (z + v) =
      2 * Complex.normSq z + 2 * Complex.normSq v - Complex.normSq (z - v) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  rw [hmid, show Complex.normSq (2 : ℂ) = 4 by norm_num [Complex.normSq_apply]]
  linarith only [hz, hv', Complex.normSq_nonneg (z-v)]

/-- Column scaling multiplies every permutation product by the same factor.
The right side can therefore be tested at every choice of column amplitudes. -/
theorem column_scaled_product_sq_le (U : unitary (Matrix n n ℂ)) (t : n → n → ℂ) (d : n → ℂ) :
    Complex.normSq (∑ σ : Equiv.Perm n, (weight U σ : ℂ) * ∏ i, t i (σ i)) *
      (∏ j, Complex.normSq (d j)) ≤
      ∏ i, ∑ j, rowMarginal U i j * (Complex.normSq (t i j) * Complex.normSq (d j)) := by
  have h := weighted_complex_product_sq_le U (fun i j => t i j * d j)
  simp_rw [Finset.prod_mul_distrib, fun σ : Equiv.Perm n => Equiv.prod_comp σ d,
    ← mul_assoc, ← Finset.sum_mul] at h
  simpa only [Complex.normSq_mul, map_prod] using h

/-- Real multipliers include the incidence matrix of an individual permutation. -/
theorem weighted_product_sq_le (U : unitary (Matrix n n ℂ)) (t : n → n → ℝ) :
    (∑ σ : Equiv.Perm n, weight U σ * ∏ i, t i (σ i)) ^ 2 ≤
      ∏ i, ∑ j, rowMarginal U i j * t i j ^ 2 := by
  have h := weighted_complex_product_sq_le U (fun i j => (t i j : ℂ))
  simpa only [← Complex.ofReal_prod, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.normSq_ofReal, pow_two] using h

end OMA.MDO4.WeightedRowBound
