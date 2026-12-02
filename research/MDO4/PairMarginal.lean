import MDO4.Weights
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Unordered block marginals of the determinant weights are squared moduli of minors. -/

namespace OMA.MDO4

open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The signed mass of permutations mapping `I` onto `J` is the squared modulus of the
minor indexed by the two sets. The equivalences give the row and column orderings. -/
theorem blockMarginal_eq_normSq_det {k : Type*} [Fintype k] [DecidableEq k]
    (U : unitary (Matrix n n ℂ)) (I J : Finset n) (row : k ≃ I) (col : k ≃ J) :
    (∑ σ : Equiv.Perm n, if I.image σ = J then weight U σ else 0) =
      Complex.normSq (U.val.submatrix (fun r => (row r : n)) (fun r => (col r : n))).det := by
  classical
  let W := star U.val
  let A : Matrix n n ℂ := Matrix.of fun p q =>
    if p ∈ I then (if q ∈ J then U.val p q else 0) else U.val p q
  let M : Matrix n n ℂ := Matrix.of fun p q => ∑ t ∈ J, U.val p t * W t q
  let B : Matrix k k ℂ := U.val.submatrix (fun r => (row r : n)) (fun r => (col r : n))
  have hunit : U.val * W = 1 := Unitary.coe_mul_star_self U
  have hmask : A * W = Matrix.of (I.piecewise M.row (1 : Matrix n n ℂ).row) := by
    ext p q
    by_cases hp : p ∈ I
    · simp only [Matrix.mul_apply, A, M, Matrix.of_apply, Finset.piecewise, if_pos hp, ite_mul,
        zero_mul, Matrix.row_apply]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    · rw [Matrix.of_apply, Finset.piecewise_eq_of_notMem I _ _ hp, Matrix.row_apply]
      simpa only [Matrix.mul_apply, A, Matrix.of_apply, if_neg hp] using
        congrArg (fun N : Matrix n n ℂ => N p q) hunit
  have hgram : M.submatrix (fun r => (row r : n)) (fun r => (row r : n)) =
      B * B.conjTranspose := by
    ext p q
    simp only [Matrix.submatrix_apply, M, B, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, W, Matrix.star_eq_conjTranspose]
    rw [← Finset.sum_coe_sort]
    exact (col.sum_comp fun t : J => U.val (row p) t * star (U.val (row q) t)).symm
  have hdet : A.det * W.det = (Complex.normSq B.det : ℂ) := by
    rw [← Matrix.det_mul, hmask, Matrix.det_piecewise_one_eq_submatrix_det,
      ← Matrix.det_submatrix_equiv_self row]
    change (M.submatrix (fun r => (row r : n)) (fun r => (row r : n))).det = _
    rw [hgram, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj]
  have hcard : I.card = J.card := by
    rw [← Fintype.card_coe I, ← Fintype.card_coe J]
    exact Fintype.card_congr (row.symm.trans col)
  have himage (σ : Equiv.Perm n) : (∀ p ∈ I, σ p ∈ J) ↔ I.image σ = J := by
    constructor
    · intro h
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
        exact h p hp
      · rw [Finset.card_image_of_injective I σ.injective, hcard]
    · intro h p hp
      rw [← h]
      exact Finset.mem_image_of_mem σ hp
  have hsum : A.det * W.det = ∑ σ : Equiv.Perm n,
      if I.image σ = J then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ p, U.val p (σ p)) * W.det
      else 0 := by
    rw [← Matrix.det_transpose A, Matrix.det_apply', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Matrix.transpose_apply]
    by_cases h : ∀ p ∈ I, σ p ∈ J
    · rw [if_pos ((himage σ).mp h)]
      congr 2
      apply Finset.prod_congr rfl
      intro p _
      by_cases hp : p ∈ I
      · simp [A, hp, h p hp]
      · simp [A, hp]
    · rw [if_neg (mt (himage σ).mpr h)]
      obtain ⟨p, hp⟩ := not_forall.mp h
      obtain ⟨hpI, hpJ⟩ := Classical.not_imp.mp hp
      have hf : (∏ p, A p (σ p)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ p) (by simp [A, hpI, hpJ])
      rw [hf, mul_zero, zero_mul]
  simpa only [weight, W, B, Complex.re_sum, apply_ite Complex.re, Complex.zero_re,
    Complex.ofReal_re] using congrArg Complex.re (hsum.symm.trans hdet)

private def pairEquiv (i j : n) (hij : i ≠ j) : Fin 2 ≃ ({i, j} : Finset n) where
  toFun t := if t = 0 then ⟨i, by simp⟩ else ⟨j, by simp⟩
  invFun t := if (t : n) = i then 0 else 1
  left_inv := by
    rw [Function.LeftInverse, Fin.forall_fin_two]
    constructor
    · simp
    · simp [Ne.symm hij]
  right_inv x := by
    apply Subtype.ext
    rcases Finset.mem_insert.mp x.property with h | h
    · simp [h]
    · have hx := Finset.mem_singleton.mp h
      simp [hx, Ne.symm hij]

/-- The signed mass of an unordered pair of columns in two distinct rows. -/
theorem pairMarginal_eq_normSq (U : unitary (Matrix n n ℂ)) (i j a b : n)
    (hij : i ≠ j) (hab : a ≠ b) :
    (∑ σ : Equiv.Perm n, if ({σ i, σ j} : Finset n) = {a, b} then weight U σ else 0) =
      Complex.normSq (U.val i a * U.val j b - U.val i b * U.val j a) := by
  simpa [Finset.image_insert, Finset.image_singleton, Matrix.det_fin_two, Matrix.submatrix_apply,
    pairEquiv] using
    blockMarginal_eq_normSq_det U {i, j} {a, b} (pairEquiv i j hij) (pairEquiv a b hab)

/-- The mass when two rows are assigned to specified columns in a specified order. -/
noncomputable def orderedPairMass (U : unitary (Matrix n n ℂ)) (i j a b : n) : ℝ :=
  ∑ σ : Equiv.Perm n, if σ i = a ∧ σ j = b then weight U σ else 0

theorem orderedPairMass_eq (U : unitary (Matrix n n ℂ)) (i j a b : n) (hij : i ≠ j) :
    orderedPairMass U i j a b = ((U.val i a * U.val j b) *
      star (U.val i a * U.val j b - U.val i b * U.val j a)).re := by
  classical
  let I : Finset n := {i, j}
  let W := star U.val
  let A : Matrix n n ℂ := Matrix.of fun r t =>
    if r = i then (if t = a then U.val r t else 0)
    else if r = j then (if t = b then U.val r t else 0) else U.val r t
  let M : Matrix n n ℂ := Matrix.of fun r t =>
    if r = i then U.val i a * W a t else U.val j b * W b t
  have hunit : U.val * W = 1 := Unitary.coe_mul_star_self U
  have hmask : A * W = Matrix.of (I.piecewise M.row (1 : Matrix n n ℂ).row) := by
    ext r t
    by_cases hi : r = i
    · subst r
      simp [A, M, I, Matrix.mul_apply, Finset.piecewise, ite_mul]
    · by_cases hj : r = j
      · subst r
        simp [A, M, I, hi, Matrix.mul_apply, Finset.piecewise, ite_mul]
      · simpa [A, I, hi, hj, Matrix.mul_apply, Finset.piecewise] using
          congrArg (fun N : Matrix n n ℂ => N r t) hunit
  have hm : A.det * W.det = (U.val i a * U.val j b) *
      star (U.val i a * U.val j b - U.val i b * U.val j a) := by
    rw [← Matrix.det_mul, hmask, Matrix.det_piecewise_one_eq_submatrix_det,
      ← Matrix.det_submatrix_equiv_self (pairEquiv i j hij), Matrix.det_fin_two]
    simp [M, W, pairEquiv, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Ne.symm hij, Matrix.submatrix_apply]
    ring
  have hsum : A.det * W.det = ∑ σ : Equiv.Perm n, if σ i = a ∧ σ j = b then
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ r, U.val r (σ r)) * W.det else 0 := by
    rw [← Matrix.det_transpose A, Matrix.det_apply', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Matrix.transpose_apply]
    by_cases hi : σ i = a
    · by_cases hj : σ j = b
      · rw [if_pos ⟨hi,hj⟩]
        congr 2
        apply Finset.prod_congr rfl
        intro r _
        by_cases hr : r = i
        · subst r; simp [A, hi]
        · by_cases hs : r = j
          · subst r; simp [A, hr, hj]
          · simp [A, hr, hs]
      · have hz : (∏ r, A r (σ r)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [A, Ne.symm hij, hj])
        simp [hj, hz]
    · have hz : (∏ r, A r (σ r)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [A, hi])
      simp [hi, hz]
  simpa only [orderedPairMass, weight, W, Complex.re_sum, apply_ite Complex.re, Complex.zero_re]
    using congrArg Complex.re (hsum.symm.trans hm)

/-- Alternating the two possible assignments yields a two-by-two minor of the
matrix of singleton masses, for the same unitary and with no spectrum involved. -/
theorem orderedPairMass_sub_swap (U : unitary (Matrix n n ℂ)) (i j a b : n) (hij : i ≠ j) :
    orderedPairMass U i j a b - orderedPairMass U i j b a =
      rowMarginal U i a * rowMarginal U j b - rowMarginal U i b * rowMarginal U j a := by
  rw [orderedPairMass_eq U i j a b hij, orderedPairMass_eq U i j b a hij]
  simp only [rowMarginal_eq_normSq, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

end OMA.MDO4
