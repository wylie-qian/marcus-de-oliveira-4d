import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-! One factor claim on the exact six-axis support. -/

namespace MDO4.Certificate

open scoped BigOperators

abbrev Perm := Equiv.Perm (Fin 4)

def code (σ : Perm) : ℕ :=
  1111 + 1000 * (σ 0).val + 100 * (σ 1).val + 10 * (σ 2).val + (σ 3).val

noncomputable section

end

end MDO4.Certificate

namespace OMA.MDO4.RelaxedOrders

abbrev Perm := Equiv.Perm (Fin 4)

def permutation : Fin 24 → Perm := ![
  ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩,
  ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩,
  ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩,
  ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩,
  ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩,
  ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩,
  ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩,
  ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩,
  ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩,
  ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩,
  ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩,
  ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩,
  ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩,
  ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩,
  ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩,
  ⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩,
  ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩,
  ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩,
  ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩,
  ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩,
  ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩,
  ⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩,
  ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩,
  ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩]

end OMA.MDO4.RelaxedOrders

namespace OMA.MDO4.QuaternionCover

open scoped Quaternion Matrix BigOperators

abbrev Quat := ℍ[ℝ]

abbrev Vec := Fin 4 → ℝ

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

def coords (q : Quat) : Vec := ![q.re, q.imI, q.imJ, q.imK]

def ofCoords (x : Vec) : Quat := ⟨x 0, x 1, x 2, x 3⟩

theorem coords_ofCoords (x : Vec) : coords (ofCoords x) = x := by
  funext i
  fin_cases i <;> rfl

theorem ofCoords_coords (q : Quat) : ofCoords (coords q) = q := by
  ext <;> rfl

def twist (b : Bool) (x : Quat) : Quat := if b then star x else x

def basisVec (j : Fin 4) : Vec := Pi.single j 1

noncomputable def spin (q r : Quat) (b : Bool) : Mat :=
  fun i j => coords (q * twist b (ofCoords (basisVec j)) * star r) i

theorem spin_mulVec (q r : Quat) (b : Bool) (x : Vec) :
    spin q r b *ᵥ x = coords (q * twist b (ofCoords x) * star r) := by
  funext i
  cases b <;> fin_cases i <;>
    simp [spin, twist, Matrix.mulVec, dotProduct, Fin.sum_univ_four, coords] <;>
    simp [ofCoords, basisVec] <;> ring

theorem spin_one : spin 1 1 false = 1 := by
  ext i j
  have h := congrFun (spin_mulVec 1 1 false (basisVec j)) i
  simpa [basisVec, twist, coords_ofCoords, Matrix.mulVec_single_one, Pi.single_apply,
    Matrix.one_apply] using h

private theorem matrix_eq_of_mulVec_eq (A B : Mat) (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B := by
  ext i j
  simpa [Matrix.mulVec_single_one] using congrFun (h (Pi.single j 1)) i

theorem spin_mul (q r s t : Quat) (b c : Bool) :
    spin q r b * spin s t c =
      spin (q * (if b then t else s)) (r * (if b then s else t)) (b ^^ c) := by
  apply matrix_eq_of_mulVec_eq
  intro x
  rw [← Matrix.mulVec_mulVec, spin_mulVec, spin_mulVec, ofCoords_coords, spin_mulVec]
  cases b <;> cases c <;> simp [twist, mul_assoc, star_mul]

theorem normSq_ofCoords (x : Vec) : Quaternion.normSq (ofCoords x) = x ⬝ᵥ x := by
  rw [Quaternion.normSq_def']
  simp [ofCoords, dotProduct, Fin.sum_univ_four, sq]

theorem spin_preserves_sq (q r : Quat) (b : Bool)
    (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1) (x : Vec) :
    (spin q r b *ᵥ x) ⬝ᵥ (spin q r b *ᵥ x) = x ⬝ᵥ x := by
  rw [spin_mulVec, ← normSq_ofCoords, ofCoords_coords, ← normSq_ofCoords, map_mul, map_mul,
    Quaternion.normSq_star, hq, hr, one_mul, mul_one]
  cases b <;> simp [twist]

theorem reflection_spin (u : Quat) (hu : Quaternion.normSq u = 1) (v : Vec) :
    spin (-u) (star u) true *ᵥ v = v - (2 * (coords u ⬝ᵥ v)) • coords u := by
  rw [spin_mulVec]
  rw [Quaternion.normSq_def'] at hu
  funext i
  fin_cases i <;>
    simp [twist, coords, dotProduct, Fin.sum_univ_four, smul_eq_mul] <;> simp [ofCoords] <;>
    first | linear_combination v 0 * hu | linear_combination v 1 * hu |
      linear_combination v 2 * hu | linear_combination v 3 * hu

def PreservesDot (A : Mat) : Prop := ∀ x y : Vec, (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y

private theorem preservesDot_mul {A B : Mat} (hA : PreservesDot A) (hB : PreservesDot B) :
    PreservesDot (A * B) := by
  intro x y
  simp only [PreservesDot] at hA hB
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA, hB]

theorem spin_preserves_dot (q r : Quat) (b : Bool)
    (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1) :
    PreservesDot (spin q r b) := by
  intro x y
  have hxy := spin_preserves_sq q r b hq hr (x+y)
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    spin_preserves_sq q r b hq hr x, spin_preserves_sq q r b hq hr y,
    dotProduct_comm (spin q r b *ᵥ y) (spin q r b *ᵥ x), dotProduct_comm y x] at hxy
  linarith

private theorem dot_basis (i j : Fin 4) :
    basisVec i ⬝ᵥ basisVec j = if i = j then 1 else 0 := by
  change Pi.single i 1 ⬝ᵥ Pi.single j 1 = _
  rw [dotProduct_single_one, Pi.single_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

private theorem negative_spin_send (x e : Vec) (hx : x ⬝ᵥ x = 1) (he : e ⬝ᵥ e = 1)
    (hxe : x ≠ e) : ∃ u : Quat, Quaternion.normSq u = 1 ∧
      spin (-u) (star u) true *ᵥ x = e ∧
      ∀ z : Vec, (x - e) ⬝ᵥ z = 0 → spin (-u) (star u) true *ᵥ z = z := by
  let d := x - e
  let a := Real.sqrt (d ⬝ᵥ d)
  have ha₀ : 0 < d ⬝ᵥ d := by
    simpa only [star_trivial] using Matrix.dotProduct_self_star_pos_iff.mpr (sub_ne_zero.mpr hxe)
  have ha : 0 < a := Real.sqrt_pos.2 ha₀
  have haa : a ^ 2 = d ⬝ᵥ d := Real.sq_sqrt ha₀.le
  let u := ofCoords (a⁻¹ • d)
  have hunit : Quaternion.normSq u = 1 := by
    simp only [u, normSq_ofCoords, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← haa]
    field_simp [ha.ne']
  have hdx : 2 * (d ⬝ᵥ x) = d ⬝ᵥ d := by
    simp only [d, sub_dotProduct, dotProduct_sub, hx, he, dotProduct_comm e x]
    ring
  refine ⟨u, hunit, ?_, ?_⟩
  · have hc : (2 * (a⁻¹ * (d ⬝ᵥ x))) * a⁻¹ = 1 := by
      field_simp [ha.ne']
      linarith
    rw [reflection_spin u hunit]
    dsimp only [u]
    simp only [coords_ofCoords]
    rw [smul_dotProduct, smul_eq_mul, smul_smul, hc, one_smul]
    exact sub_sub_cancel _ _
  · intro z hz
    rw [reflection_spin u hunit]
    dsimp only [u]
    simp only [coords_ofCoords]
    rw [smul_dotProduct, hz, smul_zero, mul_zero,
      zero_smul, sub_zero]

private theorem align_columns (O : Mat) (hO : PreservesDot O) (S : Finset (Fin 4)) :
    ∃ (q r : Quat) (b : Bool), Quaternion.normSq q = 1 ∧ Quaternion.normSq r = 1 ∧
      ∀ j ∈ S, (spin q r b * O) *ᵥ basisVec j = basisVec j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, 1, false, by simp, by simp, by simp⟩
  | @insert k S hk ih =>
    obtain ⟨q, r, b, hq, hr, hcols⟩ := ih
    let B := spin q r b * O
    have hB : PreservesDot B := preservesDot_mul (spin_preserves_dot q r b hq hr) hO
    let x := B *ᵥ basisVec k
    by_cases hxe : x = basisVec k
    · refine ⟨q, r, b, hq, hr, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hxe
      · exact hcols j hj
    · have hx : x ⬝ᵥ x = 1 := (hB _ _).trans (by simp [dot_basis])
      obtain ⟨u, hu, hsend, hfix⟩ :=
        negative_spin_send x (basisVec k) hx (by simp [dot_basis]) hxe
      refine ⟨(-u) * r, star u * q, !b, ?_, ?_, fun j hj => ?_⟩
      · simp [hu, hr]
      · simp [hu, hq]
      have hcomp : spin ((-u) * r) (star u * q) (!b) * O = spin (-u) (star u) true * B := by
        dsimp only [B]
        rw [← mul_assoc, spin_mul]
        cases b <;> rfl
      rw [hcomp, ← Matrix.mulVec_mulVec]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hsend
      · have he := hcols j hj
        change B *ᵥ basisVec j = basisVec j at he
        rw [he]
        have hinner : x ⬝ᵥ basisVec j = basisVec k ⬝ᵥ basisVec j := by
          simpa only [he] using hB (basisVec k) (basisVec j)
        exact hfix _ (by rw [sub_dotProduct, hinner, sub_self])

theorem exists_spin_of_preservesDot (O : Mat) (hO : PreservesDot O) :
    ∃ (q r : Quat) (b : Bool), Quaternion.normSq q = 1 ∧ Quaternion.normSq r = 1 ∧ O = spin q r b := by
  obtain ⟨q, r, b, hq, hr, hcols⟩ := align_columns O hO Finset.univ
  have hid : spin q r b * O = 1 := by
    ext i j
    have h := congrFun (hcols j (Finset.mem_univ j)) i
    simpa [basisVec, Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  let qi := star (if b then r else q)
  let ri := star (if b then q else r)
  have hinv : spin qi ri b * spin q r b = 1 := by
    rw [spin_mul]
    cases b <;> simp [qi, ri, Quaternion.star_mul_self, hq, hr, spin_one]
  refine ⟨qi, ri, b, ?_, ?_, ?_⟩
  · cases b <;> simp [qi, hq, hr]
  · cases b <;> simp [ri, hq, hr]
  · rw [← one_mul O, ← hinv, mul_assoc, hid, mul_one]

theorem preservesDot_of_orthogonal (O : Matrix.orthogonalGroup (Fin 4) ℝ) : PreservesDot O.val := by
  intro x y
  have hO := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp O.property
  rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hO,
    Matrix.one_mulVec]

theorem exists_spin_of_orthogonal (O : Matrix.orthogonalGroup (Fin 4) ℝ) :
    ∃ (q r : Quat) (b : Bool), Quaternion.normSq q = 1 ∧ Quaternion.normSq r = 1 ∧
      O.val = spin q r b :=
  exists_spin_of_preservesDot O.val (preservesDot_of_orthogonal O)

private theorem transpose_mul_self_of_preservesDot (M : Mat) (hM : PreservesDot M) :
    M.transpose * M = 1 := by
  ext i j
  have hh := hM (basisVec i) (basisVec j)
  rw [dot_basis] at hh
  simpa only [basisVec, Matrix.mulVec_single_one, Matrix.mul_apply, Matrix.one_apply,
    Matrix.transpose_apply, Matrix.col, dotProduct] using hh

theorem spin_conjugation : spin 1 1 true = Matrix.diagonal ![1, -1, -1, -1] := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [spin_mulVec]
  funext i
  fin_cases i <;> simp [twist, coords, Matrix.mulVec_diagonal] <;> simp [ofCoords]

noncomputable def orthogonalSpin (q r : Quat) (b : Bool)
    (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1) : Matrix.orthogonalGroup (Fin 4) ℝ :=
  ⟨spin q r b, (Matrix.mem_orthogonalGroup_iff' _ _).mpr
    (transpose_mul_self_of_preservesDot _ (spin_preserves_dot q r b hq hr))⟩

theorem spin_conj_eq_mul_diagonal (q r : Quat) :
    spin q r true = spin q r false * Matrix.diagonal ![1, -1, -1, -1] := by
  rw [← spin_conjugation]
  simp [spin_mul]

end OMA.MDO4.QuaternionCover

namespace OMA.MDO4

open scoped BigOperators ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def weight (U : unitary (Matrix n n ℂ)) (σ : Equiv.Perm n) : ℝ :=
  (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ r, U.val r (σ r)) * (star U.val).det).re

noncomputable def rowMarginal (U : unitary (Matrix n n ℂ)) (i j : n) : ℝ :=
  ∑ σ : Equiv.Perm n, if σ i = j then weight U σ else 0

theorem rowMarginal_eq_normSq (U : unitary (Matrix n n ℂ)) (i j : n) :
    rowMarginal U i j = Complex.normSq (U.val i j) := by
  let v (t : n) : ℂ := if t = j then U.val i j else 0
  let A := U.val.updateRow i v
  let c (r : n) : ℂ := U.val i j * (star U.val) j r
  have hstarMul : star U.val * U.val = 1 := Unitary.coe_star_mul_self U
  have hmulStar : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
  have hv : v = ∑ r, c r • U.val r := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, mul_assoc, ← Finset.mul_sum,
      ← Matrix.mul_apply, hstarMul, Matrix.one_apply, mul_ite, mul_one, mul_zero, v]
    by_cases ht : t = j
    · simp [ht]
    · simp [ht, Ne.symm ht]
  have hdet : A.det = c i * U.val.det := by
    change (U.val.updateRow i v).det = _
    rw [hv]
    simpa only [smul_eq_mul] using Matrix.det_updateRow_sum U.val i c
  have hm : A.det * (star U.val).det = (Complex.normSq (U.val i j) : ℂ) := by
    rw [hdet, mul_assoc, ← Matrix.det_mul, hmulStar, Matrix.det_one, mul_one]
    simpa only [c, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def]
      using Complex.mul_conj (U.val i j)
  have hsum : A.det * (star U.val).det = ∑ σ : Equiv.Perm n,
      if σ i = j then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ r, U.val r (σ r)) * (star U.val).det
      else 0 := by
    rw [← Matrix.det_transpose A, Matrix.det_apply', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Matrix.transpose_apply]
    by_cases h : σ i = j
    · rw [if_pos h]
      congr 2
      apply Finset.prod_congr rfl
      intro r _
      by_cases hr : r = i
      · subst r
        simp [A, v, h]
      · simp [A, hr]
    · rw [if_neg h]
      have hzero : (∏ r, A r (σ r)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [A, v, h])
      rw [hzero, mul_zero, zero_mul]
  simpa only [rowMarginal, weight, Complex.re_sum, apply_ite Complex.re, Complex.zero_re,
    Complex.ofReal_re] using congrArg Complex.re (hsum.symm.trans hm)

end OMA.MDO4

namespace OMA.MDO4

open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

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

theorem pairMarginal_eq_normSq (U : unitary (Matrix n n ℂ)) (i j a b : n)
    (hij : i ≠ j) (hab : a ≠ b) :
    (∑ σ : Equiv.Perm n, if ({σ i, σ j} : Finset n) = {a, b} then weight U σ else 0) =
      Complex.normSq (U.val i a * U.val j b - U.val i b * U.val j a) := by
  simpa [Finset.image_insert, Finset.image_singleton, Matrix.det_fin_two, Matrix.submatrix_apply,
    pairEquiv] using
    blockMarginal_eq_normSq_det U {i, j} {a, b} (pairEquiv i j hij) (pairEquiv a b hab)

end OMA.MDO4

namespace OMA.MDO4

open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem det_rankOne_affine {R : Type*} [CommRing R] (A : Matrix n n R) (u v : n → R)
    (z : R) : (A + z • Matrix.vecMulVec u v).det =
      A.det + z * ((A + Matrix.vecMulVec u v).det - A.det) := by
  classical
  let D := (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R)
  let base (s : Finset n) := s.piecewise (fun _ => v) (fun i => A i)
  let coeff (x : R) (s : Finset n) := ∏ i, if i ∈ s then x * u i else 1
  have expansion (x : R) : (A + x • Matrix.vecMulVec u v).det =
      ∑ s : Finset n, coeff x s * D (base s) := by
    have he : A + x • Matrix.vecMulVec u v =
        Matrix.of ((fun i => (x * u i) • v) + fun i => A i) := by
      ext i j
      simp [Matrix.vecMulVec, mul_assoc, add_comm]
    rw [he]
    change D ((fun i => (x * u i) • v) + fun i => A i) = _
    rw [D.map_add_univ]
    apply Finset.sum_congr rfl
    intro s _
    have hw : s.piecewise (fun i => (x * u i) • v) (fun i => A i) =
        fun i => (if i ∈ s then x * u i else 1) • base s i := by
      funext i
      by_cases hi : i ∈ s <;> simp [base, Finset.piecewise, hi]
    rw [hw, D.map_smul_univ]
    rfl
  have vanish (s : Finset n) (hs : 1 < s.card) : D (base s) = 0 := by
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hs
    apply D.map_eq_zero_of_eq (base s) _ hij
    simp [base, hi, hj]
  have eq : (A + z • Matrix.vecMulVec u v).det =
      (1 - z) * (A + (0 : R) • Matrix.vecMulVec u v).det +
        z * (A + (1 : R) • Matrix.vecMulVec u v).det := by
    simp only [expansion, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : 1 < s.card
    · simp [vanish s h]
    · have h' : s.card = 0 ∨ s.card = 1 := by omega
      rcases h' with h' | h'
      · obtain rfl := Finset.card_eq_zero.mp h'
        simp [coeff]
        ring
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h'
        simp [coeff]
        ring
  simp only [zero_smul, one_smul, add_zero] at eq
  rw [eq]
  ring

theorem normSq_real_phase (a b : ℝ) (z : ℂ) (hz : Complex.normSq z = 1) :
    Complex.normSq ((a : ℂ) + z * (b : ℂ)) =
      (1 + z.re) / 2 * (a + b)^2 + (1 - z.re) / 2 * (a - b)^2 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at *
  linear_combination (b ^ 2) * hz

theorem normSq_det_rankOne_phase (A : Matrix n n ℝ) (u v : n → ℝ)
    (z : ℂ) (hz : Complex.normSq z = 1) :
    Complex.normSq (A.map Complex.ofReal +
      z • Matrix.vecMulVec (fun i => (u i : ℂ)) (fun j => (v j : ℂ))).det =
      (1 + z.re) / 2 * (A + Matrix.vecMulVec u v).det ^ 2 +
      (1 - z.re) / 2 * (A - Matrix.vecMulVec u v).det ^ 2 := by
  let m := Matrix.vecMulVec u v
  have hdet (X : Matrix n n ℝ) : (X.map Complex.ofReal).det = (X.det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom X).symm
  have hm : A.map Complex.ofReal + Matrix.vecMulVec (fun i => (u i : ℂ)) (fun j => (v j : ℂ)) =
      (A + m).map Complex.ofReal := by
    ext i j
    simp [m, Matrix.vecMulVec]
  have hn := det_rankOne_affine A u v (-1)
  change (A + (-1 : ℝ) • m).det = A.det + -1 * ((A + m).det - A.det) at hn
  simp only [neg_one_smul, ← sub_eq_add_neg, neg_one_mul] at hn
  rw [det_rankOne_affine, hm, hdet, hdet, ← Complex.ofReal_sub, normSq_real_phase _ _ z hz]
  change _ = (1 + z.re) / 2 * (A + m).det ^ 2 + (1 - z.re) / 2 * (A - m).det ^ 2
  rw [hn]
  ring

end OMA.MDO4

namespace OMA.MDO4

open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def blockMass (w : Equiv.Perm n → ℝ) (I J : Finset n) : ℝ :=
  ∑ σ : Equiv.Perm n, if I.image σ = J then w σ else 0

theorem weight_eq_of_phase_gauge (U V : unitary (Matrix n n ℂ)) (p q : n → ℂ)
    (hp : ∀ i, Complex.normSq (p i) = 1) (hq : ∀ j, Complex.normSq (q j) = 1)
    (hV : ∀ i j, V.val i j = p i * U.val i j * q j) (σ : Equiv.Perm n) :
    weight V σ = weight U σ := by
  classical
  let d := (∏ i, p i) * ∏ j, q j
  have hd : d * star d = 1 := by
    rw [Complex.star_def, Complex.mul_conj]
    simp [d, Complex.normSq_mul, map_prod, hp, hq]
  have hmatrix : V.val = Matrix.diagonal p * U.val * Matrix.diagonal q := by
    ext i j
    simpa using hV i j
  have hdet : V.val.det = d * U.val.det := by
    rw [hmatrix, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    dsimp [d]
    ring
  have hprod : (∏ i, V.val i (σ i)) = d * ∏ i, U.val i (σ i) := by
    have hqperm : (∏ i, q (σ i)) = ∏ i, q i := Equiv.prod_comp σ q
    simp only [hV, Finset.prod_mul_distrib, hqperm]
    dsimp [d]
    ring
  simp only [weight, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hdet, hprod, star_mul]
  congr 1
  linear_combination (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * star U.val.det) * hd

theorem blockMass_zero_of_card_ne (w : Equiv.Perm n → ℝ) (I J : Finset n)
    (h : I.card ≠ J.card) : blockMass w I J = 0 := by
  apply Finset.sum_eq_zero
  intro σ _
  have he : I.image σ ≠ J := by
    intro h'
    exact h ((Finset.card_image_of_injective I σ.injective).symm.trans (congrArg Finset.card h'))
  simp [he]

theorem blockMass_of_phase_pencil (U posU negU : unitary (Matrix n n ℂ))
    (A : Matrix n n ℝ) (u v : n → ℝ) (z : ℂ) (hz : Complex.normSq z = 1)
    (hU : ∀ i j, U.val i j = (A i j : ℂ) + z * ((u i : ℂ) * (v j : ℂ)))
    (hp : ∀ i j, posU.val i j = ((A i j + u i * v j : ℝ) : ℂ))
    (hm : ∀ i j, negU.val i j = ((A i j - u i * v j : ℝ) : ℂ))
    (I J : Finset n) :
    blockMass (weight U) I J = (1 + z.re) / 2 * blockMass (weight posU) I J +
      (1 - z.re) / 2 * blockMass (weight negU) I J := by
  classical
  by_cases he : I.card = J.card
  · let e : I ≃ J := Fintype.equivOfCardEq (by simpa using he)
    let r (k : I) : n := k
    let c (k : I) : n := e k
    let N := A.submatrix r c
    let p := u ∘ r
    let q := v ∘ c
    have h1 : U.val.submatrix r c = N.map Complex.ofReal +
        z • Matrix.vecMulVec (fun i => (p i : ℂ)) (fun j => (q j : ℂ)) := by
      ext i j
      exact hU _ _
    have h2 : posU.val.submatrix r c = (N + Matrix.vecMulVec p q).map Complex.ofReal := by
      ext i j
      exact hp _ _
    have h3 : negU.val.submatrix r c = (N - Matrix.vecMulVec p q).map Complex.ofReal := by
      ext i j
      exact hm _ _
    have hdet (B : Matrix I I ℝ) : Complex.normSq (B.map Complex.ofReal).det = B.det ^ 2 := by
      rw [show (B.map Complex.ofReal).det = (B.det : ℂ) from (RingHom.map_det Complex.ofRealHom B).symm]
      simp [sq]
    have hx (V : unitary (Matrix n n ℂ)) :
        blockMass (weight V) I J = Complex.normSq (V.val.submatrix r c).det :=
      blockMarginal_eq_normSq_det V I J (Equiv.refl I) e
    rw [hx, hx, hx, h1, h2, h3, hdet, hdet]
    exact normSq_det_rankOne_phase N p q z hz
  · simp [blockMass_zero_of_card_ne _ I J he]

end OMA.MDO4

namespace OMA.MDO4.RealReduction

open scoped BigOperators Matrix

theorem exists_common_normal_of_sum_zero (n : Fin 3 → Fin 3 → ℝ)
    (h : ∑ i, n i = 0) : ∃ t : Fin 3 → ℝ, t ≠ 0 ∧ ∀ i, t ⬝ᵥ n i = 0 := by
  let F : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun t => (t ⬝ᵥ n 0, t ⬝ᵥ n 1)
      map_add' := fun x y => Prod.ext (add_dotProduct x y _) (add_dotProduct x y _)
      map_smul' := fun c x => Prod.ext (smul_dotProduct c x _) (smul_dotProduct c x _) }
  have hn : ¬ Function.Injective F := by
    intro hi
    have hd := LinearMap.finrank_le_finrank_of_injective hi
    norm_num [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at hd
  have hker : F.ker ≠ ⊥ := fun he => hn (LinearMap.ker_eq_bot.mp he)
  obtain ⟨t, ht, htne⟩ := (Submodule.ne_bot_iff F.ker).mp hker
  change (t ⬝ᵥ n 0, t ⬝ᵥ n 1) = (0, 0) at ht
  have ht0 : t ⬝ᵥ n 0 = 0 := congrArg Prod.fst ht
  have ht1 : t ⬝ᵥ n 1 = 0 := congrArg Prod.snd ht
  have ht2 : t ⬝ᵥ n 2 = 0 := by
    have hs : t ⬝ᵥ (n 0 + n 1 + n 2) = 0 := by rw [← Fin.sum_univ_three, h, dotProduct_zero]
    simpa only [dotProduct_add, ht0, ht1, zero_add] using hs
  refine ⟨t, htne, fun i => ?_⟩
  fin_cases i <;> first | exact ht0 | exact ht1 | exact ht2

theorem sum_unitary_row_normals (V : unitary (Matrix (Fin 3) (Fin 3) ℂ)) :
    ∑ i, (fun j => (V.val i j).re) ⨯₃ (fun j => (V.val i j).im) = 0 := by
  have h (j k : Fin 3) :
      ∑ i, ((V.val i j).re * (V.val i k).im - (V.val i j).im * (V.val i k).re) = 0 := by
    have hu := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M j k).im)
      (Unitary.coe_star_mul_self V)
    change (∑ i, star (V.val i j) * V.val i k).im = ((1 : Matrix _ _ ℂ) j k).im at hu
    simpa [Complex.im_sum, Complex.mul_im, Complex.star_def, Matrix.one_apply, apply_ite Complex.im,
      neg_mul, add_comm, sub_eq_add_neg] using hu
  funext k
  fin_cases k
  · simpa [cross_apply, Pi.zero_apply, Pi.add_apply, Finset.sum_apply, mul_comm] using h 1 2
  · simpa [cross_apply, Pi.zero_apply, Pi.add_apply, Finset.sum_apply, mul_comm] using h 2 0
  · simpa [cross_apply, Pi.zero_apply, Pi.add_apply, Finset.sum_apply, mul_comm] using h 0 1

end OMA.MDO4.RealReduction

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

end OMA.MDO4.ThreePhase

namespace OMA.MDO4.RealEndpoints

open scoped BigOperators Matrix ComplexConjugate

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem orthogonal_of_complex_gram (A : Matrix n n ℝ) (V : Matrix n n ℂ)
    (hA : ∀ i j, (A i j : ℂ) = V i j) (hV : V * star V = 1) :
    A ∈ Matrix.orthogonalGroup n ℝ := by
  apply (Matrix.mem_orthogonalGroup_iff (A := A)).mpr
  let F : Matrix n n ℝ →+* Matrix n n ℂ := Complex.ofRealHom.mapMatrix
  have h : F A = V := Matrix.ext hA
  have ht : F A.transpose = star V := by
    ext i j
    change (A j i : ℂ) = star V i j
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, ← hA j i]
    simp
  apply Matrix.map_injective Complex.ofReal_injective
  change F (A * A.transpose) = F 1
  rw [map_mul, h, ht, hV, map_one]

theorem real_endpoints_of_rank_one_im (U : unitary (Matrix n n ℂ)) (s t : n → ℝ)
    (ht : t ⬝ᵥ t = 1) (hi : ∀ i j, (U.val i j).im = s i * t j) :
    ∃ (A : Matrix n n ℝ) (u : n → ℝ) (z : ℂ), Complex.normSq z = 1 ∧
      U.val = A.map Complex.ofReal + z • Matrix.vecMulVec (fun i => (u i : ℂ)) (fun j => (t j : ℂ)) ∧
      A + Matrix.vecMulVec u t ∈ Matrix.orthogonalGroup n ℝ ∧
      A - Matrix.vecMulVec u t ∈ Matrix.orthogonalGroup n ℝ := by
  classical
  let tc (j : n) := (t j : ℂ)
  have htc : tc ⬝ᵥ tc = 1 := by
    simpa only [tc, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_one] using
      congrArg Complex.ofReal ht
  have htc_star : star tc = tc := by funext j; simp [tc]
  let w := U.val *ᵥ tc
  let V := U.val - Matrix.vecMulVec w tc
  have hVadd : V + Matrix.vecMulVec w tc = U.val := sub_add_cancel _ _
  have hVt : V *ᵥ tc = 0 := by
    change (U.val - Matrix.vecMulVec w tc) *ᵥ tc = 0
    rw [Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, htc]
    simp [w]
  have hwim (i : n) : (w i).im = s i := by
    change (∑ j, U.val i j * tc j).im = s i
    simp only [Complex.im_sum, Complex.mul_im, tc, Complex.ofReal_im, Complex.ofReal_re,
      mul_zero, zero_add, hi, mul_assoc, ← Finset.mul_sum]
    change s i * (t ⬝ᵥ t) = s i
    rw [ht, mul_one]
  have hVim (i j : n) : (V i j).im = 0 := by
    change (U.val i j - w i * tc j).im = 0
    simp [Complex.mul_im, tc, hwim, hi]
  have expand (x : n → ℂ) :
      (V + Matrix.vecMulVec x tc) * star (V + Matrix.vecMulVec x tc) =
        V * star V + Matrix.vecMulVec x (star x) := by
    let B := Matrix.vecMulVec x tc
    have hs : star B = Matrix.vecMulVec tc (star x) := by
      rw [Matrix.star_eq_conjTranspose, show B = Matrix.vecMulVec x tc from rfl,
        Matrix.conjTranspose_vecMulVec, htc_star]
    have hVB : V * star B = 0 := by rw [hs, Matrix.mul_vecMulVec, hVt, Matrix.zero_vecMulVec]
    have hBV : B * star V = 0 := by
      simpa only [star_mul, star_star, star_zero] using congrArg star hVB
    have hBB : B * star B = Matrix.vecMulVec x (star x) := by
      rw [hs, show B = Matrix.vecMulVec x tc from rfl, Matrix.vecMulVec_mul_vecMulVec,
        htc, one_smul]
    change (V + B) * star (V + B) = _
    simp only [star_add, add_mul, mul_add, hVB, hBV, hBB, add_zero, zero_add]
  have hGram : V * star V + Matrix.vecMulVec w (star w) = 1 := by
    rw [← expand, hVadd]
    exact Unitary.coe_mul_star_self U
  have hww (i j : n) : (w i * star (w j)).im = 0 := by
    have hVGram : ((V * star V) i j).im = 0 := by
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Complex.star_def, Complex.im_sum, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        hVim, neg_zero, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
    have he := congrArg (fun M : Matrix n n ℂ => (M i j).im) hGram
    simpa only [Matrix.add_apply, Complex.add_im, hVGram, zero_add, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.one_apply, apply_ite Complex.im, Complex.one_im, Complex.zero_im,
      ite_self] using he
  have hw0 : w ≠ 0 := by
    have hU : IsUnit U.val := (Unitary.toUnits U).isUnit
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hU
    intro h
    have hzero : U.val *ᵥ tc = U.val *ᵥ (0 : n → ℂ) := by simpa [w] using h
    have htzero := hinj hzero
    simp [htzero] at htc
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra! h
    exact hw0 (funext h)
  let r := Real.sqrt (Complex.normSq (w k))
  have hpos : 0 < Complex.normSq (w k) := Complex.normSq_pos.mpr hk
  have hr : r ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : r ^ 2 = Complex.normSq (w k) := Real.sq_sqrt hpos.le
  let z := ((r⁻¹ : ℝ) : ℂ) * w k
  have hzn : Complex.normSq z = 1 := by
    rw [show z = ((r⁻¹ : ℝ) : ℂ) * w k from rfl, Complex.normSq_mul, Complex.normSq_ofReal, ← hsq]
    field_simp [hr]
  have hz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hzn, Complex.ofReal_one]
  let uc := star z • w
  have hw : w = z • uc := by change _ = z • (star z • w); rw [smul_smul, hz, one_smul]
  have huim (i : n) : (uc i).im = 0 := by
    have h : star z * w i = ((r⁻¹ : ℝ) : ℂ) * (w i * star (w k)) := by
      simp only [z, star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    change (star z * w i).im = 0
    rw [h, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, hww, mul_zero, zero_mul, add_zero]
  have hucGram : Matrix.vecMulVec uc (star uc) = Matrix.vecMulVec w (star w) := by
    simp only [uc, star_smul, star_star, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
      smul_smul, hz, one_smul]
  let A : Matrix n n ℝ := Matrix.of fun i j => (V i j).re
  let u (i : n) := (uc i).re
  have hA (i j : n) : (A i j : ℂ) = V i j := by apply Complex.ext <;> simp [A, hVim]
  have hu (i : n) : (u i : ℂ) = uc i := by apply Complex.ext <;> simp [u, huim]
  have hdecomp : U.val = A.map Complex.ofReal + z • Matrix.vecMulVec (fun i => (u i : ℂ)) tc := by
    have hAmap : A.map Complex.ofReal = V := Matrix.ext hA
    have hu' : (fun i => (u i : ℂ)) = uc := funext hu
    rw [hAmap, hu', ← Matrix.smul_vecMulVec, ← hw, hVadd]
  refine ⟨A, u, z, hzn, hdecomp, ?_, ?_⟩
  · apply orthogonal_of_complex_gram _ (V + Matrix.vecMulVec uc tc)
    · intro i j
      simp [Complex.ofReal_add, Matrix.vecMulVec_apply, hA, hu, tc]
    · rw [expand, hucGram, hGram]
  · apply orthogonal_of_complex_gram _ (V - Matrix.vecMulVec uc tc)
    · intro i j
      simp [Complex.ofReal_sub, Matrix.vecMulVec_apply, hA, hu, tc]
    · have h : Matrix.vecMulVec (-uc) (star (-uc)) = Matrix.vecMulVec w (star w) := by
        simpa only [star_neg, Matrix.neg_vecMulVec, Matrix.vecMulVec_neg, neg_neg] using hucGram
      rw [sub_eq_add_neg, ← Matrix.neg_vecMulVec, expand, h, hGram]

end OMA.MDO4.RealEndpoints

namespace OMA.MDO4.FourPhase

open scoped BigOperators ComplexConjugate Matrix

private noncomputable def colPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else conj z / (Real.sqrt (Complex.normSq z) : ℂ)

private theorem colPhase_normSq (z : ℂ) : Complex.normSq (colPhase z) = 1 := by
  by_cases hz : z = 0
  · simp [colPhase, hz]
  · have hpos := Complex.normSq_pos.mpr hz
    have hsq := Real.mul_self_sqrt hpos.le
    simp [colPhase, hz, Complex.normSq_conj, Complex.normSq_ofReal,
      hsq, hpos.ne']

private theorem mul_colPhase (z : ℂ) :
    z * colPhase z = (Real.sqrt (Complex.normSq z) : ℂ) := by
  by_cases hz : z = 0
  · simp [colPhase, hz]
  · have hpos := Complex.normSq_pos.mpr hz
    have hden : (Real.sqrt (Complex.normSq z) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hpos).ne'
    rw [colPhase, if_neg hz, ← mul_div_assoc, Complex.mul_conj]
    apply (div_eq_iff hden).2
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]

noncomputable def phaseDiagonal {n : Type*} [Fintype n] [DecidableEq n]
    (p : n → ℂ) (hp : ∀ i, Complex.normSq (p i) = 1) : unitary (Matrix n n ℂ) := by
  refine ⟨Matrix.diagonal p, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [mul_comm (conj (p i)), Complex.mul_conj, hp]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private theorem star_eq_of_im_zero {z : ℂ} (h : z.im = 0) : star z = z := by
  apply Complex.ext <;> simp [h]

private theorem im_zero_of_star_eq {z : ℂ} (h : star z = z) : z.im = 0 := by
  have he := congrArg Complex.im h
  simp at he
  linarith

private theorem row_dot_self (W : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (k : Fin 4)
    (hre : ∀ j, (W.val k j).im = 0) : W.val k ⬝ᵥ W.val k = 1 := by
  have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A k k) (Unitary.coe_mul_star_self W)
  simpa only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, dotProduct,
    fun j => star_eq_of_im_zero (hre j)] using h

private theorem real_reflection (x : Fin 4 → ℂ) (k : Fin 4)
    (hx : x ⬝ᵥ x = 1) (hre : ∀ j, (x j).im = 0) (hk : 0 ≤ (x k).re) :
    ∃ H : unitary (Matrix (Fin 4) (Fin 4) ℂ),
      H.val * H.val = 1 ∧ (∀ i j, (H.val i j).im = 0) ∧ x ᵥ* H.val = Pi.single k 1 := by
  let e : Fin 4 → ℂ := Pi.single k 1
  let v := x + e
  let c := (1 + x k)⁻¹
  let F := c • Matrix.vecMulVec v v
  let H := F - 1
  have hd : 1 + x k ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp at he
    linarith
  have hxe : x ⬝ᵥ e = x k := dotProduct_single_one x k
  have hee : e ⬝ᵥ e = 1 := by simp [e]
  have hex : e ⬝ᵥ x = x k := (dotProduct_comm _ _).trans hxe
  have hxv : x ⬝ᵥ v = 1 + x k := by simp only [v, dotProduct_add, hx, hxe]
  have hvv : v ⬝ᵥ v = 2 * (1 + x k) := by
    simp only [v, dotProduct_add, add_dotProduct, hx, hxe, hex, hee]
    ring
  have hcoef : c * c * 2 * (1 + x k) = 2 * c := by
    dsimp [c]
    field_simp [hd]
  have hF2 : F * F = (2 : ℂ) • F := by
    simp only [F, smul_mul_assoc, mul_smul_comm, Matrix.vecMulVec_mul_vecMulVec,
      Matrix.vecMulVec_smul, hvv, smul_smul, ← mul_assoc, hcoef]
  have hH2 : H * H = 1 := by
    change (F - 1) * (F - 1) = 1
    rw [sub_mul, mul_sub, one_mul, mul_one, hF2, two_smul]
    abel
  have hstarx (i : Fin 4) : star (x i) = x i := star_eq_of_im_zero (hre i)
  have hstarv (i : Fin 4) : star (v i) = v i := by
    by_cases hi : i = k <;> simp [v, e, hi, hstarx]
  have hstarc : star c = c := by simp [c, hstarx]
  have hHreal (i j : Fin 4) : star (H i j) = H i j := by
    have hone : star ((1 : Matrix (Fin 4) (Fin 4) ℂ) i j) = (1 : Matrix (Fin 4) (Fin 4) ℂ) i j := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    simp only [H, F, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      star_sub, star_mul, hstarc, hstarv, hone]
    ring
  have hHstar : star H = H := by
    ext i j
    rw [Matrix.star_apply, hHreal]
    simp only [H, F, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    rw [mul_comm (v j) (v i)]
    simp [Matrix.one_apply, eq_comm]
  have hxeH : x ᵥ* H = e := by
    simp only [H, F, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one,
      Matrix.vecMul_vecMulVec, hxv, smul_smul, c, inv_mul_cancel₀ hd, one_smul, v, add_sub_cancel_left]
  refine ⟨⟨H, Matrix.mem_unitaryGroup_iff'.mpr (by rw [hHstar, hH2])⟩,
    hH2, fun i j => im_zero_of_star_eq (hHreal i j), hxeH⟩

private theorem orthogonal_re (H : unitary (Matrix (Fin 4) (Fin 4) ℂ))
    (him : ∀ i j, (H.val i j).im = 0) :
    let J := H.val.map Complex.re
    J * J.transpose = 1 := by
  dsimp only
  ext i j
  have he := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => (A i j).re)
    (Unitary.coe_mul_star_self H)
  simpa [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, Matrix.transpose_apply,
    Complex.re_sum, Complex.mul_re, him, Matrix.one_apply, apply_ite Complex.re] using he

theorem exists_phases_rank_one_im_of_three
    (hthree : ∀ V : unitary (Matrix (Fin 3) (Fin 3) ℂ),
      ∃ (t : Fin 3 → ℝ) (p : Fin 3 → ℂ) (s : Fin 3 → ℝ),
        t ⬝ᵥ t = 1 ∧ (∀ i, Complex.normSq (p i) = 1) ∧
          ∀ i j, (p i * V.val i j).im = s i * t j)
    (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) :
    ∃ (p q : Fin 4 → ℂ) (s t : Fin 4 → ℝ),
      (∀ i, Complex.normSq (p i) = 1) ∧ (∀ j, Complex.normSq (q j) = 1) ∧
      t ⬝ᵥ t = 1 ∧ p (Fin.last 3) = 1 ∧ (∀ j, (U.val (Fin.last 3) j * q j).im = 0) ∧
      ∀ i j, (p i * U.val i j * q j).im = s i * t j := by
  let q (j : Fin 4) := colPhase (U.val (Fin.last 3) j)
  have hq (j : Fin 4) : Complex.normSq (q j) = 1 := colPhase_normSq _
  let W₀ := U * phaseDiagonal q hq
  have hW₀ (i j : Fin 4) : W₀.val i j = U.val i j * q j := Matrix.mul_diagonal _ _ _ _
  have hreal (j : Fin 4) : W₀.val (Fin.last 3) j =
      (Real.sqrt (Complex.normSq (U.val (Fin.last 3) j)) : ℂ) := by
    rw [hW₀]
    exact mul_colPhase _
  have hreal₀ (j : Fin 4) : (W₀.val (Fin.last 3) j).im = 0 := by
    rw [hreal, Complex.ofReal_im]
  obtain ⟨H, hH, hHi, hrowH⟩ := real_reflection (W₀.val (Fin.last 3)) (Fin.last 3)
    (row_dot_self W₀ _ hreal₀) hreal₀ (by rw [hreal, Complex.ofReal_re]; positivity)
  let W := W₀ * H
  have hrow (j : Fin 4) : W.val (Fin.last 3) j = (Pi.single (Fin.last 3) 1 : Fin 4 → ℂ) j := by
    change (W₀.val (Fin.last 3) ᵥ* H.val) j = _
    exact congrFun hrowH j
  have hrow_last : W.val (Fin.last 3) (Fin.last 3) = 1 := by
    simp only [hrow, Pi.single_eq_same]
  have hrow_cast (j : Fin 3) : W.val (Fin.last 3) j.castSucc = 0 := by
    rw [hrow]
    simp [Pi.single_apply]
    exact (Fin.castSucc_lt_last j).ne
  have hcol_cast (i : Fin 3) : W.val i.castSucc (Fin.last 3) = 0 := by
    have he := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A i.castSucc (Fin.last 3))
      (Unitary.coe_mul_star_self W)
    simp only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply] at he
    rw [Fin.sum_univ_castSucc] at he
    simpa only [hrow_cast, hrow_last, star_zero, star_one, mul_zero, mul_one, Finset.sum_const_zero,
      zero_add, Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne] using he
  let V₀ := W.val.submatrix Fin.castSucc Fin.castSucc
  let V : unitary (Matrix (Fin 3) (Fin 3) ℂ) :=
    ⟨V₀, Matrix.mem_unitaryGroup_iff'.mpr (by
      ext i j
      have he := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A i.castSucc j.castSucc)
        (Unitary.coe_star_mul_self W)
      simp only [Matrix.mul_apply, Matrix.star_apply] at he
      rw [Fin.sum_univ_castSucc] at he
      simpa only [V₀, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply,
        Fin.castSucc_inj, hrow_cast, star_zero, zero_mul, add_zero] using he)⟩
  obtain ⟨t₀, p₀, s₀, ht₀, hp₀, him₀⟩ := hthree V
  let p : Fin 4 → ℂ := Fin.lastCases 1 p₀
  let s : Fin 4 → ℝ := Fin.lastCases 0 s₀
  let t : Fin 4 → ℝ := Fin.lastCases 0 t₀
  have hp (i : Fin 4) : Complex.normSq (p i) = 1 := by
    refine Fin.lastCases ?_ (fun a => ?_) i
    · simp only [p, Fin.lastCases_last, Complex.normSq_one]
    · simpa [p] using hp₀ a
  have him (i j : Fin 4) : (p i * W.val i j).im = s i * t j := by
    refine Fin.lastCases ?_ (fun a => ?_) i
    · refine Fin.lastCases ?_ (fun b => ?_) j
      · simp only [p, s, t, Fin.lastCases_last, hrow_last, one_mul, Complex.one_im, zero_mul]
      · simp only [p, s, Fin.lastCases_last, hrow_cast, mul_zero, Complex.zero_im, zero_mul]
    · refine Fin.lastCases ?_ (fun b => ?_) j
      · simp only [t, Fin.lastCases_last, hcol_cast, mul_zero, Complex.zero_im]
      · simpa [p, s, t, V, V₀] using him₀ a b
  have hback : W₀.val = W.val * H.val := by
    change W₀.val = (W₀.val * H.val) * H.val
    rw [mul_assoc, hH, mul_one]
  let t' (j : Fin 4) := ∑ k, t k * (H.val k j).re
  have ht : t ⬝ᵥ t = 1 := by
    change (∑ i, t i * t i) = 1
    rw [Fin.sum_univ_castSucc]
    simp only [t, Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, add_zero]
    exact ht₀
  have ht' : t' ⬝ᵥ t' = 1 := by
    let J := H.val.map Complex.re
    change (t ᵥ* J) ⬝ᵥ (t ᵥ* J) = 1
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_vecMul, orthogonal_re H hHi, Matrix.one_mulVec, ht]
  refine ⟨p, q, s, t', hp, hq, ht', by simp only [p, Fin.lastCases_last], fun j => ?_, fun i j => ?_⟩
  · rw [← hW₀]
    exact hreal₀ j
  · have he : p i * W₀.val i j = ∑ k, (p i * W.val i k) * H.val k j := by
      rw [hback, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => (mul_assoc _ _ _).symm)
    rw [mul_assoc, ← hW₀, he, Complex.im_sum, show s i * t' j = ∑ k, s i * (t k * (H.val k j).re)
      by exact Finset.mul_sum _ _ _]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.mul_im, hHi, mul_zero, zero_add, him, mul_assoc]

end OMA.MDO4.FourPhase

namespace OMA.MDO4

open scoped BigOperators Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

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

end OMA.MDO4

namespace OMA.MDO4.SpectralOrbit

open scoped BigOperators Matrix

private theorem four_mul_min_le_add_sq {a b u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : u ≤ a^2) (hv : v ≤ b^2) :
    4 * min u v ≤ (a+b)^2 := by
  rcases le_total a b with hab | hba
  · have h := (sq_le_sq₀ (by positivity : 0 ≤ 2*a) (by positivity : 0 ≤ a+b)).2
      (show 2*a ≤ a+b by linarith only [hab])
    nlinarith only [h, (min_le_left u v).trans hu]
  · have h := (sq_le_sq₀ (by positivity : 0 ≤ 2*b) (by positivity : 0 ≤ a+b)).2
      (show 2*b ≤ a+b by linarith only [hba])
    nlinarith only [h, (min_le_right u v).trans hv]

private theorem product_order_of_sq {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ d)
    (h₁ : c^2 ≤ a^2) (h₂ : d^2 ≤ b^2) : c*d ≤ a*b :=
  mul_le_mul (le_of_sq_le_sq h₁ ha) (le_of_sq_le_sq h₂ hb) hD ha

theorem quaternion_scalar_bound (x y : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hunit : ∑ i, (x i)^2 = ∑ i, (y i)^2) :
    2 * (x 0*x 1*x 2*x 3 + y 0*y 1*y 2*y 3) - (∑ i, (x i)^2 * (y i)^2) ≤
      |(x 0 ^ 2 - y 1 ^ 2 + (x 2 ^ 2 - y 3 ^ 2)) *
        (x 0 ^ 2 - y 1 ^ 2 + (x 3 ^ 2 - y 2 ^ 2))| := by
  let X := x 0 ^ 2 - y 1 ^ 2
  let Y := x 1 ^ 2 - y 0 ^ 2
  let Z := x 2 ^ 2 - y 3 ^ 2
  let W := x 3 ^ 2 - y 2 ^ 2
  let a := x 0 * x 1 - y 0 * y 1
  let b := x 2 * x 3 - y 2 * y 3
  let d := x 0 * x 1 - x 2 * x 3
  let e := y 0 * y 1 - y 2 * y 3
  have hsum : X+Y+Z+W = 0 := by
    dsimp only [X, Y, Z, W]
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at hunit
    linarith only [hunit]
  have hmul : (X+Z)*(X+W) = Z*W-X*Y := by linear_combination X * hsum
  have hdiff : 2*(x 0*x 1*x 2*x 3 + y 0*y 1*y 2*y 3) - (∑ i, (x i)^2*(y i)^2) =
      X*Y + Z*W - d^2 - e^2 := by
    rw [Fin.sum_univ_four]
    dsimp only [X, Y, Z, W, d, e]
    ring
  change _ ≤ |(X+Z)*(X+W)|
  rw [hmul, hdiff]
  by_cases h₁ : X*Y ≤ 0
  · linarith only [h₁, le_abs_self (Z*W-X*Y), sq_nonneg d, sq_nonneg e]
  by_cases h₂ : Z*W ≤ 0
  · have h := (le_abs_self (-(Z*W-X*Y))).trans_eq (abs_neg _)
    linarith only [h₂, h, sq_nonneg d, sq_nonneg e]
  have ha : X*Y ≤ a^2 := by
    dsimp only [a, X, Y]
    nlinarith only [sq_nonneg (x 0 * y 0 - x 1 * y 1)]
  have hb : Z*W ≤ b^2 := by
    dsimp only [b, Z, W]
    nlinarith only [sq_nonneg (x 2 * y 2 - x 3 * y 3)]
  have ha_pos (hX : 0 < X) (hY : 0 < Y) : 0 ≤ a := by
    apply sub_nonneg.mpr
    rw [mul_comm (y 0)]
    exact product_order_of_sq (hx 0) (hx 1) (hy 0) (by linarith only [hX]) (by linarith only [hY])
  have ha_neg (hX : X < 0) (hY : Y < 0) : a ≤ 0 := by
    apply sub_nonpos.mpr
    rw [mul_comm (y 0)]
    exact product_order_of_sq (hy 1) (hy 0) (hx 1) (by linarith only [hX]) (by linarith only [hY])
  have hb_pos (hZ : 0 < Z) (hW : 0 < W) : 0 ≤ b := by
    apply sub_nonneg.mpr
    rw [mul_comm (y 2)]
    exact product_order_of_sq (hx 2) (hx 3) (hy 2) (by linarith only [hZ]) (by linarith only [hW])
  have hb_neg (hZ : Z < 0) (hW : W < 0) : b ≤ 0 := by
    apply sub_nonpos.mpr
    rw [mul_comm (y 2)]
    exact product_order_of_sq (hy 3) (hy 2) (hx 3) (by linarith only [hZ]) (by linarith only [hW])
  have hsep : 4 * min (X*Y) (Z*W) ≤ (a-b)^2 := by
    rcases mul_pos_iff.mp (lt_of_not_ge h₁) with ⟨hX,hY⟩ | ⟨hX,hY⟩ <;>
      rcases mul_pos_iff.mp (lt_of_not_ge h₂) with ⟨hZ,hW⟩ | ⟨hZ,hW⟩
    · exfalso
      linarith only [hsum, hX, hY, hZ, hW]
    · have hm := four_mul_min_le_add_sq (ha_pos hX hY) (neg_nonneg.mpr (hb_neg hZ hW)) ha
        (show Z*W ≤ (-b)^2 by simpa only [neg_sq] using hb)
      simpa only [sub_eq_add_neg] using hm
    · have hm := four_mul_min_le_add_sq (neg_nonneg.mpr (ha_neg hX hY)) (hb_pos hZ hW)
        (show X*Y ≤ (-a)^2 by simpa only [neg_sq] using ha) hb
      nlinarith only [hm]
    · exfalso
      linarith only [hsum, hX, hY, hZ, hW]
  have hde : d-e = a-b := by dsimp only [a, b, d, e]; ring
  have hmine : 2 * min (X*Y) (Z*W) ≤ d^2+e^2 := by
    rw [← hde] at hsep
    nlinarith only [hsep, sq_nonneg (d+e)]
  have habs : |Z*W-X*Y| = X*Y+Z*W-2*min (X*Y) (Z*W) := by
    rcases le_total (X*Y) (Z*W) with h | h
    · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  linarith only [hmine, habs]

end OMA.MDO4.SpectralOrbit

namespace OMA.MDO4.SpectralOrbit

open scoped BigOperators Matrix Quaternion

open QuaternionCover (Quat Vec Mat coords spin)

abbrev Perm := Equiv.Perm (Fin 4)

abbrev Unitary4 := unitary (Matrix (Fin 4) (Fin 4) ℂ)

abbrev Orthogonal4 := Matrix.orthogonalGroup (Fin 4) ℝ

noncomputable def principal (w : Perm → ℝ) (i : Fin 4) : ℝ := blockMass w {0,i} {0,i}

private noncomputable def diagMass (w : Perm → ℝ) : ℝ := ∑ i, blockMass w {i} {i}

private noncomputable def crossMass (w : Perm → ℝ) : ℝ :=
  blockMass w {0,1} {0,2} + blockMass w {0,1} {1,3} -
    blockMass w {0,2} {0,1} - blockMass w {0,2} {2,3}

noncomputable def obstruction (w : Perm → ℝ) : ℝ := (crossMass w - diagMass w) / 4

def exceptional (σ : Perm) : ℤ :=
  match _root_.MDO4.Certificate.code σ with
  | 1234 => 2
  | 1243 | 1324 | 1423 | 1432 | 2134 | 2314 | 3214 | 3241 | 4132 | 4231 => 1
  | _ => 0

private def indicator (I J : Finset (Fin 4)) (σ : Perm) : ℤ := if I.image σ = J then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem exceptional_pointwise : ∀ σ : Perm, 2 * exceptional σ =
    (∑ i : Fin 4, indicator {i} {i} σ) - (indicator {0,1} {0,2} σ + indicator {0,1} {1,3} σ -
      indicator {0,2} {0,1} σ - indicator {0,2} {2,3} σ) := by decide

private theorem cast_indicator_sum (w : Perm → ℝ) (I J : Finset (Fin 4)) :
    (∑ σ : Perm, (indicator I J σ : ℝ) * w σ) = blockMass w I J := by
  simp [indicator, blockMass, apply_ite, ite_mul]

theorem obstruction_eq_exceptional (w : Perm → ℝ) :
    obstruction w = -(∑ σ : Perm, (exceptional σ : ℝ) * w σ)/2 := by
  have h (σ : Perm) : 2 * (exceptional σ : ℝ) =
      (∑ i : Fin 4, (indicator {i} {i} σ : ℝ)) -
      ((indicator {0,1} {0,2} σ : ℝ) + (indicator {0,1} {1,3} σ : ℝ) -
        (indicator {0,2} {0,1} σ : ℝ) - (indicator {0,2} {2,3} σ : ℝ)) := by
    exact_mod_cast exceptional_pointwise σ
  have hs := congrArg (fun f : Perm → ℝ => ∑ σ, f σ * w σ) (funext h)
  simp only [mul_assoc, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_mul] at hs
  rw [Finset.sum_comm] at hs
  simp only [cast_indicator_sum] at hs
  unfold obstruction crossMass diagMass
  linarith only [hs]

private def minor (A : Mat) (i j a b : Fin 4) : ℝ := A i a * A j b - A i b * A j a

private def diagSquare (A : Mat) : ℝ := ∑ i, (A i i)^2

private def crossSquare (A : Mat) : ℝ :=
  (minor A 0 1 0 2)^2 + (minor A 0 1 1 3)^2 - (minor A 0 2 0 1)^2 - (minor A 0 2 2 3)^2

private def coordProduct (q : Quat) : ℝ := q.re * q.imI * q.imJ * q.imK

private theorem principal_real (O : Orthogonal4) (i : Fin 4) (hi : i ≠ 0) :
    principal (weight (complexOrthogonal O)) i = (minor O.val 0 i 0 i)^2 := by
  have h := pairMarginal_eq_normSq (complexOrthogonal O) 0 i 0 i hi.symm hi.symm
  change _ = Complex.normSq ((O.val 0 0 : ℂ) * (O.val i i : ℂ) -
    (O.val 0 i : ℂ) * (O.val i 0 : ℂ)) at h
  simpa [principal, blockMass, Finset.image_insert, Finset.image_singleton, minor,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.normSq_apply, pow_two] using h

private theorem block_pair_real (O : Orthogonal4) (i j a b : Fin 4) (hij : i ≠ j) (hab : a ≠ b) :
    blockMass (weight (complexOrthogonal O)) {i,j} {a,b} = (minor O.val i j a b)^2 := by
  have h := pairMarginal_eq_normSq (complexOrthogonal O) i j a b hij hab
  change _ = Complex.normSq ((O.val i a : ℂ) * (O.val j b : ℂ) -
    (O.val i b : ℂ) * (O.val j a : ℂ)) at h
  simpa [blockMass, Finset.image_insert, Finset.image_singleton, minor,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.normSq_apply, pow_two] using h

private theorem diag_real (O : Orthogonal4) :
    diagMass (weight (complexOrthogonal O)) = diagSquare O.val := by
  unfold diagMass diagSquare
  apply Finset.sum_congr rfl
  intro i _
  simp only [blockMass, Finset.image_singleton, Finset.singleton_inj]
  change rowMarginal (complexOrthogonal O) i i = _
  rw [rowMarginal_eq_normSq]
  change Complex.normSq (O.val i i : ℂ) = _
  simp [Complex.normSq_apply, pow_two]

private theorem cross_real (O : Orthogonal4) :
    crossMass (weight (complexOrthogonal O)) = crossSquare O.val := by
  simp (disch := decide) only [crossMass, crossSquare, block_pair_real]

private def spinMatrix (q r : Quat) : Mat :=
  let a := q.re
  let b := q.imI
  let c := q.imJ
  let d := q.imK
  let t := r.re
  let u := r.imI
  let v := r.imJ
  let w := r.imK
  ![![a*t+b*u+c*v+d*w, a*u-b*t-c*w+d*v, a*v+b*w-c*t-d*u, a*w-b*v+c*u-d*t],
    ![-a*u+b*t-c*w+d*v, a*t+b*u-c*v-d*w, -a*w+b*v+c*u-d*t, a*v+b*w+c*t+d*u],
    ![-a*v+b*w+c*t-d*u, a*w+b*v+c*u+d*t, a*t-b*u+c*v-d*w, -a*u-b*t+c*w+d*v],
    ![-a*w-b*v+c*u+d*t, -a*v+b*w-c*t+d*u, a*u+b*t+c*w+d*v, a*t-b*u-c*v+d*w]]

private def columnSign (b : Bool) : Fin 4 → ℝ := if b then ![1,-1,-1,-1] else ![1,1,1,1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
private theorem spin_entry (q r : Quat) (b : Bool) (i j : Fin 4) :
    spin q r b i j = columnSign b j * spinMatrix q r i j := by
  have h₀ (v : Quat) : QuaternionCover.twist false v = v := by simp [QuaternionCover.twist]
  have h₁ (v : Quat) : QuaternionCover.twist true v = star v := by simp [QuaternionCover.twist]
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp only [spin, h₀, h₁, coords, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;>
    simp (disch := decide) [QuaternionCover.basisVec, QuaternionCover.ofCoords, spinMatrix,
      columnSign, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> ring

set_option maxRecDepth 16384 in
private theorem spin_diag (q r : Quat) (b : Bool) :
    diagSquare (spin q r b) = 4 * ∑ i, (coords q i)^2*(coords r i)^2 := by
  cases b <;>
    norm_num [diagSquare, spin_entry, coords, spinMatrix, columnSign, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
private theorem spin_cross (q r : Quat) (b : Bool) :
    crossSquare (spin q r b) = -8 *
      ((Quaternion.normSq q)^2 * coordProduct r + (Quaternion.normSq r)^2 * coordProduct q) := by
  cases b <;>
    norm_num [crossSquare, minor, spin_entry, spinMatrix, columnSign, coordProduct, Quaternion.normSq_def',
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> ring

private def pairCoord (q r : Quat) (i : Fin 4) : ℝ :=
  (coords q 0)^2 + (coords q i)^2 + (coords r 0)^2 + (coords r i)^2-1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
private theorem spin_principal (q r : Quat) (b : Bool) (i : Fin 4) (hi : i ≠ 0)
    (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1) :
    (minor (spin q r b) 0 i 0 i)^2 = (pairCoord q r i)^2 := by
  have h (k : Fin 4) (hk : k ≠ 0) : minor (spin q r b) 0 k 0 k = (if b then -1 else 1) *
      (((coords q 0)^2 + (coords q k)^2) * Quaternion.normSq r +
       ((coords r 0)^2 + (coords r k)^2) * Quaternion.normSq q -
       Quaternion.normSq q * Quaternion.normSq r) := by
    cases b <;> fin_cases k <;> first
    | exact False.elim (hk rfl)
    | (norm_num [minor, spin_entry, spinMatrix, columnSign, coords, Quaternion.normSq_def',
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring)
  rw [h i hi, hq, hr]
  cases b <;> simp [pairCoord] <;> ring

private theorem coord_sum_sq (q : Quat) : ∑ i, (coords q i)^2 = Quaternion.normSq q := by
  rw [Quaternion.normSq_def', Fin.sum_univ_four]
  simp [coords, pow_two]

private theorem scalar_pairCoord (q r : Quat) (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1) :
    -(2*(coordProduct q + coordProduct r)) - (∑ i, (coords q i)^2*(coords r i)^2) ≤
      |pairCoord q r 2 * pairCoord q r 3| := by
  let x (i : Fin 4) := |coords q i|
  let y (i : Fin 4) := |coords r i|
  have h := quaternion_scalar_bound x y (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) (by
    simp only [x, y, sq_abs, coord_sum_sq, hq, hr])
  have hn := (coord_sum_sq r).trans hr
  rw [Fin.sum_univ_four] at hn
  have h2 : (coords q 0)^2 - (coords r 1)^2 + ((coords q 2)^2 - (coords r 3)^2) =
      pairCoord q r 2 := by unfold pairCoord; linarith only [hn]
  have h3 : (coords q 0)^2 - (coords r 1)^2 + ((coords q 3)^2 - (coords r 2)^2) =
      pairCoord q r 3 := by unfold pairCoord; linarith only [hn]
  simp only [x, y, sq_abs, ← abs_mul, h2, h3] at h
  have hqabs := (le_abs_self (-(coordProduct q))).trans_eq (abs_neg _)
  have hrabs := (le_abs_self (-(coordProduct r))).trans_eq (abs_neg _)
  change 2 * (|coordProduct q| + |coordProduct r|) - _ ≤ _ at h
  linarith only [h, hqabs, hrabs]

private theorem coordProduct_eq_prod (q : Quat) : coordProduct q = ∏ i, coords q i := by
  simp [coordProduct, Fin.prod_univ_four, coords, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]

set_option maxRecDepth 8192 in
private theorem exists_index_permutation : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
    ∃ π : Perm, π 0 = 0 ∧ π 2 = i ∧ π 3 = j := by decide

private theorem scalar_pairCoord_at (q r : Quat) (hq : Quaternion.normSq q = 1)
    (hr : Quaternion.normSq r = 1) (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    -(2*(coordProduct q + coordProduct r)) - (∑ k, (coords q k)^2*(coords r k)^2) ≤
      |pairCoord q r i * pairCoord q r j| := by
  obtain ⟨π,h₀,h₂,h₃⟩ := exists_index_permutation i j hi hj hij
  let reindex (v : Quat) : Quat := QuaternionCover.ofCoords (coords v ∘ π)
  have he (v : Quat) (k : Fin 4) : coords (reindex v) k = coords v (π k) := by
    simp [reindex, QuaternionCover.coords_ofCoords]
  have hn (v : Quat) : Quaternion.normSq (reindex v) = Quaternion.normSq v := by
    rw [← coord_sum_sq (reindex v), ← coord_sum_sq v]
    simp only [he]
    exact Equiv.sum_comp π (fun k => (coords v k)^2)
  have hp (v : Quat) : coordProduct (reindex v) = coordProduct v := by
    simp only [coordProduct_eq_prod, he]
    exact Equiv.prod_comp π (coords v)
  have hs : (∑ k, (coords (reindex q) k)^2 * (coords (reindex r) k)^2) =
      ∑ k, (coords q k)^2 * (coords r k)^2 := by
    simp only [he]
    exact Equiv.sum_comp π (fun k => (coords q k)^2 * (coords r k)^2)
  have hpair (k : Fin 4) : pairCoord (reindex q) (reindex r) k = pairCoord q r (π k) := by
    simp only [pairCoord, he, h₀]
  have h := scalar_pairCoord (reindex q) (reindex r) ((hn q).trans hq) ((hn r).trans hr)
  simpa only [hp, hs, hpair, h₂, h₃] using h

theorem obstruction_le_principal_real_of_indices (O : Orthogonal4) (i j : Fin 4)
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    obstruction (weight (complexOrthogonal O)) ≤ Real.sqrt
      (principal (weight (complexOrthogonal O)) i * principal (weight (complexOrthogonal O)) j) := by
  obtain ⟨q,r,b,hq,hr,hO⟩ := QuaternionCover.exists_spin_of_orthogonal O
  rw [obstruction, cross_real, diag_real, principal_real O i hi, principal_real O j hj,
    hO, spin_cross, spin_diag, spin_principal q r b i hi hq hr, spin_principal q r b j hj hq hr,
    ← mul_pow, Real.sqrt_sq_eq_abs, hq, hr]
  norm_num
  have h := scalar_pairCoord_at q r hq hr i j hi hj hij
  rw [abs_mul] at h
  linarith only [h]

private theorem obstruction_mix {w v₁ v₂ : Perm → ℝ} {a : ℝ}
    (h : ∀ I J, blockMass w I J = a * blockMass v₁ I J + (1-a)*blockMass v₂ I J) :
    obstruction w = a * obstruction v₁ + (1-a) * obstruction v₂ := by
  simp only [obstruction, crossMass, diagMass, h, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem principal_nonnegative (U : Unitary4) (i : Fin 4) (hi : i ≠ 0) :
    0 ≤ principal (weight U) i := by
  simpa only [principal, blockMass, Finset.image_insert, Finset.image_singleton,
    pairMarginal_eq_normSq U 0 i 0 i hi.symm hi.symm] using
    Complex.normSq_nonneg (U.val 0 0 * U.val i i - U.val 0 i * U.val i 0)

private theorem sqrt_mul_mixture (a b x y u v : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    a * Real.sqrt (x*y) + b * Real.sqrt (u*v) ≤ Real.sqrt ((a*x+b*u)*(a*y+b*v)) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  rw [Real.sq_sqrt (by positivity : 0 ≤ (a*x+b*u)*(a*y+b*v)), Real.sqrt_mul hx, Real.sqrt_mul hu]
  let X := Real.sqrt x
  let Y := Real.sqrt y
  let U := Real.sqrt u
  let V := Real.sqrt v
  have hx' : X^2=x := Real.sq_sqrt hx
  have hy' : Y^2=y := Real.sq_sqrt hy
  have hu' : U^2=u := Real.sq_sqrt hu
  have hv' : V^2=v := Real.sq_sqrt hv
  change (a*(X*Y)+b*(U*V))^2 ≤ (a*x+b*u)*(a*y+b*v)
  rw [← hx', ← hy', ← hu', ← hv']
  nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (X*V-U*Y))]

theorem obstruction_le_principal_of_indices (U : Unitary4) (i j : Fin 4)
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    obstruction (weight U) ≤ Real.sqrt (principal (weight U) i * principal (weight U) j) := by
  obtain ⟨O₁,O₂,a,ha,hmix⟩ := exists_two_real_block_laws (n := Fin 4) (by decide) U
  let V₁ := complexOrthogonal O₁
  let V₂ := complexOrthogonal O₂
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ha.2
  have hP (i : Fin 4) : principal (weight U) i =
      a * principal (weight V₁) i + (1-a) * principal (weight V₂) i := hmix _ _
  rw [obstruction_mix hmix, hP i, hP j]
  exact (add_le_add (mul_le_mul_of_nonneg_left
    (obstruction_le_principal_real_of_indices O₁ i j hi hj hij) ha.1)
    (mul_le_mul_of_nonneg_left (obstruction_le_principal_real_of_indices O₂ i j hi hj hij) hb)).trans
    (sqrt_mul_mixture a (1-a) _ _ _ _ ha.1 hb
      (principal_nonnegative V₁ i hi) (principal_nonnegative V₁ j hj)
      (principal_nonnegative V₂ i hi) (principal_nonnegative V₂ j hj))

end OMA.MDO4.SpectralOrbit

namespace OMA.MDO4.BlockGapCoordinates

open scoped BigOperators Matrix

open RelaxedOrders (permutation)

set_option maxRecDepth 8192 in
def blockSets : Fin 13 → Finset (Fin 4) × Finset (Fin 4) :=
  ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]

set_option maxRecDepth 8192 in
def blockIndicatorInt (I J : Finset (Fin 4)) (p : Fin 24) : ℤ :=
  if I.image (permutation p) = J then 1 else 0

set_option maxRecDepth 8192 in
def exceptionalInt : Fin 24 → ℤ :=
  ![2, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0]

set_option maxRecDepth 8192 in
def ordinaryInt : Fin 13 → Fin 24 → ℤ :=
  ![
    ![1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
    ![1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0],
    ![1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
    ![1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0]]

set_option maxRecDepth 8192 in
def exceptional (p : Fin 24) : ℝ := exceptionalInt p

set_option maxRecDepth 8192 in
def ordinary (i : Fin 13) (p : Fin 24) : ℝ := ordinaryInt i p

set_option maxRecDepth 8192 in
def blockIndicator (I J : Finset (Fin 4)) (p : Fin 24) : ℝ := blockIndicatorInt I J p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem ordinaryInt_eq_blockIndicator (i : Fin 13) (p : Fin 24) :
    ordinaryInt i p = blockIndicatorInt (blockSets i).1 (blockSets i).2 p := by
  revert i p
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem exceptionalInt_eq_blocks (p : Fin 24) :
    2 * exceptionalInt p =
      (∑ i : Fin 4, blockIndicatorInt {i} {i} p) +
      blockIndicatorInt {0,1} {0,2} p + blockIndicatorInt {0,1} {1,3} p -
      blockIndicatorInt {0,2} {0,1} p - blockIndicatorInt {0,2} {2,3} p := by
  revert p
  decide +kernel

set_option maxRecDepth 8192 in
theorem exceptionalInt_eq_conjugate (p : Fin 24) :
    exceptionalInt p = SpectralOrbit.exceptional
      (Equiv.swap (1 : Fin 4) 2 * permutation p * Equiv.swap (1 : Fin 4) 2) := by
  revert p
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem permutation_bijective : Function.Bijective permutation := by
  decide +kernel

set_option maxRecDepth 8192 in
noncomputable def expectation (w : SpectralOrbit.Perm → ℝ) :
    (Fin 24 → ℝ) →ₗ[ℝ] ℝ where
  toFun g := ∑ p, g p * w (permutation p)
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a x := by simp [mul_assoc, Finset.mul_sum]

set_option maxRecDepth 8192 in
noncomputable def ordinaryCost (w : SpectralOrbit.Perm → ℝ) (i : Fin 13) : ℝ :=
  blockMass w (blockSets i).1 (blockSets i).2

set_option maxRecDepth 8192 in
theorem expectation_blockIndicator (w : SpectralOrbit.Perm → ℝ) (I J : Finset (Fin 4)) :
    expectation w (blockIndicator I J) = blockMass w I J := by
  let e := Equiv.ofBijective permutation permutation_bijective
  simpa [e, expectation, blockIndicator, blockIndicatorInt, blockMass, apply_ite, ite_mul] using
    (Equiv.sum_comp e (fun σ => if I.image σ = J then w σ else 0))

set_option maxRecDepth 8192 in
theorem expectation_ordinary (w : SpectralOrbit.Perm → ℝ) (i : Fin 13) :
    expectation w (ordinary i) = ordinaryCost w i := by
  have h : ordinary i = blockIndicator (blockSets i).1 (blockSets i).2 := by
    funext p
    simp [ordinary, blockIndicator, ordinaryInt_eq_blockIndicator]
  rw [h, expectation_blockIndicator]
  rfl

set_option maxRecDepth 8192 in
theorem ordinaryCost_nonneg (U : SpectralOrbit.Unitary4) (i : Fin 13) :
    0 ≤ ordinaryCost (weight U) i := by
  classical
  let I := (blockSets i).1
  let J := (blockSets i).2
  change 0 ≤ blockMass (weight U) I J
  by_cases he : I.card = J.card
  · let e : I ≃ J := Fintype.equivOfCardEq (by simpa using he)
    rw [show blockMass (weight U) I J = _ from
      blockMarginal_eq_normSq_det U I J (Equiv.refl I) e]
    exact Complex.normSq_nonneg _
  · rw [blockMass_zero_of_card_ne _ _ _ he]

end OMA.MDO4.BlockGapCoordinates

namespace OMA.MDO4.BlockGapRelabel

open scoped BigOperators Matrix

open SpectralOrbit (Perm Unitary4)

open RelaxedOrders (permutation)

open BlockGapCoordinates (expectation exceptional ordinary ordinaryCost)

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

def relabelPerm (row col : Perm) : Perm ≃ Perm where
  toFun σ := col * σ * row⁻¹
  invFun σ := col⁻¹ * σ * row
  left_inv σ := by group
  right_inv σ := by group

def relabelUnitary (row col : Perm) (U : Unitary4) : Unitary4 := by
  refine ⟨U.val.submatrix row col, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  change U.val.submatrix row col * (star U.val).submatrix col row = 1
  have h : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
  rw [Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]

theorem prod_submatrix (A : Mat) (row col σ : Perm) :
    (∏ i, (A.submatrix row col) i (σ i)) = ∏ i, A i (relabelPerm row col σ i) := by
  simpa [relabelPerm, Equiv.Perm.mul_apply] using
    Equiv.prod_comp row (fun i => A i ((col * σ * row⁻¹) i))

theorem weight_relabel (U : Unitary4) (row col σ : Perm) :
    weight (relabelUnitary row col U) σ = weight U (relabelPerm row col σ) := by
  have hdet : ((star U.val).submatrix col row).det =
      ((Equiv.Perm.sign col : ℤ) : ℂ) * ((Equiv.Perm.sign row : ℤ) : ℂ) * (star U.val).det := by
    have hsub : (star U.val).submatrix col row =
        ((star U.val).submatrix col id).submatrix id row := rfl
    rw [hsub, Matrix.det_permute', Matrix.det_permute]
    ring
  change (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, (U.val.submatrix row col) i (σ i)) *
    ((star U.val).submatrix col row).det).re = _
  rw [hdet, prod_submatrix]
  unfold weight
  simp only [relabelPerm, Equiv.coe_fn_mk, map_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]
  congr 1
  ring

set_option maxHeartbeats 12000000 in
private theorem permutation_bijective : Function.Bijective permutation := by decide +kernel

noncomputable def permutationEquiv : Fin 24 ≃ Perm := Equiv.ofBijective permutation permutation_bijective

noncomputable def relabelIndex (row col : Perm) : Fin 24 ≃ Fin 24 :=
  permutationEquiv.trans ((relabelPerm row col).trans permutationEquiv.symm)

@[simp] theorem permutation_relabelIndex (row col : Perm) (p : Fin 24) :
    permutation (relabelIndex row col p) = relabelPerm row col (permutation p) := by
  exact permutationEquiv.apply_symm_apply _

theorem expectation_relabel (U : Unitary4) (row col : Perm) (g : Fin 24 → ℝ) :
    expectation (weight (relabelUnitary row col U)) (g ∘ relabelIndex row col) =
      expectation (weight U) g := by
  change (∑ p, g (relabelIndex row col p) * weight (relabelUnitary row col U) (permutation p)) =
    ∑ p, g p * weight U (permutation p)
  simp only [weight_relabel, ← permutation_relabelIndex]
  exact Equiv.sum_comp (relabelIndex row col) (fun p => g p * weight U (permutation p))

end OMA.MDO4.BlockGapRelabel

namespace OMA.MDO4.ContactOrbitData

open RelaxedOrders (permutation)

open BlockGapCoordinates

abbrev row (r : Fin 24) := permutation r

def flip : Fin 24 → Bool :=
  ![false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false]

private def inverseIndex : Fin 24 → Fin 24 :=
  ![0, 1, 2, 4, 3, 5, 6, 7, 12, 18, 13, 19, 8, 10, 14, 20, 16, 22, 9, 11, 15, 21, 17, 23]

def vertexTable : Fin 24 → Fin 24 → Fin 24 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
    ![0, 1, 5, 3, 4, 2, 6, 7, 19, 13, 18, 12, 11, 9, 21, 15, 23, 17, 10, 8, 20, 14, 22, 16],
    ![0, 5, 2, 3, 4, 1, 14, 16, 8, 22, 10, 20, 12, 13, 6, 19, 7, 18, 17, 15, 11, 21, 9, 23],
    ![0, 5, 1, 3, 4, 2, 14, 16, 15, 13, 17, 12, 20, 22, 21, 19, 23, 18, 10, 8, 11, 6, 9, 7],
    ![0, 2, 5, 3, 4, 1, 21, 23, 19, 22, 18, 20, 11, 9, 6, 8, 7, 10, 17, 15, 12, 14, 13, 16],
    ![0, 2, 1, 3, 4, 5, 21, 23, 15, 9, 17, 11, 20, 22, 14, 8, 16, 10, 18, 19, 12, 6, 13, 7],
    ![0, 1, 14, 20, 15, 21, 6, 7, 8, 10, 9, 11, 12, 18, 2, 4, 23, 17, 13, 19, 3, 5, 22, 16],
    ![0, 1, 21, 20, 15, 14, 6, 7, 19, 18, 13, 12, 11, 10, 5, 4, 16, 17, 9, 8, 3, 2, 22, 23],
    ![0, 21, 14, 20, 15, 1, 2, 23, 8, 22, 9, 3, 12, 18, 6, 19, 7, 13, 17, 4, 11, 5, 10, 16],
    ![0, 21, 1, 20, 15, 14, 2, 23, 4, 18, 17, 12, 3, 22, 5, 19, 16, 13, 9, 8, 11, 6, 10, 7],
    ![0, 14, 21, 20, 15, 1, 5, 16, 19, 22, 13, 3, 11, 10, 6, 8, 7, 9, 17, 4, 12, 2, 18, 23],
    ![0, 14, 1, 20, 15, 21, 5, 16, 4, 10, 17, 11, 3, 22, 2, 8, 23, 9, 13, 19, 12, 6, 18, 7],
    ![0, 5, 6, 11, 19, 21, 14, 16, 8, 10, 22, 20, 12, 17, 2, 4, 23, 18, 13, 15, 3, 1, 9, 7],
    ![0, 5, 21, 11, 19, 6, 14, 16, 15, 17, 13, 12, 20, 10, 1, 4, 7, 18, 22, 8, 3, 2, 9, 23],
    ![0, 21, 6, 11, 19, 5, 2, 23, 8, 9, 22, 3, 12, 17, 14, 15, 16, 13, 18, 4, 20, 1, 10, 7],
    ![0, 21, 5, 11, 19, 6, 2, 23, 4, 17, 18, 12, 3, 9, 1, 15, 7, 13, 22, 8, 20, 14, 10, 16],
    ![0, 6, 21, 11, 19, 5, 1, 7, 15, 9, 13, 3, 20, 10, 14, 8, 16, 22, 18, 4, 12, 2, 17, 23],
    ![0, 6, 5, 11, 19, 21, 1, 7, 4, 10, 18, 20, 3, 9, 2, 8, 23, 22, 13, 15, 12, 14, 17, 16],
    ![0, 2, 6, 12, 8, 14, 21, 23, 19, 18, 22, 20, 11, 17, 5, 4, 16, 10, 9, 15, 3, 1, 13, 7],
    ![0, 2, 14, 12, 8, 6, 21, 23, 15, 17, 9, 11, 20, 18, 1, 4, 7, 10, 22, 19, 3, 5, 13, 16],
    ![0, 14, 6, 12, 8, 2, 5, 16, 19, 13, 22, 3, 11, 17, 21, 15, 23, 9, 10, 4, 20, 1, 18, 7],
    ![0, 14, 2, 12, 8, 6, 5, 16, 4, 17, 10, 11, 3, 13, 1, 15, 7, 9, 22, 19, 20, 21, 18, 23],
    ![0, 6, 14, 12, 8, 2, 1, 7, 15, 13, 9, 3, 20, 18, 21, 19, 23, 22, 10, 4, 11, 5, 17, 16],
    ![0, 6, 2, 12, 8, 14, 1, 7, 4, 18, 10, 20, 3, 13, 5, 19, 16, 22, 9, 15, 11, 21, 17, 23]]

def axisTable : Fin 24 → Fin 13 → Fin 13 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
    ![0, 2, 1, 3, 4, 6, 5, 11, 12, 9, 10, 7, 8],
    ![1, 0, 2, 3, 5, 4, 6, 7, 8, 11, 12, 9, 10],
    ![1, 2, 0, 3, 5, 6, 4, 9, 10, 11, 12, 7, 8],
    ![2, 0, 1, 3, 6, 4, 5, 11, 12, 7, 8, 9, 10],
    ![2, 1, 0, 3, 6, 5, 4, 9, 10, 7, 8, 11, 12],
    ![0, 2, 1, 4, 3, 5, 6, 12, 11, 9, 10, 8, 7],
    ![0, 1, 2, 4, 3, 6, 5, 8, 7, 9, 10, 12, 11],
    ![2, 0, 1, 4, 5, 3, 6, 12, 11, 8, 7, 9, 10],
    ![2, 1, 0, 4, 5, 6, 3, 9, 10, 8, 7, 12, 11],
    ![1, 0, 2, 4, 6, 3, 5, 8, 7, 12, 11, 9, 10],
    ![1, 2, 0, 4, 6, 5, 3, 9, 10, 12, 11, 8, 7],
    ![1, 2, 0, 5, 3, 4, 6, 10, 9, 11, 12, 8, 7],
    ![1, 0, 2, 5, 3, 6, 4, 8, 7, 11, 12, 10, 9],
    ![2, 1, 0, 5, 4, 3, 6, 10, 9, 8, 7, 11, 12],
    ![2, 0, 1, 5, 4, 6, 3, 11, 12, 8, 7, 10, 9],
    ![0, 1, 2, 5, 6, 3, 4, 8, 7, 10, 9, 11, 12],
    ![0, 2, 1, 5, 6, 4, 3, 11, 12, 10, 9, 8, 7],
    ![2, 1, 0, 6, 3, 4, 5, 10, 9, 7, 8, 12, 11],
    ![2, 0, 1, 6, 3, 5, 4, 12, 11, 7, 8, 10, 9],
    ![1, 2, 0, 6, 4, 3, 5, 10, 9, 12, 11, 7, 8],
    ![1, 0, 2, 6, 4, 5, 3, 7, 8, 12, 11, 10, 9],
    ![0, 2, 1, 6, 5, 3, 4, 12, 11, 10, 9, 7, 8],
    ![0, 1, 2, 6, 5, 4, 3, 7, 8, 10, 9, 12, 11]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem vertex_left : ∀ r p, vertexTable (inverseIndex r) (vertexTable r p) = p := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem vertex_right : ∀ r p, vertexTable r (vertexTable (inverseIndex r) p) = p := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem axis_left : ∀ r i, axisTable (inverseIndex r) (axisTable r i) = i := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem axis_right : ∀ r i, axisTable r (axisTable (inverseIndex r) i) = i := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
def vertex (r : Fin 24) : Fin 24 ≃ Fin 24 :=
  ⟨vertexTable r,vertexTable (inverseIndex r),vertex_left r,vertex_right r⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
def axis (r : Fin 24) : Fin 13 ≃ Fin 13 :=
  ⟨axisTable r,axisTable (inverseIndex r),axis_left r,axis_right r⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem permutation_vertex : ∀ (r p : Fin 24), permutation (vertex r p) =
    row r * (if flip r then (permutation p)⁻¹ else permutation p) * (row r)⁻¹ := by
  intro r
  fin_cases r <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem exceptional_table : ∀ r p, exceptionalInt (vertexTable r p) = exceptionalInt p := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem exceptional_vertex (r p : Fin 24) : exceptional (vertex r p) = exceptional p := by
  exact congrArg (fun n : ℤ => (n : ℝ)) (exceptional_table r p)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem ordinary_table : ∀ r i p, ordinaryInt (axisTable r i) (vertexTable r p) =
    ordinaryInt i p := by
  intro r
  fin_cases r <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem ordinary_vertex (r : Fin 24) (i : Fin 13) (p : Fin 24) :
    ordinary (axis r i) (vertex r p) = ordinary i p := by
  exact congrArg (fun n : ℤ => (n : ℝ)) (ordinary_table r i p)

end OMA.MDO4.ContactOrbitData

namespace OMA.MDO4.BudgetSymmetry

open scoped Matrix BigOperators

open SpectralOrbit (Perm Unitary4)

open BlockGapRelabel (Mat relabelPerm relabelUnitary)

open BlockGapCoordinates (expectation exceptional ordinary ordinaryCost expectation_ordinary)

open RelaxedOrders (permutation)

theorem prod_transpose (A : Mat) (s : Perm) : (∏ i, Aᵀ i (s i)) = ∏ i, A i (s⁻¹ i) := by
  simpa using Equiv.prod_comp s (fun i => A i (s⁻¹ i))

theorem weight_transpose (U : Unitary4) (s : Perm) :
    weight (Matrix.UnitaryGroup.transpose U) s = weight U s⁻¹ := by
  unfold weight
  change (((Equiv.Perm.sign s : ℤ) : ℂ) * (∏ i, U.valᵀ i (s i)) * (star (U.valᵀ)).det).re = _
  rw [prod_transpose, show star (U.valᵀ) = (star U.val)ᵀ from rfl, Matrix.det_transpose, Equiv.Perm.sign_inv]

def moveUnitary (q : Perm) (flip : Bool) (U : Unitary4) : Unitary4 :=
  if flip then Matrix.UnitaryGroup.transpose (relabelUnitary q q U) else relabelUnitary q q U

theorem weight_moveUnitary (q : Perm) (flip : Bool) (U : Unitary4) (s : Perm) :
    weight (moveUnitary q flip U) s = weight U (q * (if flip then s⁻¹ else s) * q⁻¹) := by
  cases flip <;> simp only [moveUnitary, Bool.false_eq_true, if_false, if_true, weight_transpose] <;>
    exact BlockGapRelabel.weight_relabel U q q _

section Transport

variable {q : Perm} {flip : Bool} {v : Fin 24 ≃ Fin 24} {a : Fin 13 ≃ Fin 13}

private theorem expectation_transport (U : Unitary4) (g : Fin 24 → ℝ)
    (hv : ∀ p, permutation (v p) = q * (if flip then (permutation p)⁻¹ else permutation p) * q⁻¹) :
    expectation (weight (moveUnitary q flip U)) (g ∘ v) = expectation (weight U) g := by
  change (∑ p, g (v p)*weight (moveUnitary q flip U) (permutation p)) = ∑ p, g p*weight U (permutation p)
  simp only [weight_moveUnitary, ← hv]
  exact Equiv.sum_comp v (fun p => g p * weight U (permutation p))

private theorem exceptional_transport (U : Unitary4)
    (hv : ∀ p, permutation (v p) = q * (if flip then (permutation p)⁻¹ else permutation p) * q⁻¹)
    (he : ∀ p, exceptional (v p) = exceptional p) :
    expectation (weight (moveUnitary q flip U)) exceptional = expectation (weight U) exceptional := by
  have h := expectation_transport U exceptional hv
  rwa [show exceptional ∘ v = exceptional from funext he] at h

private theorem ordinaryCost_transport (U : Unitary4)
    (hv : ∀ p, permutation (v p) = q * (if flip then (permutation p)⁻¹ else permutation p) * q⁻¹)
    (ho : ∀ i p, ordinary (a i) (v p) = ordinary i p) (i : Fin 13) :
    ordinaryCost (weight (moveUnitary q flip U)) i = ordinaryCost (weight U) (a i) := by
  have he := expectation_transport U (ordinary (a i)) hv
  rwa [show ordinary (a i) ∘ v = ordinary i from funext (ho i), expectation_ordinary, expectation_ordinary] at he

end Transport

open ContactOrbitData (row flip vertex axis permutation_vertex exceptional_vertex ordinary_vertex)

def stabilizerUnitary (r : Fin 24) (U : Unitary4) : Unitary4 := moveUnitary (row r) (flip r) U

theorem exceptional_stabilizer (r : Fin 24) (U : Unitary4) :
    expectation (weight (stabilizerUnitary r U)) exceptional = expectation (weight U) exceptional :=
  exceptional_transport U (permutation_vertex r) (exceptional_vertex r)

theorem ordinaryCost_stabilizer (r : Fin 24) (U : Unitary4) (i : Fin 13) :
    ordinaryCost (weight (stabilizerUnitary r U)) i = ordinaryCost (weight U) (axis r i) :=
  ordinaryCost_transport U (permutation_vertex r) (ordinary_vertex r) i

end OMA.MDO4.BudgetSymmetry

namespace OMA.MDO4.SpectralOrbit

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

theorem reserve_principal_pair {τ A B : ℝ} (hA : 0 < A) (hAB : τ^2 ≤ A*B) (x : ℝ) :
    2*τ*x ≤ x^2*A+B := by
  apply (mul_le_mul_iff_of_pos_right hA).1
  nlinarith only [hAB, sq_nonneg (x*A-τ)]

theorem compress_principal_budget {τ A B C a b c r : ℝ}
    (hτ : 0 < τ) (hA : 0 < A) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hAB : τ^2 ≤ A*B) (hAC : τ^2 ≤ A*C) (hcost : a*A+b*B+c*C+r < 2*τ) :
    0 < 1-a*(b+c) ∧ a*A+r/(1-a*(b+c)) < 2*τ := by
  have hu := sub_pos.mpr (principal_star_budget hτ hA.le ha hb hc hAB hAC (by linarith))
  have h : r < (2*τ-a*A)*(1-a*(b+c)) := by
    nlinarith only [hcost, mul_le_mul_of_nonneg_left (reserve_principal_pair hA hAB a) hb,
      mul_le_mul_of_nonneg_left (reserve_principal_pair hA hAC a) hc]
  exact ⟨hu, by linarith only [(div_lt_iff₀ hu).2 h]⟩

theorem compress_by_mass_bound {τ P a h R S : ℝ} (hP : 0 < P)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hS : 0 ≤ S)
    (hR : h*τ^2 ≤ P*R) (hcost : a*P+R+S < 2*τ) :
    0 < 1-a*h ∧ a*P+S/(1-a*h) < 2*τ := by
  have hsum : a*P^2+h*τ^2 < 2*τ*P := by
    nlinarith only [hR, mul_lt_mul_of_pos_right hcost hP, mul_nonneg hS hP.le]
  have hu : 0 < 1-a*h := by
    rcases ha.eq_or_lt with h0 | h0
    · simp [← h0]
    · by_contra! hbad
      have hbig : 1 ≤ a*h := by linarith
      nlinarith only [mul_lt_mul_of_pos_left hsum h0, sq_nonneg (a*P-τ),
        mul_le_mul_of_nonneg_right hbig (sq_nonneg τ)]
  have reserve : 2*τ*a*h ≤ a^2*h*P+R := by
    apply (mul_le_mul_iff_of_pos_right hP).1
    nlinarith only [hR, mul_nonneg hh (sq_nonneg (a*P-τ))]
  have bound : S < (2*τ-a*P)*(1-a*h) := by nlinarith only [hcost,reserve]
  exact ⟨hu, by linarith only [(div_lt_iff₀ hu).2 bound]⟩

theorem harmonic_root_budget {τ A B F s t : ℝ} (hτ : 0 ≤ τ) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hF : 0 ≤ F) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s+t)
    (h : τ ≤ A*(B+F)) : (s*t/(s+t))*τ^2 ≤ A^2*(s*B^2+t*F^2) := by
  have root := (sq_le_sq₀ hτ (mul_nonneg hA (add_nonneg hB hF))).2 h
  have hcs : s*t*(B+F)^2 ≤ (s+t)*(s*B^2+t*F^2) := by
    nlinarith only [sq_nonneg (s*B-t*F)]
  rw [div_mul_eq_mul_div, div_le_iff₀ hst]
  nlinarith only [mul_le_mul_of_nonneg_left root (mul_nonneg hs ht),
    mul_le_mul_of_nonneg_left hcs (sq_nonneg A)]

theorem crossed_pair_cost_pos {τ A F G a d e : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hmatrix : 2*τ ≤ A^2+2*A*(F+G)+2*F*G)
    (hcost : a*A^2+d*F^2+e*G^2 < 2*τ) :
    0 < (1+d)*(1+e)+a*(1-d*e) := by
  by_contra! h
  have hde : 1 < d*e := by
    by_contra! small
    have hprod := mul_nonneg ha (sub_nonneg.mpr small)
    have positive : 0 < (1+d)*(1+e) := by positivity
    linarith
  have hd' : 0 < d := by
    rcases hd.eq_or_lt with h | h
    · norm_num [← h] at hde
    · exact h
  let diff := a*A^2+d*F^2+e*G^2-(A^2+2*A*(F+G)+2*F*G)
  have negative : diff < 0 := by dsimp [diff]; linarith
  have identity : d*(d*e-1)*diff =
      (d*e-1)*(d*F-G-A)^2+((d*e-1)*G-(d+1)*A)^2+
      d*A^2*(-((1+d)*(1+e)+a*(1-d*e))) := by
    dsimp [diff]
    ring
  have nonnegative : 0 ≤ d*(d*e-1)*diff := by
    rw [identity]
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hde.le) (sq_nonneg _))
      (sq_nonneg _)) (mul_nonneg (mul_nonneg hd (sq_nonneg A)) (neg_nonneg.mpr h))
  exact (not_lt_of_ge nonnegative) (mul_neg_of_pos_of_neg (mul_pos hd' (sub_pos.mpr hde)) negative)

theorem shifted_singleton_cost_pos {τ A X Y F a x y f : ℝ}
    (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hF : 0 ≤ F)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : 0 ≤ f)
    (hpair : 2*τ ≤ F^2+2*F*(X+Y)+2*X*Y) (hroot : τ ≤ A*(X+F))
    (hcost : a*A^2+x*X^2+y*Y^2+f*F^2 < 2*τ) :
    0 < (1+x)*(1+(y+a))+f*(1-x*(y+a)) := by
  rcases le_total Y A with h | h
  · apply crossed_pair_cost_pos hf hx (add_nonneg hy ha) hpair
    nlinarith only [hcost,mul_le_mul_of_nonneg_left ((sq_le_sq₀ hY hA).2 h) ha]
  · have bound : 2*τ ≤ F^2+2*F*(X+A)+2*X*A := by
      nlinarith only [hroot,sq_nonneg F,mul_nonneg hF hX]
    apply crossed_pair_cost_pos hf hx (add_nonneg hy ha) bound
    nlinarith only [hcost,mul_le_mul_of_nonneg_left ((sq_le_sq₀ hA hY).2 h) hy]

theorem reciprocal_mixed_budget {τ A X F a x f : ℝ}
    (hτ : 0 < τ) (hA : 0 < A) (hX : 0 ≤ X) (hF : 0 ≤ F)
    (ha : 0 ≤ a) (hx : 0 < x) (hf : 0 < f) (hroot : τ ≤ A*(X+F))
    (hcost : a*A^2+x*X^2+f*F^2 < 2*τ) : a < 1/x+1/f := by
  have hsum : 0 < x+f := add_pos hx hf
  have bound := harmonic_root_budget hτ.le hA.le hX hF hx.le hf.le hsum hroot
  have h := compress_by_mass_bound (τ := τ) (S := 0) (sq_pos_of_pos hA) ha
    (show 0 ≤ x*f/(x+f) by positivity) (le_refl 0) bound (by linarith only [hcost])
  have hratio : a*(x*f/(x+f)) < 1 := sub_pos.mp h.1
  rw [← mul_div_assoc,div_lt_iff₀ hsum] at hratio
  rw [div_add_div _ _ hx.ne' hf.ne',lt_div_iff₀ (mul_pos hx hf)]
  linarith only [hratio]

end OMA.MDO4.SpectralOrbit

namespace OMA.MDO4.CanonicalMatrixBudget

open scoped BigOperators Matrix Quaternion

open QuaternionCover (Vec Quat Mat coords spin orthogonalSpin)

open SpectralOrbit (Perm Unitary4 Orthogonal4)

open BlockGapCoordinates (expectation exceptional ordinaryCost)

noncomputable section

private def squaredNorm (q : Vec) : ℝ := q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2

private def coordinateProduct (q : Vec) : ℝ := q 0 * q 1 * q 2 * q 3

private def spinObstruction (q r : Vec) : ℝ :=
  2 * (coordinateProduct q + coordinateProduct r) - ∑ i, (q i)^2 * (r i)^2

private def spinPrincipal (q r : Vec) : ℝ :=
  (q 0^2 + q 1^2 + r 0^2 + r 1^2 - q 2^2 - q 3^2 - r 2^2 - r 3^2) / 2

private def spinSingleton (q r : Vec) : ℝ := q 0*r 0 + q 1*r 1 + q 2*r 2 + q 3*r 3

private def spinCrossed (q r : Vec) : ℝ := q 0*q 1 + r 0*r 1 - q 2*q 3 - r 2*r 3

private def spinAuxiliary (q r : Vec) : ℝ := -(q 0*r 1 + q 1*r 0 + q 2*r 3 + q 3*r 2)

private theorem spinObstruction_nonpos_of_principal_zero (q r : Vec)
    (hn : squaredNorm q = squaredNorm r) (ha : spinPrincipal q r = 0) : spinObstruction q r ≤ 0 := by
  let x : Vec := ![|q 0|, |q 2|, |q 1|, |q 3|]
  let y : Vec := ![|r 0|, |r 2|, |r 1|, |r 3|]
  have hxy : (∑ i, (x i)^2) = ∑ i, (y i)^2 := by
    simp [x, y, Fin.sum_univ_four]
    unfold squaredNorm at hn
    linarith only [hn]
  have h := SpectralOrbit.quaternion_scalar_bound x y (fun i => by fin_cases i <;> simp [x])
    (fun i => by fin_cases i <;> simp [y]) hxy
  have hzero : x 0 ^ 2 - y 1 ^ 2 + (x 2 ^ 2 - y 3 ^ 2) = 0 := by
    simp [x, y]
    unfold squaredNorm at hn
    unfold spinPrincipal at ha
    linarith only [hn, ha]
  have hq : coordinateProduct q ≤ coordinateProduct x := by
    have hb := le_abs_self (coordinateProduct q)
    simp only [coordinateProduct, abs_mul] at hb
    simp [coordinateProduct, x]
    linarith only [hb]
  have hr : coordinateProduct r ≤ coordinateProduct y := by
    have hb := le_abs_self (coordinateProduct r)
    simp only [coordinateProduct, abs_mul] at hb
    simp [coordinateProduct, y]
    linarith only [hb]
  have hpair : (∑ i, (x i)^2 * (y i)^2) = ∑ i, (q i)^2 * (r i)^2 := by
    simp [x, y, Fin.sum_univ_four]
    ring
  change spinObstruction x y ≤ _ at h
  rw [hzero, zero_mul, abs_zero] at h
  unfold spinObstruction at h ⊢
  rw [hpair] at h
  linarith only [h, hq, hr]

private abbrev Triple := Fin 3 → ℝ

private def lorentz (x y : Triple) : ℝ := x 0*y 0 - x 1*y 1 - x 2*y 2

private def nullTriple (x y : ℝ) : Triple := ![x^2+y^2, 2*x*y, x^2-y^2]

private theorem nullTriple_time_nonneg (x y : ℝ) : 0 ≤ nullTriple x y 0 := by
  change 0 ≤ x^2 + y^2
  positivity

private theorem nullTriple_null (x y : ℝ) : lorentz (nullTriple x y) (nullTriple x y) = 0 := by
  simp [lorentz, nullTriple]
  ring

private theorem lorentz_nonneg {x y : Triple} (hx : 0 ≤ x 0) (hy : 0 ≤ y 0)
    (hx' : 0 ≤ lorentz x x) (hy' : 0 ≤ lorentz y y) : 0 ≤ lorentz x y := by
  have hxs : x 1^2 + x 2^2 ≤ x 0^2 := by
    unfold lorentz at hx'
    nlinarith only [hx']
  have hys : y 1^2 + y 2^2 ≤ y 0^2 := by
    unfold lorentz at hy'
    nlinarith only [hy']
  have hbound : (x 1*y 1 + x 2*y 2)^2 ≤ (x 0*y 0)^2 := by
    have h := mul_le_mul hxs hys (by positivity : 0 ≤ y 1^2+y 2^2) (sq_nonneg (x 0))
    nlinarith only [h, sq_nonneg (x 1*y 2-x 2*y 1)]
  have hle := le_of_sq_le_sq hbound (mul_nonneg hx hy)
  unfold lorentz
  linarith only [hle]

private def bell (q r : Vec) : Fin 4 → Triple :=
  ![nullTriple (-q 0+q 1) (r 1-r 0), nullTriple (-q 0-q 1) (r 1+r 0),
    nullTriple (r 3+r 2) (q 2+q 3), nullTriple (r 3-r 2) (q 2-q 3)]

private def walsh (a b c d : ℝ) (v : Fin 4 → Triple) : Triple :=
  (1/4 : ℝ) • (a • v 0 + b • v 1 + c • v 2 + d • v 3)

private abbrev walshZero := walsh 1 1 1 1

private abbrev walshFirst := walsh 1 (-1) 1 (-1)

private abbrev walshSecond := walsh 1 1 (-1) (-1)

private abbrev walshBoth := walsh 1 (-1) (-1) 1

private theorem walsh_bounds (v : Fin 4 → Triple) (hf : ∀ i, 0 ≤ v i 0)
    (hn : ∀ i, lorentz (v i) (v i) = 0) (hpos : 0 < lorentz (walshBoth v) (walshBoth v)) :
    let D := lorentz (walshBoth v) (walshBoth v)
    D ≤ |lorentz (walshZero v) (walshBoth v)| ∧
      lorentz (walshSecond v) (walshSecond v) + D ≤ 0 ∧
      lorentz (walshZero v) (walshBoth v) = -lorentz (walshSecond v) (walshFirst v) := by
  dsimp only
  let M := walshBoth v
  let D := lorentz M M
  have hpos' : 0 < D := hpos
  have hflip : lorentz (-M) (-M) = D := by simp [lorentz, D]
  refine ⟨?_, ?_, ?_⟩
  · change D ≤ |lorentz (walshZero v) M|
    by_cases hM : 0 ≤ M 0
    · have hdiff : lorentz (walshZero v) M - D = (lorentz (v 1) M + lorentz (v 2) M)/2 := by
        simp only [lorentz, M, D, walsh, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      have hpair (i : Fin 4) := lorentz_nonneg (hf i) hM (hn i).ge hpos'.le
      exact (show D ≤ lorentz (walshZero v) M by linarith only [hdiff, hpair 1, hpair 2]).trans
        (le_abs_self _)
    · have hM' : 0 ≤ (-M) 0 := neg_nonneg.mpr (le_of_not_ge hM)
      have hdiff : -lorentz (walshZero v) M - D = (lorentz (v 0) (-M) + lorentz (v 3) (-M))/2 := by
        simp only [lorentz, M, D, walsh, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
        ring
      have hpair (i : Fin 4) := lorentz_nonneg (hf i) hM' (hn i).ge (hflip.ge.trans' hpos'.le)
      exact (show D ≤ -lorentz (walshZero v) M by linarith only [hdiff, hpair 0, hpair 3]).trans
        (neg_le_abs _)
  · have hid : lorentz (walshSecond v) (walshSecond v) + D =
        (lorentz (v 0) (v 0) + lorentz (v 1) (v 1) + lorentz (v 2) (v 2) + lorentz (v 3) (v 3) -
          2*lorentz (v 0) (v 2) - 2*lorentz (v 1) (v 3))/8 := by
      simp only [lorentz, M, D, walsh, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    have h₁ := lorentz_nonneg (hf 0) (hf 2) (hn 0).ge (hn 2).ge
    have h₂ := lorentz_nonneg (hf 1) (hf 3) (hn 1).ge (hn 3).ge
    change lorentz (walshSecond v) (walshSecond v) + D ≤ 0
    rw [hid, hn 0, hn 1, hn 2, hn 3]
    linarith only [h₁, h₂]
  · have hid : lorentz (walshZero v) M + lorentz (walshSecond v) (walshFirst v) =
        (lorentz (v 0) (v 0) - lorentz (v 1) (v 1) - lorentz (v 2) (v 2) + lorentz (v 3) (v 3))/8 := by
      simp only [lorentz, M, walsh, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hn 0, hn 1, hn 2, hn 3] at hid
    exact eq_neg_of_add_eq_zero_left (by simpa using hid)

private theorem bell_second (q r : Vec) : walshSecond (bell q r) =
    ![spinPrincipal q r, spinAuxiliary q r, (squaredNorm q - squaredNorm r)/2] := by
  funext i
  fin_cases i <;>
    simp [walsh, bell, nullTriple, spinPrincipal, spinAuxiliary, squaredNorm, smul_eq_mul] <;> ring

private theorem bell_first_time (q r : Vec) : walshFirst (bell q r) 0 = -spinCrossed q r := by
  simp [walsh, bell, nullTriple, spinCrossed, smul_eq_mul]
  ring

private theorem bell_first_space (q r : Vec) : walshFirst (bell q r) 1 = spinSingleton q r := by
  simp [walsh, bell, nullTriple, spinSingleton, smul_eq_mul]
  ring

private def discriminant (q r : Vec) : ℝ := 2*spinObstruction q r + (spinSingleton q r)^2

private theorem bell_both_square (q r : Vec) :
    lorentz (walshBoth (bell q r)) (walshBoth (bell q r)) = discriminant q r := by
  simp [lorentz, walsh, bell, nullTriple, discriminant, spinObstruction, spinSingleton,
    coordinateProduct, Fin.sum_univ_four, smul_eq_mul]
  ring

private def boost (k l : ℝ) (q r : Vec) : Vec :=
  ![k*q 0-l*r 1, k*q 1-l*r 0, k*q 2+l*r 3, k*q 3+l*r 2]

private theorem boost_norm (k l : ℝ) (q r : Vec) :
    squaredNorm (boost k l q r) - squaredNorm (boost k l r q) = (k^2-l^2)*(squaredNorm q-squaredNorm r) := by
  simp [boost, squaredNorm]
  ring

private theorem boost_principal (k l : ℝ) (q r : Vec) :
    spinPrincipal (boost k l q r) (boost k l r q) =
      (k^2+l^2)*spinPrincipal q r + 2*k*l*spinAuxiliary q r := by
  simp [boost, spinPrincipal, spinAuxiliary]
  ring

private theorem boost_singleton (k l : ℝ) (q r : Vec) :
    spinSingleton (boost k l q r) (boost k l r q) =
      (k^2+l^2)*spinSingleton q r - 2*k*l*spinCrossed q r := by
  simp [boost, spinSingleton, spinCrossed]
  ring

private theorem boost_discriminant (k l : ℝ) (q r : Vec) :
    discriminant (boost k l q r) (boost k l r q) = (k^2-l^2)^2*discriminant q r := by
  simp [discriminant, spinObstruction, spinSingleton, coordinateProduct, Fin.sum_univ_four, boost]
  ring

private theorem discriminant_estimate {h A B X D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hX : 0 ≤ X)
    (hh : A < h) (h₁ : D ≤ h*B + X) (h₂ : D*(h^2-A^2) ≤ (h*B + X)^2) :
    D ≤ B^2+2*A*B+2*X := by
  by_cases hJ : h*B+X ≤ B^2+2*A*B+2*X
  · exact h₁.trans hJ
  · have hJ' : X < B*(h-B-2*A) := by linarith only [lt_of_not_ge hJ]
    have hH : 0 < h-B-2*A := pos_of_mul_pos_right (hX.trans_lt hJ') hB
    have hab : 0 ≤ 2*h^2-A*B-2*A^2 := by
      have hBh : B ≤ h := by linarith only [hH, hA]
      have hAh : 2*A ≤ h := by linarith only [hH, hB]
      nlinarith only [mul_le_mul_of_nonneg_left hBh hA, mul_le_mul_of_nonneg_left hAh hA,
        mul_nonneg (hA.trans hh.le) (sub_nonneg.mpr hh.le)]
    have hx : 0 ≤ 2*h^2-2*A^2-2*B*h-X := by
      have hhB : 2*A ≤ h-B := by linarith only [hH]
      have h2h : A ≤ 2*h-B := by linarith only [hh, hH, hA]
      have hp := mul_le_mul h2h hhB (by positivity : 0 ≤ 2*A) (by linarith only [h2h, hA])
      nlinarith only [hp, hJ', mul_nonneg hA hB]
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr ((sq_lt_sq₀ hA (hA.trans hh.le)).2 hh))).mp
    have hprod : (h*B+X)^2 ≤ (B^2+2*A*B+2*X)*(h^2-A^2) := by
      nlinarith only [mul_nonneg (mul_nonneg hA hB) hab, mul_nonneg hX hx]
    exact h₂.trans hprod

private theorem spin_dcf (q r : Vec) (hn : squaredNorm q = squaredNorm r) :
    spinObstruction q r ≤ |spinPrincipal q r| * (|spinSingleton q r| + |spinCrossed q r|) := by
  let A := spinPrincipal q r
  let B := spinSingleton q r
  let F := spinCrossed q r
  let U := spinAuxiliary q r
  let D := discriminant q r
  have hd : D = 2*spinObstruction q r+B^2 := rfl
  change spinObstruction q r ≤ |A| * (|B| + |F|)
  by_cases hτ : spinObstruction q r ≤ 0
  · exact hτ.trans (by positivity)
  have hD : 0 < D := by linarith only [hd, sq_nonneg B, lt_of_not_ge hτ]
  have hb := bell_both_square q r
  have hnn (i : Fin 4) : 0 ≤ bell q r i 0 := by fin_cases i <;> exact nullTriple_time_nonneg _ _
  have hnz (i : Fin 4) : lorentz (bell q r i) (bell q r i) = 0 := by
    fin_cases i <;> exact nullTriple_null _ _
  obtain ⟨hmain, heta, hpair⟩ := walsh_bounds (bell q r) hnn hnz (hb ▸ hD)
  have h2 : walshSecond (bell q r) = ![A, U, 0] := by rw [bell_second, hn, sub_self, zero_div]
  rw [hb, h2] at heta
  have hD' : A^2-U^2+D ≤ 0 := by simpa [lorentz, pow_two] using heta
  have hsp : 0 < U^2-A^2 := by linarith only [hD', hD]
  have hAU : |A| < |U| := by
    apply (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    simpa only [sq_abs] using (sub_pos.mp hsp)
  rw [h2] at hpair
  have he : lorentz (walshZero (bell q r)) (walshBoth (bell q r)) = A*F + U*B := by
    rw [hpair]
    simp [lorentz, bell_first_time, bell_first_space, A, B, F, U]
    ring
  have hfirst : D ≤ |U| * |B| + |A| * |F| := by
    rw [hb, he] at hmain
    exact hmain.trans (by simpa [abs_mul, add_comm] using abs_add_le (A*F) (U*B))
  let s := if 0 ≤ U then Real.sqrt (U^2-A^2) else -(Real.sqrt (U^2-A^2))
  let k := U+s
  let l := -A
  have hs : s^2 = U^2-A^2 := by
    dsimp only [s]
    split <;> simp [Real.sq_sqrt hsp.le]
  have hk : k ≠ 0 := by
    have ht := Real.sqrt_pos.2 hsp
    dsimp only [k, s]
    split <;> rename_i hu <;> linarith only [ht, hu]
  have hsumSq : k^2+l^2 = 2*U*k := by
    dsimp only [k, l]
    linear_combination hs
  have hdiffSq : k^2-l^2 = 2*s*k := by
    dsimp only [k, l]
    linear_combination -hs
  let q' := boost k l q r
  let r' := boost k l r q
  have hn' : squaredNorm q' = squaredNorm r' := by
    apply sub_eq_zero.mp
    rw [boost_norm, hn, sub_self, mul_zero]
  have ha' : spinPrincipal q' r' = 0 := by
    rw [boost_principal, hsumSq]
    change (2*U*k)*A+2*k*(-A)*U = 0
    ring
  have hb' : spinSingleton q' r' = 2*k*(U*B+A*F) := by
    rw [boost_singleton, hsumSq]
    change (2*U*k)*B-2*k*(-A)*F = _
    ring
  have ht' := spinObstruction_nonpos_of_principal_zero q' r' hn' ha'
  have hsecond : D*(U^2-A^2) ≤ (U*B+A*F)^2 := by
    have htop : discriminant q' r' ≤ (spinSingleton q' r')^2 := by
      unfold discriminant
      linarith only [ht']
    rw [boost_discriminant, hdiffSq, hb'] at htop
    change (2*s*k)^2*D ≤ (2*k*(U*B+A*F))^2 at htop
    rw [show (2*s*k)^2 = (2*k)^2*s^2 by ring, hs] at htop
    apply (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hk))).mp
    nlinarith only [htop]
  have htri : |U*B+A*F| ≤ |U| * |B| + |A| * |F| := by
    simpa only [abs_mul] using abs_add_le (U*B) (A*F)
  have htriSq : (U*B+A*F)^2 ≤ (|U| * |B| + |A| * |F|)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 htri
  have hbounded := discriminant_estimate (abs_nonneg A) (abs_nonneg B)
    (mul_nonneg (abs_nonneg A) (abs_nonneg F)) hAU hfirst
    (by simpa only [sq_abs] using hsecond.trans htriSq)
  rw [sq_abs] at hbounded
  linarith only [hd, hbounded]

def canonicalObstruction (w : Perm → ℝ) : ℝ := -expectation w exceptional / 2

theorem canonicalObstruction_eq_blocks (w : Perm → ℝ) :
    canonicalObstruction w =
      -((∑ i : Fin 4, blockMass w {i} {i}) + blockMass w {0,1} {0,2} +
        blockMass w {0,1} {1,3} - blockMass w {0,2} {0,1} - blockMass w {0,2} {2,3}) / 4 := by
  let b := BlockGapCoordinates.blockIndicator
  have h : (2 : ℝ) • exceptional =
      (∑ i : Fin 4, b {i} {i}) + b {0,1} {0,2} + b {0,1} {1,3} - b {0,2} {0,1} - b {0,2} {2,3} := by
    funext p
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_apply,
      exceptional, b, BlockGapCoordinates.blockIndicator]
    exact_mod_cast BlockGapCoordinates.exceptionalInt_eq_blocks p
  have he := congrArg (expectation w) h
  simp only [b, map_smul, map_sum, map_add, map_sub, smul_eq_mul,
    BlockGapCoordinates.expectation_blockIndicator] at he
  unfold canonicalObstruction
  linarith only [he]

private def minor (O : Mat) (i j a b : Fin 4) : ℝ := O i a * O j b - O i b * O j a

private theorem realPairMass (O : Orthogonal4) (i j a b : Fin 4) (hij : i ≠ j) (hab : a ≠ b) :
    blockMass (weight (complexOrthogonal O)) {i,j} {a,b} = (minor O.val i j a b)^2 := by
  have h := pairMarginal_eq_normSq (complexOrthogonal O) i j a b hij hab
  change _ = Complex.normSq ((O.val i a : ℂ) * (O.val j b : ℂ) - (O.val i b : ℂ) * (O.val j a : ℂ)) at h
  simpa only [blockMass, Finset.image_insert, Finset.image_singleton, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.normSq_ofReal, minor, pow_two] using h

private theorem realSingletonMass (O : Orthogonal4) (i a : Fin 4) :
    blockMass (weight (complexOrthogonal O)) {i} {a} = (O.val i a)^2 := by
  simp only [blockMass, Finset.image_singleton, Finset.singleton_inj]
  change rowMarginal (complexOrthogonal O) i a = _
  rw [rowMarginal_eq_normSq]
  change Complex.normSq (O.val i a : ℂ) = _
  simp only [Complex.normSq_ofReal, pow_two]

private def spinEntries (q r : Quat) : Mat :=
  let a := q.re
  let b := q.imI
  let c := q.imJ
  let d := q.imK
  let t := r.re
  let u := r.imI
  let v := r.imJ
  let w := r.imK
  ![![a*t+b*u+c*v+d*w, a*u-b*t-c*w+d*v, a*v+b*w-c*t-d*u, a*w-b*v+c*u-d*t],
    ![-a*u+b*t-c*w+d*v, a*t+b*u-c*v-d*w, -a*w+b*v+c*u-d*t, a*v+b*w+c*t+d*u],
    ![-a*v+b*w+c*t-d*u, a*w+b*v+c*u+d*t, a*t-b*u+c*v-d*w, -a*u-b*t+c*w+d*v],
    ![-a*w-b*v+c*u+d*t, -a*v+b*w-c*t+d*u, a*u+b*t+c*w+d*v, a*t-b*u-c*v+d*w]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 24000000 in
private theorem spin_eq_entries (q r : Quat) : spin q r false = spinEntries q r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [spin, QuaternionCover.twist, Bool.false_eq_true, if_false, coords, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;>
    simp (disch := decide) [QuaternionCover.basisVec, QuaternionCover.ofCoords, spinEntries,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> ring

private theorem squaredNorm_coords (q : Quat) : squaredNorm (coords q) = Quaternion.normSq q := by
  simp [squaredNorm, coords, Quaternion.normSq_def', pow_two]

private def crossSquares (O : Mat) : ℝ :=
  (minor O 0 1 0 2)^2 + (minor O 0 1 1 3)^2 -
    (minor O 0 2 0 1)^2 - (minor O 0 2 2 3)^2

private theorem spin_diag_sq (q r : Quat) : (∑ i, (spin q r false i i)^2) =
    4 * ∑ i, (coords q i)^2 * (coords r i)^2 := by
  simp [spin_eq_entries, spinEntries, coords, Fin.sum_univ_four]
  ring

set_option maxHeartbeats 22000000 in
private theorem spin_cross_sq (q r : Quat) : crossSquares (spin q r false) =
    -8 * ((Quaternion.normSq q)^2 * coordinateProduct (coords r) +
      (Quaternion.normSq r)^2 * coordinateProduct (coords q)) := by
  simp [spin_eq_entries, crossSquares, minor, spinEntries, coords, coordinateProduct, Quaternion.normSq_def']
  ring

private theorem spin_principal_eq (q r : Quat) (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1) :
    minor (spin q r false) 0 1 0 1 = spinPrincipal (coords q) (coords r) := by
  have h : minor (spin q r false) 0 1 0 1 =
      (q.re^2+q.imI^2)*Quaternion.normSq r+(r.re^2+r.imI^2)*Quaternion.normSq q-
        Quaternion.normSq q*Quaternion.normSq r := by
    simp [spin_eq_entries, spinEntries, minor, Quaternion.normSq_def']
    ring
  rw [h, hq, hr]
  rw [← squaredNorm_coords] at hq hr
  simp [spinPrincipal, coords]
  change q.re^2+q.imI^2+q.imJ^2+q.imK^2 = 1 at hq
  change r.re^2+r.imI^2+r.imJ^2+r.imK^2 = 1 at hr
  linarith only [hq, hr]

private theorem spin_crossed_eq (q r : Quat) (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1) :
    minor (spin q r false) 0 2 0 3 = -spinCrossed (coords q) (coords r) := by
  have h : minor (spin q r false) 0 2 0 3 =
      (-q.re*q.imI+q.imJ*q.imK)*Quaternion.normSq r +
      (-r.re*r.imI+r.imJ*r.imK)*Quaternion.normSq q := by
    simp [spin_eq_entries, spinEntries, minor, Quaternion.normSq_def']
    ring
  rw [h, hq, hr]
  simp [spinCrossed, coords]
  ring

private theorem spin_singleton_eq (q r : Quat) : spin q r false 0 0 = spinSingleton (coords q) (coords r) := by
  simp [spin_eq_entries, spinEntries, spinSingleton, coords]

private theorem exists_proper_spin_law (O : Orthogonal4) :
    ∃ (q r : Quat) (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1),
      weight (complexOrthogonal O) = weight (complexOrthogonal (orthogonalSpin q r false hq hr)) := by
  obtain ⟨q, r, b, hq, hr, hO⟩ := QuaternionCover.exists_spin_of_orthogonal O
  let V := complexOrthogonal (orthogonalSpin q r false hq hr)
  let d : Fin 4 → ℝ := if b then ![1,-1,-1,-1] else 1
  have hd (j : Fin 4) : Complex.normSq (d j : ℂ) = 1 := by
    cases b <;> fin_cases j <;> norm_num [d, Complex.normSq_ofReal]
  have hx : O.val = spin q r false * Matrix.diagonal d := by
    rw [hO]
    cases b
    · simp [d]
    · simpa [d] using QuaternionCover.spin_conj_eq_mul_diagonal q r
  have he (i j : Fin 4) : (complexOrthogonal O).val i j = 1 * V.val i j * (d j : ℂ) := by
    change (O.val i j : ℂ) = 1 * ((spin q r false i j : ℝ) : ℂ) * (d j : ℂ)
    rw [hx, Matrix.mul_diagonal]
    simp
  refine ⟨q, r, hq, hr, funext fun σ => ?_⟩
  exact weight_eq_of_phase_gauge V (complexOrthogonal O) (fun _ => 1) (fun j => (d j : ℂ))
    (fun _ => Complex.normSq_one) hd he σ

private theorem canonicalObstruction_spin (q r : Quat) (hq : Quaternion.normSq q = 1)
    (hr : Quaternion.normSq r = 1) :
    canonicalObstruction (weight (complexOrthogonal (orthogonalSpin q r false hq hr))) =
      spinObstruction (coords q) (coords r) := by
  let P := orthogonalSpin q r false hq hr
  change canonicalObstruction (weight (complexOrthogonal P)) = _
  rw [canonicalObstruction_eq_blocks]
  simp (disch := decide) only [realPairMass, realSingletonMass]
  change -((∑ i, (spin q r false i i)^2) + (minor (spin q r false) 0 1 0 2)^2 +
    (minor (spin q r false) 0 1 1 3)^2 - (minor (spin q r false) 0 2 0 1)^2 -
    (minor (spin q r false) 0 2 2 3)^2)/4 = _
  rw [show (∑ i, (spin q r false i i)^2) + (minor (spin q r false) 0 1 0 2)^2 +
      (minor (spin q r false) 0 1 1 3)^2 - (minor (spin q r false) 0 2 0 1)^2 -
      (minor (spin q r false) 0 2 2 3)^2 =
      (∑ i, (spin q r false i i)^2) + crossSquares (spin q r false) by unfold crossSquares; ring,
    spin_diag_sq, spin_cross_sq, hq, hr]
  unfold spinObstruction
  ring

theorem orthogonal_dcf (O : Orthogonal4) :
    let w := weight (complexOrthogonal O)
    canonicalObstruction w ≤ Real.sqrt (ordinaryCost w 0) *
      (Real.sqrt (ordinaryCost w 3) + Real.sqrt (ordinaryCost w 9)) := by
  dsimp only
  obtain ⟨q, r, hq, hr, hweight⟩ := exists_proper_spin_law O
  rw [hweight, canonicalObstruction_spin]
  let P := orthogonalSpin q r false hq hr
  change spinObstruction (coords q) (coords r) ≤
    Real.sqrt (blockMass (weight (complexOrthogonal P)) {0,1} {0,1}) *
      (Real.sqrt (blockMass (weight (complexOrthogonal P)) {0} {0}) +
        Real.sqrt (blockMass (weight (complexOrthogonal P)) {0,2} {0,3}))
  rw [realPairMass P 0 1 0 1 (by decide) (by decide), realSingletonMass,
    realPairMass P 0 2 0 3 (by decide) (by decide)]
  change _ ≤ Real.sqrt ((minor (spin q r false) 0 1 0 1)^2) *
    (Real.sqrt ((spin q r false 0 0)^2) + Real.sqrt ((minor (spin q r false) 0 2 0 3)^2))
  rw [spin_principal_eq q r hq hr, spin_singleton_eq, spin_crossed_eq q r hq hr]
  simp only [Real.sqrt_sq_eq_abs, abs_neg]
  exact spin_dcf (coords q) (coords r) (by rw [squaredNorm_coords, squaredNorm_coords, hq, hr])

theorem canonicalObstruction_mix (w v z : Perm → ℝ) (a : ℝ)
    (hm : ∀ I J, blockMass w I J = a * blockMass v I J + (1-a) * blockMass z I J) :
    canonicalObstruction w = a * canonicalObstruction v + (1-a) * canonicalObstruction z := by
  simp only [canonicalObstruction_eq_blocks, hm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem sqrt_mul_mix (a b x y u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    a * (Real.sqrt x * Real.sqrt y) + b * (Real.sqrt u * Real.sqrt v) ≤
      Real.sqrt (a*x+b*u) * Real.sqrt (a*y+b*v) := by
  have hp : 0 ≤ a*x+b*u := by positivity
  have hq : 0 ≤ a*y+b*v := by positivity
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hq]
  let X := Real.sqrt x
  let Y := Real.sqrt y
  let U := Real.sqrt u
  let V := Real.sqrt v
  change (a*(X*Y)+b*(U*V))^2 ≤ (a*x+b*u)*(a*y+b*v)
  rw [← Real.sq_sqrt hx, ← Real.sq_sqrt hy, ← Real.sq_sqrt hu, ← Real.sq_sqrt hv]
  exact (by nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (X*V-U*Y))])

theorem unitary_dcf (U : Unitary4) :
    let w := weight U
    canonicalObstruction w ≤ Real.sqrt (ordinaryCost w 0) *
      (Real.sqrt (ordinaryCost w 3) + Real.sqrt (ordinaryCost w 9)) := by
  dsimp only
  obtain ⟨P, Q, a, ha, hm⟩ := exists_two_real_block_laws (n := Fin 4) (by decide) U
  let v := weight (complexOrthogonal P)
  let z := weight (complexOrthogonal Q)
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ha.2
  have hroot (i : Fin 13) :
      a * (Real.sqrt (ordinaryCost v 0) * Real.sqrt (ordinaryCost v i)) +
      (1-a) * (Real.sqrt (ordinaryCost z 0) * Real.sqrt (ordinaryCost z i)) ≤
      Real.sqrt (ordinaryCost (weight U) 0) * Real.sqrt (ordinaryCost (weight U) i) := by
    have hm' (j : Fin 13) : ordinaryCost (weight U) j = a * ordinaryCost v j + (1-a) * ordinaryCost z j :=
      hm _ _
    rw [hm' 0, hm' i]
    exact sqrt_mul_mix a (1-a) _ _ _ _ ha.1 hb
      (BlockGapCoordinates.ordinaryCost_nonneg (complexOrthogonal P) 0)
      (BlockGapCoordinates.ordinaryCost_nonneg (complexOrthogonal P) i)
      (BlockGapCoordinates.ordinaryCost_nonneg (complexOrthogonal Q) 0)
      (BlockGapCoordinates.ordinaryCost_nonneg (complexOrthogonal Q) i)
  have hv := mul_le_mul_of_nonneg_left (orthogonal_dcf P) ha.1
  have hz := mul_le_mul_of_nonneg_left (orthogonal_dcf Q) hb
  rw [canonicalObstruction_mix (weight U) v z a hm]
  change a*canonicalObstruction v+(1-a)*canonicalObstruction z ≤ _
  nlinarith only [hv, hz, hroot 3, hroot 9]

theorem unitary_dcf_reciprocal (U : Unitary4) (a y f : ℝ) (ha : 0 ≤ a) (hy : 0 < y) (hf : 0 < f)
    (hcost : a*ordinaryCost (weight U) 0 + y*ordinaryCost (weight U) 3 + f*ordinaryCost (weight U) 9 <
      2*canonicalObstruction (weight U)) : a < 1/y+1/f := by
  have h0 := BlockGapCoordinates.ordinaryCost_nonneg U 0
  have h3 := BlockGapCoordinates.ordinaryCost_nonneg U 3
  have h9 := BlockGapCoordinates.ordinaryCost_nonneg U 9
  have hτ : 0 < canonicalObstruction (weight U) := by
    linarith only [hcost, mul_nonneg ha h0, mul_nonneg hy.le h3, mul_nonneg hf.le h9]
  have hroot := unitary_dcf U
  dsimp only at hroot
  have hA : 0 < Real.sqrt (ordinaryCost (weight U) 0) := by
    by_contra! hA
    have hz := le_antisymm hA (Real.sqrt_nonneg _)
    rw [hz, zero_mul] at hroot
    exact (not_lt_of_ge hroot) hτ
  exact SpectralOrbit.reciprocal_mixed_budget hτ hA (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    ha hy hf hroot (by simpa only [Real.sq_sqrt h0, Real.sq_sqrt h3, Real.sq_sqrt h9] using hcost)

private theorem blockMass_relabel (U : Unitary4) (row col : Perm) (I J : Finset (Fin 4)) :
    blockMass (weight (BlockGapRelabel.relabelUnitary row col U)) I J =
      blockMass (weight U) (I.image row) (J.image col) := by
  let e := BlockGapRelabel.relabelPerm row col
  have himage (σ : Perm) : (I.image row).image (e σ) = (I.image σ).image col := by
    rw [Finset.image_image, Finset.image_image]
    congr 1
    funext i
    simp [e, BlockGapRelabel.relabelPerm]
  have htest (σ : Perm) : (I.image row).image (e σ) = J.image col ↔ I.image σ = J := by
    rw [himage]
    exact (Finset.image_injective col.injective).eq_iff
  unfold blockMass
  rw [← Equiv.sum_comp e (fun σ => if (I.image row).image σ = J.image col then weight U σ else 0)]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [htest, BlockGapRelabel.weight_relabel]
  rfl

private def exchange : Perm := Equiv.swap (1 : Fin 4) 2

private theorem canonicalObstruction_eq_swapped (U : Unitary4) : canonicalObstruction (weight U) =
    SpectralOrbit.obstruction (weight (BlockGapRelabel.relabelUnitary exchange exchange U)) := by
  let V := BlockGapRelabel.relabelUnitary exchange exchange U
  let f : Fin 24 → ℝ := fun p => (SpectralOrbit.exceptional (RelaxedOrders.permutation p) : ℝ)
  let e := BlockGapRelabel.relabelIndex exchange exchange
  have he (p : Fin 24) : RelaxedOrders.permutation (e p) =
      exchange * RelaxedOrders.permutation p * exchange := by
    rw [show e = BlockGapRelabel.relabelIndex exchange exchange from rfl, BlockGapRelabel.permutation_relabelIndex]
    change exchange * RelaxedOrders.permutation p * exchange⁻¹ = _
    simp only [exchange, Equiv.swap_inv]
  have hf : f = exceptional ∘ e := by
    funext p
    have h := BlockGapCoordinates.exceptionalInt_eq_conjugate (e p)
    rw [he] at h
    have hswap : Equiv.swap (1 : Fin 4) 2 *
        (exchange * RelaxedOrders.permutation p * exchange) * Equiv.swap (1 : Fin 4) 2 =
      RelaxedOrders.permutation p := by
      ext j
      simp [exchange, Equiv.Perm.mul_apply]
    rw [hswap] at h
    change (SpectralOrbit.exceptional (RelaxedOrders.permutation p) : ℝ) =
      (BlockGapCoordinates.exceptionalInt (e p) : ℝ)
    exact_mod_cast h.symm
  have hs : expectation (weight V) f =
      ∑ σ : Perm, (SpectralOrbit.exceptional σ : ℝ) * weight V σ :=
    Equiv.sum_comp BlockGapRelabel.permutationEquiv
      (fun σ => (SpectralOrbit.exceptional σ : ℝ) * weight V σ)
  change canonicalObstruction (weight U) = SpectralOrbit.obstruction (weight V)
  rw [canonicalObstruction, SpectralOrbit.obstruction_eq_exceptional, ← hs, hf]
  rw [show V = BlockGapRelabel.relabelUnitary exchange exchange U from rfl,
    show e = BlockGapRelabel.relabelIndex exchange exchange from rfl, BlockGapRelabel.expectation_relabel]

theorem unitary_principal_product (U : Unitary4) (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hτ : 0 ≤ canonicalObstruction (weight U)) :
    canonicalObstruction (weight U)^2 ≤ SpectralOrbit.principal (weight U) i *
      SpectralOrbit.principal (weight U) j := by
  let V := BlockGapRelabel.relabelUnitary exchange exchange U
  have hzero : exchange 0 = 0 := by decide
  have hne (k : Fin 4) (hk : k ≠ 0) : exchange k ≠ 0 :=
    fun h => hk (exchange.injective (h.trans hzero.symm))
  have hdist : exchange i ≠ exchange j := fun h => hij (exchange.injective h)
  have hinv (k : Fin 4) : exchange (exchange k) = k := by simp [exchange]
  have hprincipal (k : Fin 4) : SpectralOrbit.principal (weight V) (exchange k) =
      SpectralOrbit.principal (weight U) k := by
    change blockMass (weight V) {0, exchange k} {0, exchange k} = _
    rw [show V = BlockGapRelabel.relabelUnitary exchange exchange U from rfl, blockMass_relabel]
    simp only [SpectralOrbit.principal, Finset.image_insert, Finset.image_singleton, hzero, hinv]
  have h := SpectralOrbit.obstruction_le_principal_of_indices V (exchange i) (exchange j)
    (hne i hi) (hne j hj) hdist
  rw [hprincipal i, hprincipal j, ← canonicalObstruction_eq_swapped U] at h
  have hp := mul_nonneg (SpectralOrbit.principal_nonnegative U i hi) (SpectralOrbit.principal_nonnegative U j hj)
  exact ((sq_le_sq₀ hτ (Real.sqrt_nonneg _)).mpr h).trans_eq (Real.sq_sqrt hp)

private theorem spin_other_singleton_eq (q r : Quat) : spin q r false 1 1 =
    (coords q 0)*(coords r 0)+(coords q 1)*(coords r 1)-
      (coords q 2)*(coords r 2)-(coords q 3)*(coords r 3) := by
  simp [spin_eq_entries, spinEntries, coords]

private theorem spin_other_crossed_eq (q r : Quat) (hq : Quaternion.normSq q = 1)
    (hr : Quaternion.normSq r = 1) : minor (spin q r false) 0 2 1 2 =
    -((coords q 0)*(coords q 1)-(coords q 2)*(coords q 3)-
      ((coords r 0)*(coords r 1)-(coords r 2)*(coords r 3))) := by
  have h : minor (spin q r false) 0 2 1 2 =
      (-q.re*q.imI+q.imJ*q.imK)*Quaternion.normSq r +
      (r.re*r.imI-r.imJ*r.imK)*Quaternion.normSq q := by
    simp [spin_eq_entries, spinEntries, minor, Quaternion.normSq_def']
    ring
  rw [h, hq, hr]
  simp [coords]
  ring

theorem exists_orthogonal_spin_costs (O : Orthogonal4) :
    let w := weight (complexOrthogonal O)
    ∃ q r : Vec, (∑ i, (q i)^2) = 1 ∧ (∑ i, (r i)^2) = 1 ∧
      canonicalObstruction w = 2*(q 0*q 1*q 2*q 3+r 0*r 1*r 2*r 3) - ∑ i, (q i)^2*(r i)^2 ∧
      ordinaryCost w 0 = ((q 0)^2+(q 1)^2+(r 0)^2+(r 1)^2-1)^2 ∧
      ordinaryCost w 3 = (q 0*r 0+q 1*r 1+q 2*r 2+q 3*r 3)^2 ∧
      ordinaryCost w 4 = (q 0*r 0+q 1*r 1-q 2*r 2-q 3*r 3)^2 ∧
      ordinaryCost w 9 = (q 0*q 1+r 0*r 1-q 2*q 3-r 2*r 3)^2 ∧
      ordinaryCost w 10 = (q 0*q 1-q 2*q 3-(r 0*r 1-r 2*r 3))^2 := by
  dsimp only
  obtain ⟨q, r, hq, hr, hweight⟩ := exists_proper_spin_law O
  let P := orthogonalSpin q r false hq hr
  rw [show weight (complexOrthogonal O) = weight (complexOrthogonal P) from hweight]
  have hq' : (∑ i, (coords q i)^2) = 1 := by
    simpa [Fin.sum_univ_four, squaredNorm] using (squaredNorm_coords q).trans hq
  have hr' : (∑ i, (coords r i)^2) = 1 := by
    simpa [Fin.sum_univ_four, squaredNorm] using (squaredNorm_coords r).trans hr
  refine ⟨coords q, coords r, hq', hr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact canonicalObstruction_spin q r hq hr
  · change blockMass (weight (complexOrthogonal P)) {0,1} {0,1} = _
    rw [realPairMass P 0 1 0 1 (by decide) (by decide)]
    change (minor (spin q r false) 0 1 0 1)^2 = _
    rw [spin_principal_eq q r hq hr]
    congr 1
    rw [Fin.sum_univ_four] at hq' hr'
    unfold spinPrincipal
    linarith only [hq', hr']
  · change blockMass (weight (complexOrthogonal P)) {0} {0} = _
    rw [realSingletonMass]
    change (spin q r false 0 0)^2 = _
    simp only [spin_singleton_eq, spinSingleton]
  · change blockMass (weight (complexOrthogonal P)) {1} {1} = _
    rw [realSingletonMass]
    change (spin q r false 1 1)^2 = _
    rw [spin_other_singleton_eq]
  · change blockMass (weight (complexOrthogonal P)) {0,2} {0,3} = _
    rw [realPairMass P 0 2 0 3 (by decide) (by decide)]
    change (minor (spin q r false) 0 2 0 3)^2 = _
    simp only [spin_crossed_eq q r hq hr, neg_sq, spinCrossed]
  · change blockMass (weight (complexOrthogonal P)) {0,2} {1,2} = _
    rw [realPairMass P 0 2 1 2 (by decide) (by decide)]
    change (minor (spin q r false) 0 2 1 2)^2 = _
    rw [spin_other_crossed_eq q r hq hr, neg_sq]

private theorem spin_cff_crossed_eq (q r : Quat) (hq : Quaternion.normSq q = 1)
    (hr : Quaternion.normSq r = 1) : minor (spin q r false) 0 3 0 1 =
    -((coords q 0)*(coords q 2)-(coords q 1)*(coords q 3)+
      (coords r 0)*(coords r 2)-(coords r 1)*(coords r 3)) := by
  have h : minor (spin q r false) 0 3 0 1 =
      (-q.re*q.imJ+q.imI*q.imK)*Quaternion.normSq r +
      (-r.re*r.imJ+r.imI*r.imK)*Quaternion.normSq q := by
    simp [spin_eq_entries, spinEntries, minor, Quaternion.normSq_def']
    ring
  rw [h, hq, hr]
  simp [coords]
  ring

theorem exists_orthogonal_cff_spin_costs (O : Orthogonal4) :
    let w := weight (complexOrthogonal O)
    ∃ q r : Vec, (∑ i, (q i)^2) = 1 ∧ (∑ i, (r i)^2) = 1 ∧
      canonicalObstruction w = 2*(q 0*q 1*q 2*q 3+r 0*r 1*r 2*r 3) - ∑ i, (q i)^2*(r i)^2 ∧
      ordinaryCost w 3 = (q 0*r 0+q 1*r 1+q 2*r 2+q 3*r 3)^2 ∧
      ordinaryCost w 9 = (q 0*q 1-q 2*q 3+r 0*r 1-r 2*r 3)^2 ∧
      ordinaryCost w 11 = (q 0*q 2-q 1*q 3+r 0*r 2-r 1*r 3)^2 := by
  dsimp only
  obtain ⟨q, r, hq, hr, hweight⟩ := exists_proper_spin_law O
  let P := orthogonalSpin q r false hq hr
  rw [show weight (complexOrthogonal O) = weight (complexOrthogonal P) from hweight]
  have hq' : (∑ i, (coords q i)^2) = 1 := by
    simpa [Fin.sum_univ_four, squaredNorm] using (squaredNorm_coords q).trans hq
  have hr' : (∑ i, (coords r i)^2) = 1 := by
    simpa [Fin.sum_univ_four, squaredNorm] using (squaredNorm_coords r).trans hr
  refine ⟨coords q, coords r, hq', hr', canonicalObstruction_spin q r hq hr, ?_, ?_, ?_⟩
  · change blockMass (weight (complexOrthogonal P)) {0} {0} = _
    rw [realSingletonMass]
    change (spin q r false 0 0)^2 = _
    simp only [spin_singleton_eq, spinSingleton]
  · change blockMass (weight (complexOrthogonal P)) {0,2} {0,3} = _
    rw [realPairMass P 0 2 0 3 (by decide) (by decide)]
    change (minor (spin q r false) 0 2 0 3)^2 = _
    rw [spin_crossed_eq q r hq hr, neg_sq]
    unfold spinCrossed
    ring
  · change blockMass (weight (complexOrthogonal P)) {0,3} {0,1} = _
    rw [realPairMass P 0 3 0 1 (by decide) (by decide)]
    change (minor (spin q r false) 0 3 0 1)^2 = _
    rw [spin_cff_crossed_eq q r hq hr, neg_sq]

end

end OMA.MDO4.CanonicalMatrixBudget

namespace OMA.MDO4.CanonicalCrossedBudget

open scoped BigOperators

open SpectralOrbit (Unitary4 Orthogonal4)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg)

open CanonicalMatrixBudget (canonicalObstruction exists_orthogonal_spin_costs)

private theorem ordered_root_product {m n p x y : ℝ} (hp : 0 ≤ p) (hpn : p ≤ n) (hnm : n ≤ m)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxm : m^2-p^2 ≤ x^2) (hyn : n^2-p^2 ≤ y^2) :
    (m+p)*(n-p) ≤ x*y := by
  apply le_of_sq_le_sq _ (mul_nonneg hx hy)
  have hprod : ((m+p)*(n-p))^2 ≤ (m^2-p^2)*(n^2-p^2) := by
    have h₁ : 0 ≤ (m+p)*(n-p) := mul_nonneg (add_nonneg ((hp.trans hpn).trans hnm) hp) (sub_nonneg.mpr hpn)
    have h₂ := mul_nonneg h₁ (mul_nonneg hp (sub_nonneg.mpr hnm))
    nlinarith only [h₂]
  have hxy : (m^2-p^2)*(n^2-p^2) ≤ (x*y)^2 := by
    simpa only [mul_pow] using mul_le_mul hxm hyn
      (sub_nonneg.mpr ((sq_le_sq₀ hp (hp.trans hpn)).mpr hpn)) (sq_nonneg x)
  exact hprod.trans hxy

private theorem root_product {m n p x y : ℝ} (hp : 0 ≤ p) (hpm : p ≤ m) (hpn : p ≤ n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxm : m^2-p^2 ≤ x^2) (hyn : n^2-p^2 ≤ y^2) :
    (max m n+p)*(min m n-p) ≤ x*y := by
  rcases le_total n m with h | h
  · simpa only [max_eq_left h, min_eq_right h] using ordered_root_product hp hpn h hx hy hxm hyn
  · simpa only [max_eq_right h, min_eq_left h, mul_comm y x] using
      ordered_root_product hp hpm h hy hx hyn hxm

private theorem abs_sq_sum (x y : ℝ) : x^2+y^2+|x^2-y^2| = 2*(max |x| |y|)^2 := by
  rcases le_total |x| |y| with h | h
  · have hs := (sq_le_sq₀ (abs_nonneg x) (abs_nonneg y)).mpr h
    rw [sq_abs, sq_abs] at hs
    rw [max_eq_right h, sq_abs, abs_of_nonpos (sub_nonpos.mpr hs)]
    ring
  · have hs := (sq_le_sq₀ (abs_nonneg y) (abs_nonneg x)).mpr h
    rw [sq_abs, sq_abs] at hs
    rw [max_eq_left h, sq_abs, abs_of_nonneg (sub_nonneg.mpr hs)]
    ring

private theorem abs_sum_times_abs_diff (x y : ℝ) : |x+y| * |x-y| = |x^2-y^2| := by
  rw [← abs_mul]
  congr 1
  ring

private theorem abs_sum_add_abs_diff (x y : ℝ) : |x+y| + |x-y| = 2*max |x| |y| := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  nlinarith only [sq_abs (x+y), sq_abs (x-y), abs_sum_times_abs_diff x y, abs_sq_sum x y]

private theorem pair_product_sign {a b t u : ℝ} (h₁ : t^2 ≤ a^2) (h₂ : u^2 ≤ b^2) :
    0 ≤ (a*b+t*u)*(a*b-t*u) := by
  nlinarith only [mul_le_mul h₁ h₂ (sq_nonneg u) (sq_nonneg a)]

private theorem spin_ccf (a b c d t u v w : ℝ)
    (hn : a^2+b^2+c^2+d^2 = t^2+u^2+v^2+w^2) :
    let Y := |a*t+b*u+(c*v+d*w)|
    let Z := |a*t+b*u-(c*v+d*w)|
    let F := |a*b+t*u-(c*d+v*w)|
    2*(2*(a*b*c*d+t*u*v*w)-(a^2*t^2+b^2*u^2+c^2*v^2+d^2*w^2)) ≤
      F^2+2*Y*Z+2*F*(Y+Z) := by
  let P := a*b+t*u
  let Q := c*d+v*w
  let D := a*b-t*u
  let E := c*d-v*w
  let S := a*t+b*u
  let T := c*v+d*w
  let p := max |S| |T|
  let F := |P-Q|
  let m := max |P| |Q|
  let n := min |P| |Q|
  have hp : 0 ≤ p := (abs_nonneg S).trans (le_max_left _ _)
  have hm : 0 ≤ m := (abs_nonneg P).trans (le_max_left _ _)
  have hn' : 0 ≤ n := le_min (abs_nonneg P) (abs_nonneg Q)
  have hnm : n ≤ m := (min_le_left _ _).trans (le_max_left _ _)
  have hdif : m-n ≤ F := by
    change max |P| |Q| - min |P| |Q| ≤ |P-Q|
    rw [max_sub_min_eq_abs']
    exact abs_abs_sub_abs_le_abs_sub _ _
  have hmain : P*Q-(D-E)^2/4 ≤ p*(p+F) := by
    by_cases hpq : 0 < P*Q
    · have hmn : m*n = P*Q := by
        have hm' : m*n = |P| * |Q| := by
          rcases le_total |P| |Q| with h | h
          · simp only [m, n, max_eq_right h, min_eq_left h, mul_comm |Q| |P|]
          · simp only [m, n, max_eq_left h, min_eq_right h]
        rw [hm', ← abs_mul, abs_of_pos hpq]
      by_cases hnp : n ≤ p
      · have hmul := mul_le_mul hnp (show n+(m-n) ≤ p+F by linarith only [hnp, hdif])
          (by linarith only [hm]) hp
        nlinarith only [hmul, hmn, sq_nonneg (D-E)]
      · have hpn : p < n := lt_of_not_ge hnp
        have hSP : |S| < |P| := ((le_max_left _ _).trans_lt hpn).trans_le (min_le_left _ _)
        have hTQ : |T| < |Q| := ((le_max_right _ _).trans_lt hpn).trans_le (min_le_right _ _)
        have hSPsq := (sq_lt_sq₀ (abs_nonneg S) (abs_nonneg P)).mpr hSP
        have hTQsq := (sq_lt_sq₀ (abs_nonneg T) (abs_nonneg Q)).mpr hTQ
        rw [sq_abs, sq_abs] at hSPsq hTQsq
        have h₁ : 0 < (a^2-u^2)*(b^2-t^2) := by
          dsimp only [S, P] at hSPsq
          nlinarith only [hSPsq]
        have h₂ : 0 < (c^2-w^2)*(d^2-v^2) := by
          dsimp only [T, Q] at hTQsq
          nlinarith only [hTQsq]
        have hsign : (P*D)*(Q*E) ≤ 0 := by
          rcases mul_pos_iff.mp h₁ with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
            rcases mul_pos_iff.mp h₂ with ⟨hc,hd⟩ | ⟨hc,hd⟩
          · exfalso
            linarith only [hn, ha, hb, hc, hd]
          · have hp' := pair_product_sign (sub_nonneg.mp ha.le) (sub_nonneg.mp hb.le)
            have hq' := pair_product_sign (sub_nonpos.mp hc.le) (sub_nonpos.mp hd.le)
            have hPD : 0 ≤ P*D := by dsimp only [P,D]; nlinarith only [hp']
            have hQE : Q*E ≤ 0 := by dsimp only [Q,E]; nlinarith only [hq']
            exact mul_nonpos_of_nonneg_of_nonpos hPD hQE
          · have hp' := pair_product_sign (sub_nonpos.mp ha.le) (sub_nonpos.mp hb.le)
            have hq' := pair_product_sign (sub_nonneg.mp hc.le) (sub_nonneg.mp hd.le)
            have hPD : P*D ≤ 0 := by dsimp only [P,D]; nlinarith only [hp']
            have hQE : 0 ≤ Q*E := by dsimp only [Q,E]; nlinarith only [hq']
            exact mul_nonpos_of_nonpos_of_nonneg hPD hQE
          · exfalso
            linarith only [hn, ha, hb, hc, hd]
        have hDE : D*E ≤ 0 := by
          by_contra! hh
          nlinarith only [hsign, mul_pos hpq hh]
        have hde : |D| * |E| ≤ (D-E)^2/4 := by
          rw [← abs_mul, abs_of_nonpos hDE]
          nlinarith only [sq_nonneg (D+E)]
        have hDs : |P|^2-p^2 ≤ |D|^2 := by
          rw [sq_abs, sq_abs]
          have hs := (sq_le_sq₀ (abs_nonneg S) hp).mpr (le_max_left |S| |T|)
          rw [sq_abs] at hs
          dsimp only [P,D,S] at hs ⊢
          nlinarith only [hs, sq_nonneg (a*t-b*u)]
        have hEs : |Q|^2-p^2 ≤ |E|^2 := by
          rw [sq_abs, sq_abs]
          have hs := (sq_le_sq₀ (abs_nonneg T) hp).mpr (le_max_right |S| |T|)
          rw [sq_abs] at hs
          dsimp only [Q,E,T] at hs ⊢
          nlinarith only [hs, sq_nonneg (c*v-d*w)]
        have hprod := (root_product hp (hpn.le.trans (min_le_left _ _)) (hpn.le.trans (min_le_right _ _))
          (abs_nonneg D) (abs_nonneg E) hDs hEs).trans hde
        change (m+p)*(n-p) ≤ _ at hprod
        nlinarith only [hprod, hmn, mul_le_mul_of_nonneg_left hdif hp]
    · have h := mul_nonneg hp (add_nonneg hp (abs_nonneg (P-Q)))
      nlinarith only [le_of_not_gt hpq, h, sq_nonneg (D-E)]
  change 2*(2*(a*b*c*d+t*u*v*w)-(a^2*t^2+b^2*u^2+c^2*v^2+d^2*w^2)) ≤
    F^2+2 * |S+T| * |S-T| + 2*F*(|S+T| + |S-T|)
  have hτ : 2*(2*(a*b*c*d+t*u*v*w)-(a^2*t^2+b^2*u^2+c^2*v^2+d^2*w^2)) =
      (P+Q)^2-(D-E)^2-2*(S^2+T^2) := by
    dsimp only [P,Q,D,E,S,T]
    ring
  have hF : F^2 = (P-Q)^2 := sq_abs (P-Q)
  rw [hτ, hF, abs_sum_add_abs_diff]
  have hprod := abs_sum_times_abs_diff S T
  have hadd := abs_sq_sum S T
  change S^2+T^2+|S^2-T^2| = 2*p^2 at hadd
  change _ ≤ (P-Q)^2 + 2 * |S+T| * |S-T| + 2*F*(2*p)
  nlinarith only [hmain, hprod, hadd]

theorem orthogonal_ccf (O : Orthogonal4) :
    let w := weight (complexOrthogonal O)
    let Y := Real.sqrt (ordinaryCost w 3)
    let Z := Real.sqrt (ordinaryCost w 4)
    let F := Real.sqrt (ordinaryCost w 9)
    2*canonicalObstruction w ≤ ordinaryCost w 9 + 2*Y*Z + 2*F*(Y+Z) := by
  dsimp only
  obtain ⟨q, r, hq, hr, hτ, _, hY, hZ, hF, _⟩ := exists_orthogonal_spin_costs O
  rw [hτ, hY, hZ, hF]
  simp only [Real.sqrt_sq_eq_abs, Fin.sum_univ_four] at hq hr ⊢
  have h := spin_ccf (q 0) (q 1) (q 2) (q 3) (r 0) (r 1) (r 2) (r 3) (hq.trans hr.symm)
  dsimp only at h
  rw [sq_abs] at h
  rw [show q 0*r 0+q 1*r 1+q 2*r 2+q 3*r 3 = q 0*r 0+q 1*r 1+(q 2*r 2+q 3*r 3) by ring,
    show q 0*r 0+q 1*r 1-q 2*r 2-q 3*r 3 = q 0*r 0+q 1*r 1-(q 2*r 2+q 3*r 3) by ring,
    show q 0*q 1+r 0*r 1-q 2*q 3-r 2*r 3 = q 0*q 1+r 0*r 1-(q 2*q 3+r 2*r 3) by ring]
  exact h

theorem unitary_three_block_bound (U : Unitary4) (i j k : Fin 13)
    (h : ∀ O : Orthogonal4,
      let w := weight (complexOrthogonal O)
      2*canonicalObstruction w ≤ ordinaryCost w i +
        2*Real.sqrt (ordinaryCost w i)*(Real.sqrt (ordinaryCost w j)+Real.sqrt (ordinaryCost w k)) +
        2*Real.sqrt (ordinaryCost w j)*Real.sqrt (ordinaryCost w k)) :
    let w := weight U
    2*canonicalObstruction w ≤ ordinaryCost w i +
      2*Real.sqrt (ordinaryCost w i)*(Real.sqrt (ordinaryCost w j)+Real.sqrt (ordinaryCost w k)) +
      2*Real.sqrt (ordinaryCost w j)*Real.sqrt (ordinaryCost w k) := by
  dsimp only
  obtain ⟨P, Q, a, ha, hm⟩ := exists_two_real_block_laws (n := Fin 4) (by decide) U
  let v := weight (complexOrthogonal P)
  let z := weight (complexOrthogonal Q)
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ha.2
  have hm' (s : Fin 13) : ordinaryCost (weight U) s = a*ordinaryCost v s+(1-a)*ordinaryCost z s := hm _ _
  have hroot (s t : Fin 13) :
      a*(Real.sqrt (ordinaryCost v s)*Real.sqrt (ordinaryCost v t)) +
      (1-a)*(Real.sqrt (ordinaryCost z s)*Real.sqrt (ordinaryCost z t)) ≤
      Real.sqrt (ordinaryCost (weight U) s)*Real.sqrt (ordinaryCost (weight U) t) := by
    rw [hm' s, hm' t]
    exact CanonicalMatrixBudget.sqrt_mul_mix a (1-a) _ _ _ _ ha.1 hb
      (ordinaryCost_nonneg (complexOrthogonal P) s) (ordinaryCost_nonneg (complexOrthogonal P) t)
      (ordinaryCost_nonneg (complexOrthogonal Q) s) (ordinaryCost_nonneg (complexOrthogonal Q) t)
  have hv := mul_le_mul_of_nonneg_left (h P) ha.1
  have hz := mul_le_mul_of_nonneg_left (h Q) hb
  rw [CanonicalMatrixBudget.canonicalObstruction_mix (weight U) v z a hm]
  nlinarith only [hv, hz, hm' i, hroot i j, hroot i k, hroot j k]

theorem unitary_ccf (U : Unitary4) :
    let w := weight U
    let Y := Real.sqrt (ordinaryCost w 3)
    let Z := Real.sqrt (ordinaryCost w 4)
    let F := Real.sqrt (ordinaryCost w 9)
    2*canonicalObstruction w ≤ ordinaryCost w 9 + 2*Y*Z + 2*F*(Y+Z) := by
  have h := unitary_three_block_bound U 9 3 4 (fun O => by
    dsimp only
    simpa only [add_right_comm] using orthogonal_ccf O)
  dsimp only at h ⊢
  simpa only [add_right_comm] using h

private theorem group_difference_bound (a b c d P : ℝ) (hn : a^2+b^2+c^2+d^2 = 1)
    (hP : 0 ≤ P) (hf : 2 * |a*b-c*d| ≤ P) (hθ : P < 2*(a^2+b^2)-1) :
    let X := |a^2-b^2|
    let Z := |c^2-d^2|
    0 ≤ X-Z ∧ (2*(a^2+b^2)-1)^2-P^2 ≤ (X-Z)^2 := by
  let X := |a^2-b^2|
  let Z := |c^2-d^2|
  let u := 2*|a*b|
  let v := 2*|c*d|
  let L := a^2+b^2
  let θ := 2*L-1
  let k := u+v
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hL' : 1-L = c^2+d^2 := by dsimp only [L]; linarith only [hn]
  have hrest : 0 ≤ 1-L := by rw [hL']; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hfirst : X^2+u^2 = L^2 := by
    dsimp only [X, u, L]
    rw [sq_abs, mul_pow, sq_abs]
    ring
  have hlast : Z^2+v^2 = (1-L)^2 := by
    rw [hL']
    dsimp only [Z, v]
    rw [sq_abs, mul_pow, sq_abs]
    ring
  have huL := le_of_sq_le_sq (show u^2 ≤ L^2 by linarith only [hfirst, sq_nonneg X]) hL
  have hvL := le_of_sq_le_sq (show v^2 ≤ (1-L)^2 by linarith only [hlast, sq_nonneg Z]) hrest
  have hk : k ≤ 1 := by dsimp only [k]; linarith only [huL, hvL]
  have hk0 : 0 ≤ k := add_nonneg hu hv
  have hgap : u-v ≤ P := by
    dsimp only [u, v]
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub (a*b) (c*d)) (by norm_num)).trans hf
  have hlower : θ-k*P ≤ X^2-Z^2 := by
    have h := mul_le_mul_of_nonneg_left hgap hk0
    dsimp only [θ, k] at h ⊢
    nlinarith only [h, hfirst, hlast]
  have hθ' : P < θ := hθ
  have hpos : 0 < θ-k*P := by
    nlinarith only [hθ', mul_le_mul_of_nonneg_right hk hP]
  have hx : 0 ≤ X := abs_nonneg _
  have hz : 0 ≤ Z := abs_nonneg _
  have hXZ : Z < X := (sq_lt_sq₀ hz hx).mp (by linarith only [hlower, hpos])
  have hsum : 0 < X+Z := add_pos_of_pos_of_nonneg (hz.trans_lt hXZ) hz
  have hdot : X*Z+u*v ≤ L*(1-L) := by
    apply le_of_sq_le_sq _ (mul_nonneg hL hrest)
    have hprod : (X^2+u^2)*(Z^2+v^2) = L^2*(1-L)^2 := by rw [hfirst, hlast]
    nlinarith only [hprod, sq_nonneg (X*v-Z*u)]
  have hcircle : (X+Z)^2 ≤ 1-k^2 := by
    dsimp only [k]
    nlinarith only [hfirst, hlast, hdot]
  have hbase : 0 ≤ θ^2-P^2 := by
    have hs := (sq_lt_sq₀ hP (hP.trans hθ'.le)).mpr hθ'
    linarith only [hs]
  have hchain : (θ^2-P^2)*(X+Z)^2 ≤ (X-Z)^2*(X+Z)^2 := by
    calc
      _ ≤ (θ^2-P^2)*(1-k^2) := mul_le_mul_of_nonneg_left hcircle hbase
      _ ≤ (θ-k*P)^2 := by nlinarith only [sq_nonneg (θ*k-P)]
      _ ≤ (X^2-Z^2)^2 := (sq_le_sq₀ hpos.le (hpos.le.trans hlower)).mpr hlower
      _ = _ := by ring
  exact ⟨sub_nonneg.mpr hXZ.le, (mul_le_mul_iff_left₀ (sq_pos_of_pos hsum)).mp hchain⟩

private theorem spin_dff_ordered (a b c d t u v w : ℝ)
    (hq : a^2+b^2+c^2+d^2 = 1) (hr : t^2+u^2+v^2+w^2 = 1) (hLR : t^2+u^2 ≤ a^2+b^2) :
    let A := |(a^2+b^2)+(t^2+u^2)-1|
    let F := |(a*b-c*d)+(t*u-v*w)|
    let G := |(a*b-c*d)-(t*u-v*w)|
    2*(2*(a*b*c*d+t*u*v*w)-(a^2*t^2+b^2*u^2+c^2*v^2+d^2*w^2)) ≤ A^2+2*A*(F+G)+2*F*G := by
  let L := a^2+b^2
  let R := t^2+u^2
  let f := a*b-c*d
  let g := t*u-v*w
  let A := |L+R-1|
  let F := |f+g|
  let G := |f-g|
  let P := F+G
  let X := |a^2-b^2|
  let Y := |t^2-u^2|
  let Z := |c^2-d^2|
  let W := |v^2-w^2|
  let H := a^2*t^2+b^2*u^2+c^2*v^2+d^2*w^2
  let K := a^2*b^2+c^2*d^2+t^2*u^2+v^2*w^2
  let τ := 2*(a*b*c*d+t*u*v*w)-H
  have hLrest : 1-L = c^2+d^2 := by dsimp only [L]; linarith only [hq]
  have hRrest : 1-R = v^2+w^2 := by dsimp only [R]; linarith only [hr]
  have hxy : -(X*Y) ≤ (a^2-b^2)*(t^2-u^2) := by
    dsimp only [X,Y]
    rw [← abs_mul]
    exact neg_abs_le _
  have hzw : -(Z*W) ≤ (c^2-d^2)*(v^2-w^2) := by
    dsimp only [Z,W]
    rw [← abs_mul]
    exact neg_abs_le _
  have hwithin : L*R+(1-L)*(1-R)-X*Y-Z*W ≤ 2*H := by
    rw [hLrest, hRrest]
    dsimp only [L,R,H]
    nlinarith only [hxy, hzw]
  have hK : 4*K = L^2-X^2+(1-L)^2-Z^2+R^2-Y^2+(1-R)^2-W^2 := by
    rw [hLrest, hRrest]
    dsimp only [K,L,R,X,Y,Z,W]
    simp only [sq_abs]
    ring
  have hτ : τ+f^2+g^2 = K-H := by dsimp only [τ,f,g,K]; ring
  have hcoarse : 2*(τ+f^2+g^2) ≤ (L-R)^2 := by
    nlinarith only [hτ, hK, hwithin, sq_nonneg (X-Y), sq_nonneg (Z-W)]
  have hP : 0 ≤ P := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hA : 0 ≤ A := abs_nonneg _
  have hfinal : 2*(τ+f^2+g^2) ≤ (A+P)^2 := by
    by_cases hgap : L-R ≤ A+P
    · exact hcoarse.trans ((sq_le_sq₀ (sub_nonneg.mpr hLR) (add_nonneg hA hP)).mpr hgap)
    · let θ := 2*L-1
      let φ := 1-2*R
      have hgap' := lt_of_not_ge hgap
      have hθ : P < θ := by
        have h := neg_le_abs (L+R-1)
        change -(L+R-1) ≤ A at h
        dsimp only [θ]
        linarith only [hgap', h]
      have hφ : P < φ := by
        have h := le_abs_self (L+R-1)
        change L+R-1 ≤ A at h
        dsimp only [φ]
        linarith only [hgap', h]
      have hPform : P = 2*max |f| |g| := abs_sum_add_abs_diff f g
      have hf : 2*|f| ≤ P := by rw [hPform]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
      have hg : 2*|g| ≤ P := by rw [hPform]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
      have hXZ : 0 ≤ X-Z ∧ θ^2-P^2 ≤ (X-Z)^2 := group_difference_bound a b c d P hq hP hf hθ
      have hWY : 0 ≤ W-Y ∧ φ^2-P^2 ≤ (W-Y)^2 := by
        have hg' : 2 * |v*w-t*u| ≤ P := by rw [abs_sub_comm]; exact hg
        have hr' : v^2+w^2+t^2+u^2 = 1 := by linarith only [hr]
        have hφ' : 2*(v^2+w^2)-1 = φ := by dsimp only [φ,R]; linarith only [hr]
        have hh := group_difference_bound v w t u P hr' hP hg' (hφ' ▸ hφ)
        dsimp only at hh
        rwa [hφ'] at hh
      have hprod := root_product hP hθ.le hφ.le hXZ.1 hWY.1 hXZ.2 hWY.2
      have hminmax : max θ φ*min θ φ = θ*φ := by
        rcases le_total θ φ with h | h
        · simp only [max_eq_right h, min_eq_left h, mul_comm]
        · simp only [max_eq_left h, min_eq_right h]
      have habs : |θ-φ| = 2*A := by
        have hh : θ-φ=2*(L+R-1) := by dsimp [θ,φ]; ring
        rw [hh, abs_mul, show |(2:ℝ)| = 2 by norm_num]
      have hcross : θ*φ-(X-Z)*(W-Y) ≤ P*(P+2*A) := by
        rw [← habs, ← max_sub_min_eq_abs']
        nlinarith only [hprod, hminmax]
      have hsharp : 2*(τ+f^2+g^2) ≤ A^2+θ*φ-(X-Z)*(W-Y) := by
        change 2*(τ+f^2+g^2) ≤ |L+R-1|^2+θ*φ-(X-Z)*(W-Y)
        rw [sq_abs]
        dsimp only [θ, φ]
        nlinarith only [hτ, hK, hwithin, sq_nonneg (X-W), sq_nonneg (Z-Y)]
      nlinarith only [hsharp, hcross]
  have hFG : F^2+G^2 = 2*(f^2+g^2) := by
    dsimp only [F,G]
    rw [sq_abs, sq_abs]
    ring
  change 2*τ ≤ A^2+2*A*(F+G)+2*F*G
  dsimp only [P] at hfinal
  nlinarith only [hFG, hfinal]

private theorem spin_dff (a b c d t u v w : ℝ)
    (hq : a^2+b^2+c^2+d^2 = 1) (hr : t^2+u^2+v^2+w^2 = 1) :
    let A := |(a^2+b^2)+(t^2+u^2)-1|
    let F := |(a*b-c*d)+(t*u-v*w)|
    let G := |(a*b-c*d)-(t*u-v*w)|
    2*(2*(a*b*c*d+t*u*v*w)-(a^2*t^2+b^2*u^2+c^2*v^2+d^2*w^2)) ≤ A^2+2*A*(F+G)+2*F*G := by
  rcases le_total (t^2+u^2) (a^2+b^2) with h | h
  · exact spin_dff_ordered a b c d t u v w hq hr h
  · have hh := spin_dff_ordered t u v w a b c d hr hq h
    dsimp only at hh ⊢
    rw [add_comm (t^2+u^2) (a^2+b^2), add_comm (t*u-v*w) (a*b-c*d), abs_sub_comm (t*u-v*w) (a*b-c*d)] at hh
    nlinarith only [hh]

theorem orthogonal_dff (O : Orthogonal4) :
    let w := weight (complexOrthogonal O)
    let A := Real.sqrt (ordinaryCost w 0)
    let F := Real.sqrt (ordinaryCost w 9)
    let G := Real.sqrt (ordinaryCost w 10)
    2*canonicalObstruction w ≤ ordinaryCost w 0 + 2*A*(F+G) + 2*F*G := by
  dsimp only
  obtain ⟨q, r, hq, hr, hτ, hA, _, _, hF, hG⟩ := exists_orthogonal_spin_costs O
  rw [hτ, hA, hF, hG]
  simp only [Real.sqrt_sq_eq_abs, Fin.sum_univ_four] at hq hr ⊢
  have h := spin_dff (q 0) (q 1) (q 2) (q 3) (r 0) (r 1) (r 2) (r 3) hq hr
  dsimp only at h
  rw [sq_abs] at h
  rw [show (q 0)^2+(q 1)^2+(r 0)^2+(r 1)^2-1 = ((q 0)^2+(q 1)^2)+((r 0)^2+(r 1)^2)-1 by ring,
    show q 0*q 1+r 0*r 1-q 2*q 3-r 2*r 3 = (q 0*q 1-q 2*q 3)+(r 0*r 1-r 2*r 3) by ring]
  exact h

theorem unitary_dff (U : Unitary4) :
    let w := weight U
    let A := Real.sqrt (ordinaryCost w 0)
    let F := Real.sqrt (ordinaryCost w 9)
    let G := Real.sqrt (ordinaryCost w 10)
    2*canonicalObstruction w ≤ ordinaryCost w 0 + 2*A*(F+G) + 2*F*G :=
  unitary_three_block_bound U 0 9 10 orthogonal_dff

section Mixed

open SpectralOrbit (Perm)

open BlockGapCoordinates (exceptional exceptionalInt ordinary ordinaryInt expectation expectation_ordinary)

open BlockGapRelabel (relabelUnitary relabelPerm relabelIndex permutationEquiv permutation_relabelIndex expectation_relabel)

open RelaxedOrders (permutation)

private theorem transported_dcf (U : Unitary4) (s : Perm) (table : Fin 24 → Fin 24) (i j k : Fin 13)
    (h : ∀ p, permutation (table p) = relabelPerm s s (permutation p) ∧
      exceptionalInt p = exceptionalInt (table p) ∧
      ordinaryInt 0 p = ordinaryInt i (table p) ∧ ordinaryInt 3 p = ordinaryInt j (table p) ∧
      ordinaryInt 9 p = ordinaryInt k (table p)) :
    let w := weight U
    canonicalObstruction w ≤ Real.sqrt (ordinaryCost w i) *
      (Real.sqrt (ordinaryCost w j) + Real.sqrt (ordinaryCost w k)) := by
  dsimp only
  let e := relabelIndex s s
  let V := relabelUnitary s s U
  have he (p : Fin 24) : e p = table p := by
    apply permutationEquiv.injective
    change permutation (relabelIndex s s p) = permutation (table p)
    rw [permutation_relabelIndex]
    exact (h p).1.symm
  have hex : exceptional = exceptional ∘ e := by
    funext p
    change (exceptionalInt p : ℝ) = (exceptionalInt (e p) : ℝ)
    rw [he]
    exact_mod_cast (h p).2.1
  have hτ : canonicalObstruction (weight V) = canonicalObstruction (weight U) := by
    unfold canonicalObstruction
    have he' : expectation (weight V) exceptional = expectation (weight U) exceptional :=
      (congrArg (expectation (weight V)) hex).trans (expectation_relabel U s s exceptional)
    rw [he']
  have hc (a b : Fin 13) (hb : ∀ p, ordinaryInt a p = ordinaryInt b (table p)) :
      ordinaryCost (weight V) a = ordinaryCost (weight U) b := by
    have hfun : ordinary a = ordinary b ∘ e := by
      funext p
      change (ordinaryInt a p : ℝ) = (ordinaryInt b (e p) : ℝ)
      rw [he]
      exact_mod_cast hb p
    rw [← expectation_ordinary (weight V) a, ← expectation_ordinary (weight U) b, hfun]
    exact expectation_relabel U s s (ordinary b)
  have hd := CanonicalMatrixBudget.unitary_dcf V
  dsimp only at hd
  rwa [hτ, hc 0 i (fun p => (h p).2.2.1), hc 3 j (fun p => (h p).2.2.2.1),
    hc 9 k (fun p => (h p).2.2.2.2)] at hd

private def singletonExchange : Perm := Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3

private def singletonExchangeTable : Fin 24 → Fin 24 :=
  ![0, 1, 21, 20, 15, 14, 6, 7, 19, 18, 13, 12, 11, 10, 5, 4, 16, 17, 9, 8, 3, 2, 22, 23]

set_option maxRecDepth 8192 in
private theorem singletonExchange_cert : ∀ p,
    permutation (singletonExchangeTable p) = relabelPerm singletonExchange singletonExchange (permutation p) ∧
      exceptionalInt p = exceptionalInt (singletonExchangeTable p) ∧
      ordinaryInt 0 p = ordinaryInt 0 (singletonExchangeTable p) ∧
      ordinaryInt 3 p = ordinaryInt 4 (singletonExchangeTable p) ∧
      ordinaryInt 9 p = ordinaryInt 9 (singletonExchangeTable p) := by
  decide +kernel

theorem unitary_dcf_other_singleton (U : Unitary4) :
    let w := weight U
    canonicalObstruction w ≤ Real.sqrt (ordinaryCost w 0)*
      (Real.sqrt (ordinaryCost w 4)+Real.sqrt (ordinaryCost w 9)) :=
  transported_dcf U singletonExchange singletonExchangeTable 0 4 9 singletonExchange_cert

theorem unitary_shifted_ccf (U : Unitary4) (a x y f : ℝ)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : 0 ≤ f)
    (hcost : let w := weight U
      a*ordinaryCost w 0+x*ordinaryCost w 3+y*ordinaryCost w 4+f*ordinaryCost w 9 < 2*canonicalObstruction w) :
    0 < (1+x)*(1+(y+a))+f*(1-x*(y+a)) ∧
      0 < (1+y)*(1+(x+a))+f*(1-y*(x+a)) := by
  let w := weight U
  let A := Real.sqrt (ordinaryCost w 0)
  let Y := Real.sqrt (ordinaryCost w 3)
  let Z := Real.sqrt (ordinaryCost w 4)
  let F := Real.sqrt (ordinaryCost w 9)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hZ : 0 ≤ Z := Real.sqrt_nonneg _
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hcost' : a*A^2+x*Y^2+y*Z^2+f*F^2 < 2*canonicalObstruction w := by
    dsimp only [A, Y, Z, F, w]
    simpa only [Real.sq_sqrt (ordinaryCost_nonneg U 0), Real.sq_sqrt (ordinaryCost_nonneg U 3),
      Real.sq_sqrt (ordinaryCost_nonneg U 4), Real.sq_sqrt (ordinaryCost_nonneg U 9)] using hcost
  have hccf : 2*canonicalObstruction w ≤ F^2+2*F*(Y+Z)+2*Y*Z := by
    have h : 2*canonicalObstruction w ≤ ordinaryCost w 9+2*Y*Z+2*F*(Y+Z) := unitary_ccf U
    have hs : F^2 = ordinaryCost w 9 := Real.sq_sqrt (ordinaryCost_nonneg U 9)
    linarith only [h, hs]
  refine ⟨SpectralOrbit.shifted_singleton_cost_pos hA hY hZ hF ha hx hy hf hccf
    (CanonicalMatrixBudget.unitary_dcf U) hcost', ?_⟩
  exact SpectralOrbit.shifted_singleton_cost_pos hA hZ hY hF ha hy hx hf
    (by linarith only [hccf]) (unitary_dcf_other_singleton U) (by linarith only [hcost'])

end Mixed

end OMA.MDO4.CanonicalCrossedBudget

namespace OMA.MDO4.ThreeAxisPositivity

open SpectralOrbit (Unitary4 principal_star_budget crossed_pair_cost_pos)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open CanonicalMatrixBudget (canonicalObstruction unitary_principal_product unitary_dcf_reciprocal)

noncomputable section

def mixedAxes : Fin 7 → Fin 3 → Fin 13 :=
  ![![0,1,2], ![0,1,3], ![0,1,7], ![0,1,9], ![3,4,9], ![0,3,9], ![0,9,10]]

def mixedFactor (t : Fin 7) (x y z : ℝ) : ℝ :=
  ![2*x*y*z-x*y-x*z-y*z+1,
    1+z-x*y,
    1-x*y,
    x*(x+1)*z-(x+z+1)*(x*y-1),
    x*y+x+y+z+1-x*y*z,
    x*x*z-x*y*z+x*y+x*z+x+y+z+1,
    (x*x+x+1)*(y+z)+x+1-(2*x*x-x-1)*y*z] t

private theorem three_principal_factor_pos {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hxstar : x*(y+z) < 1) (hystar : y*(x+z) < 1) (hzstar : z*(x+y) < 1) :
    0 < 2*x*y*z-x*y-x*z-y*z+1 := by
  by_cases hxx : 1/2 ≤ x
  · nlinarith only [hxstar, mul_nonneg (show 0 ≤ 2*x-1 by linarith only [hxx]) (mul_nonneg hy hz)]
  by_cases hyy : 1/2 ≤ y
  · nlinarith only [hystar, mul_nonneg (show 0 ≤ 2*y-1 by linarith only [hyy]) (mul_nonneg hx hz)]
  by_cases hzz : 1/2 ≤ z
  · nlinarith only [hzstar, mul_nonneg (show 0 ≤ 2*z-1 by linarith only [hzz]) (mul_nonneg hx hy)]
  have hsmall {a b : ℝ} (ha : a ≤ 1/2) (hb : b ≤ 1/2) (hb₀ : 0 ≤ b) : a*b ≤ 1/4 := calc
    a*b ≤ (1/2)*b := mul_le_mul_of_nonneg_right ha hb₀
    _ ≤ (1/2)*(1/2) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by norm_num
  nlinarith only [mul_nonneg (mul_nonneg hx hy) hz,
    hsmall (le_of_not_ge hxx) (le_of_not_ge hyy) hy,
    hsmall (le_of_not_ge hxx) (le_of_not_ge hzz) hz,
    hsmall (le_of_not_ge hyy) (le_of_not_ge hzz) hz]

private theorem principal_pair_budget {τ A B x y : ℝ} (hτ : 0 < τ) (hA : 0 ≤ A)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hAB : τ^2 ≤ A*B) (hcost : x*A+y*B < 2*τ) : x*y < 1 := by
  simpa using principal_star_budget (z := 0) hτ hA hx hy (le_refl 0) hAB hAB (by simpa using hcost)

private theorem crossed_pair_budget {τ A F G a d e : ℝ} (hA : 0 ≤ A) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hbound : 2*τ ≤ A+2*Real.sqrt A*(Real.sqrt F+Real.sqrt G)+2*Real.sqrt F*Real.sqrt G)
    (hcost : a*A+d*F+e*G < 2*τ) : 0 < (1+d)*(1+e)+a*(1-d*e) := by
  apply crossed_pair_cost_pos (A := Real.sqrt A) (F := Real.sqrt F) (G := Real.sqrt G) ha hd he
  · simpa only [Real.sq_sqrt hA] using hbound
  · simpa only [Real.sq_sqrt hA, Real.sq_sqrt hF, Real.sq_sqrt hG] using hcost

private theorem dcf_factor_pos {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hreciprocal : 0 < y → 0 < z → x < 1/y + 1/z) :
    0 < x*x*z-x*y*z+x*y+x*z+x+y+z+1 := by
  rcases hy.eq_or_lt with h | hy'
  · rw [← h]
    ring_nf
    positivity
  rcases hz.eq_or_lt with h | hz'
  · rw [← h]
    ring_nf
    positivity
  have hr := hreciprocal hy' hz'
  rw [div_add_div _ _ hy'.ne' hz'.ne', lt_div_iff₀ (mul_pos hy' hz')] at hr
  nlinarith only [hr, mul_nonneg hx hy, mul_nonneg hx hz, hx, mul_nonneg (mul_nonneg hx hx) hz]

theorem dff_factor_pos {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hbudget : 0 < (1+y)*(1+z)+x*(1-y*z)) :
    0 < (x*x+x+1)*(y+z)+x+1-(2*x*x-x-1)*y*z := by
  by_cases h₁ : x ≤ 1
  · have hd : 2*x*x-x-1 ≤ 0 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 2*x+1 by positivity)]
    have hp := mul_nonpos_of_nonpos_of_nonneg hd (mul_nonneg hy hz)
    have hbase : 0 < (x*x+x+1)*(y+z)+x+1 := by positivity
    linarith only [hp, hbase]
  let L := 2*(x+1)-(x-1)*(y+z)
  by_cases hL : 0 < L
  · have hd : 0 ≤ 2*x*x-x-1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h₁)))
        (show 0 ≤ 2*x+1 by positivity)]
    have hpos := mul_pos hL (show 0 < (2*x+1)*(y+z)+2 by positivity)
    dsimp only [L] at hpos
    nlinarith only [hpos, mul_nonneg hd (sq_nonneg (y-z))]
  · have hp := mul_pos (show 0 < 2*x+1 by positivity) hbudget
    have hn := mul_nonpos_of_nonneg_of_nonpos hx (le_of_not_gt hL)
    dsimp only [L] at hn
    nlinarith only [hp, hn]

theorem mixedFactor_pos (U : Unitary4) (t : Fin 7) (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hcost : x*ordinaryCost (weight U) (mixedAxes t 0) +
      y*ordinaryCost (weight U) (mixedAxes t 1) + z*ordinaryCost (weight U) (mixedAxes t 2) <
        -expectation (weight U) exceptional) : 0 < mixedFactor t x y z := by
  let m := ordinaryCost (weight U)
  let τ := canonicalObstruction (weight U)
  have hm (i : Fin 13) : 0 ≤ m i := ordinaryCost_nonneg U i
  have h : x*m (mixedAxes t 0)+y*m (mixedAxes t 1)+z*m (mixedAxes t 2) < 2*τ := by
    dsimp only [m, τ, canonicalObstruction]
    linarith only [hcost]
  have hτ : 0 < τ := by
    linarith only [h, mul_nonneg hx (hm (mixedAxes t 0)), mul_nonneg hy (hm (mixedAxes t 1)),
      mul_nonneg hz (hm (mixedAxes t 2))]
  have h₀₁ : τ^2 ≤ m 0*m 1 := unitary_principal_product U 1 2 (by decide) (by decide) (by decide) hτ.le
  have hpair (i : Fin 13) (hb : x*m 0+y*m 1+z*m i < 2*τ) : x*y < 1 :=
    principal_pair_budget hτ (hm 0) hx hy h₀₁ (by linarith only [hb, mul_nonneg hz (hm i)])
  fin_cases t
  · change x*m 0+y*m 1+z*m 2 < 2*τ at h
    have h₀₂ : τ^2 ≤ m 0*m 2 := unitary_principal_product U 1 3 (by decide) (by decide) (by decide) hτ.le
    have h₁₂ : τ^2 ≤ m 1*m 2 := unitary_principal_product U 2 3 (by decide) (by decide) (by decide) hτ.le
    exact three_principal_factor_pos hx hy hz
      (principal_star_budget hτ (hm 0) hx hy hz h₀₁ h₀₂ h)
      (principal_star_budget hτ (hm 1) hy hx hz (by simpa only [mul_comm] using h₀₁) h₁₂
        (by linarith only [h]))
      (principal_star_budget hτ (hm 2) hz hx hy (by simpa only [mul_comm] using h₀₂)
        (by simpa only [mul_comm] using h₁₂) (by linarith only [h]))
  · change 0 < 1+z-x*y
    linarith only [hpair 3 h, hz]
  · exact sub_pos.mpr (hpair 7 h)
  · change 0 < x*(x+1)*z-(x+z+1)*(x*y-1)
    have hneg : (x+z+1)*(x*y-1) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (hpair 9 h))
    exact sub_pos.mpr (hneg.trans_le (by positivity))
  · have hb : z*m 9+x*m 3+y*m 4 < 2*τ := by
      change x*m 3+y*m 4+z*m 9 < 2*τ at h
      linarith only [h]
    have hm' : 2*τ ≤ m 9+2*Real.sqrt (m 9)*(Real.sqrt (m 3)+Real.sqrt (m 4)) +
        2*Real.sqrt (m 3)*Real.sqrt (m 4) := by
      have hc := CanonicalCrossedBudget.unitary_ccf U
      change 2*τ ≤ m 9+2*Real.sqrt (m 3)*Real.sqrt (m 4)+
        2*Real.sqrt (m 9)*(Real.sqrt (m 3)+Real.sqrt (m 4)) at hc
      linarith only [hc]
    have hf := crossed_pair_budget (hm 9) (hm 3) (hm 4) hz hx hy hm' hb
    change 0 < x*y+x+y+z+1-x*y*z
    nlinarith only [hf]
  · exact dcf_factor_pos hx hy hz (fun hy' hz' => unitary_dcf_reciprocal U x y z hx hy' hz' h)
  · exact dff_factor_pos hx hy hz
      (crossed_pair_budget (hm 0) (hm 9) (hm 10) hx hy hz (CanonicalCrossedBudget.unitary_dff U) h)

end

end OMA.MDO4.ThreeAxisPositivity

namespace OMA.MDO4.FourAxisFactors

open scoped BigOperators Matrix

open SpectralOrbit (Unitary4 principal_star_budget)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open CanonicalMatrixBudget (canonicalObstruction unitary_principal_product)

open ThreeAxisPositivity (mixedFactor mixedFactor_pos)

private def axisList : Fin 14 → Fin 4 → Fin 13 :=
  ![![0,1,2,3], ![0,1,2,7], ![0,1,3,9], ![0,1,9,10], ![0,3,4,9], ![0,3,5,9],
    ![0,3,5,11], ![0,3,7,9], ![0,3,8,9], ![0,3,9,10], ![0,7,9,10], ![3,4,5,8],
    ![3,4,7,9], ![3,4,9,10]]

private theorem axisList_injective : ∀ t, Function.Injective (axisList t) := by decide +kernel

def axes (t : Fin 14) : Fin 4 ↪ Fin 13 := ⟨axisList t, axisList_injective t⟩

section Formulas

variable {R : Type*} [CommRing R]

private def principalTriple (a b c : R) : R := 1-a*b-a*c-b*c+2*a*b*c

private def principalSingletonPair (a b c : R) : R := a^2*c+(1+a)*(1+b+c)-a*b*c

private def principalTwoPairs (a c d : R) : R :=
  (a^2+a+1)*(c+d)+1+a+(1+a-2*a^2)*c*d

private def twoSingletonsPair (b c d : R) : R := (1+b)*(1+c)+d-b*c*d

private def threePrincipalsSingleton (a b c d : R) : R :=
  let s := a+b+c
  let t := a*b+a*c+b*c
  let u := a*b*c
  (1+a)*(1+b)*(1+c)*(principalTriple a b c+d*(3-2*t+3*u)) +
    d^2*(s*(3-t+u)+3+2*t-t^2+3*u)+d^3*(1+s+t)

private def twoPrincipalsTwoPairs (a b c d : R) : R :=
  (1-a*b)*principalTwoPairs a c d + a*b*a*((1+a)*(c+d)-2*(a-1)*c*d)

private def shiftedSingletons (a b c d : R) : R :=
  let T := twoSingletonsPair b c d
  ((1+b)*(1+c)+d)*twoSingletonsPair b (c+a) d +
    a*(c*T+d*(c*(b-c)+b+1+d*(1+(b-1)*c))+a*d*T)

private def singletonTwoPairs (a b c d : R) : R :=
  let u := 1+a-a*c
  let T := (a^2+a+1)*c+a+1
  let L := a*(a-1)*c*(c-1)+2*c+a^2+2*a+2
  (1+c)*principalTwoPairs a c d + b*((1+c)*u+T+d*L) + b^2*(1+d)*u

def signedFactor (t : Fin 14) (a b c d : R) : R :=
  ![threePrincipalsSingleton a b c d,
    (1+c+d)*principalTriple a b c + c*d*(1+c)*(1-a*b),
    b*(a^2*d+a*d+(1+a+d)*(1-a*b)) +
      (1+c-a*b)*(principalSingletonPair a c d+b*c*(1+a)) +
      b*(a^2*d*(1+a)+a*c+c*(1+d)),
    twoPrincipalsTwoPairs a b c d,
    shiftedSingletons a b c d,
    principalSingletonPair a b d+c*(1+a)*(1+b+d),
    twoSingletonsPair b c d+a*((1+b)*(1+c)+d),
    (1+b)*principalSingletonPair a b d+c*((1+a+b)*(1+d)+a*b+d*((a-b)^2+a*b)),
    principalSingletonPair a b d,
    singletonTwoPairs a b c d,
    (let p := (1+c)*(1+d)
     p*((1+2*b)*principalTwoPairs a c d+b*a*c*d*(a+2)) +
       b^2*(p*((1+a)*p+2*a*c*d)+a^2*(c^2+c*d+d^2+c+d))),
    twoSingletonsPair b c d+a*((1+b)*(1+c)+d),
    (1+a+c)*twoSingletonsPair a b d+a*(1+a)*c*d,
    twoSingletonsPair a b c] t

def positiveFactor (t : Fin 14) (a b c d : R) : R :=
  ![1, (1+a)*(1+b)*(1+d), 1+c+d, (1+b)*(1+c)*(1+d), (1+b)*(1+c),
    (1+b)*(1+c)^2*(1+b+d), (1+b)*(1+c)*((1+b)*(1+c)+d), b+(1+c)*(1+d),
    (1+b)*(1+c)^2*(1+b+d), (1+b)*(1+d), 1, (1+a)^2*(1+b)*(1+c)*((1+b)*(1+c)+d),
    (1+b)*((1+a)*(1+b)+c*(1+b+d)+d), (1+a)*(1+b)*(1+d)^2*((1+a)*(1+b)+c)] t

def factoredPolynomial (t : Fin 14) (a b c d : R) : R :=
  positiveFactor t a b c d * signedFactor t a b c d

end Formulas

 

noncomputable section

theorem positiveFactor_pos (t : Fin 14) {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : 0 < positiveFactor t a b c d := by
  fin_cases t <;> simp [positiveFactor] <;> positivity

end

end OMA.MDO4.FourAxisFactors

namespace OMA.MDO4.PolynomialBounds

open scoped BigOperators

open MvPolynomial

variable {ι : Type*}

private noncomputable abbrev liftNat := MvPolynomial.map (σ := ι) (Nat.castRingHom ℤ)

private noncomputable abbrev weightOne (p : MvPolynomial ι ℕ) := eval (fun _ => 1) p

def Majorized (p : MvPolynomial ι ℤ) (n : ℕ) : Prop :=
  ∃ a b : MvPolynomial ι ℕ, p = liftNat a - liftNat b ∧ weightOne a + weightOne b ≤ n

private theorem coeff_le_weightOne (p : MvPolynomial ι ℕ) (k : ι →₀ ℕ) : coeff k p ≤ weightOne p := by
  classical
  simp only [weightOne, eval_eq, one_pow, Finset.prod_const_one, mul_one]
  by_cases h : k ∈ p.support
  · exact Finset.single_le_sum (fun i _ => Nat.zero_le (coeff i p)) h
  · simp [notMem_support_iff.mp h]

theorem abs_coeff_le {p : MvPolynomial ι ℤ} {n : ℕ} (hp : Majorized p n) (k : ι →₀ ℕ) :
    |coeff k p| ≤ (n : ℤ) := by
  obtain ⟨a,b,rfl,h⟩ := hp
  simp only [coeff_sub, liftNat, coeff_map]
  change |((coeff k a : ℕ) : ℤ) - ((coeff k b : ℕ) : ℤ)| ≤ (n : ℤ)
  have ha := coeff_le_weightOne a k
  have hb := coeff_le_weightOne b k
  rw [abs_le]
  omega

theorem natConstant (n : ℕ) : Majorized (C (n : ℤ) : MvPolynomial ι ℤ) n :=
  ⟨C n,0,by simp [liftNat],by simp [weightOne]⟩

theorem zero : Majorized (0 : MvPolynomial ι ℤ) 0 := by simpa using natConstant (ι := ι) 0

theorem one : Majorized (1 : MvPolynomial ι ℤ) 1 := by simpa using natConstant (ι := ι) 1

theorem variable_bound (i : ι) : Majorized (X i) 1 :=
  ⟨X i,0,by simp [liftNat],by simp [weightOne]⟩

theorem neg {p : MvPolynomial ι ℤ} {m : ℕ} (hp : Majorized p m) : Majorized (-p) m := by
  obtain ⟨a,b,rfl,h⟩ := hp
  exact ⟨b,a,by abel,(Nat.add_comm _ _).trans_le h⟩

theorem intConstant (z : ℤ) : Majorized (C z : MvPolynomial ι ℤ) z.natAbs := by
  cases z with
  | ofNat n => exact natConstant n
  | negSucc n => simpa using neg (natConstant (ι := ι) (n+1))

theorem add {p q : MvPolynomial ι ℤ} {m n : ℕ} (hp : Majorized p m) (hq : Majorized q n) :
    Majorized (p+q) (m+n) := by
  obtain ⟨a,b,rfl,h⟩ := hp
  obtain ⟨c,d,rfl,h'⟩ := hq
  refine ⟨a+c,b+d,by simp only [map_add]; abel,?_⟩
  simp only [weightOne, map_add]
  change (weightOne a + weightOne c) + (weightOne b + weightOne d) ≤ m+n
  omega

theorem mul {p q : MvPolynomial ι ℤ} {m n : ℕ} (hp : Majorized p m) (hq : Majorized q n) :
    Majorized (p*q) (m*n) := by
  obtain ⟨a,b,rfl,h⟩ := hp
  obtain ⟨c,d,rfl,h'⟩ := hq
  refine ⟨a*c+b*d,a*d+b*c,by simp only [map_add,map_mul]; ring,?_⟩
  calc
    _ = (weightOne a + weightOne b) * (weightOne c + weightOne d) := by
      simp only [weightOne, map_add, map_mul]
      ring
    _ ≤ m*n := Nat.mul_le_mul h h'

theorem pow {p : MvPolynomial ι ℤ} {m : ℕ} (hp : Majorized p m) (n : ℕ) :
    Majorized (p^n) (m^n) := by
  induction n with
  | zero => simpa using (one (ι := ι))
  | succ n ih => simpa only [pow_succ] using mul ih hp

theorem prod {α : Type*} (s : Finset α) (p : α → MvPolynomial ι ℤ) (n : α → ℕ)
    (hp : ∀ i ∈ s, Majorized (p i) (n i)) : Majorized (∏ i ∈ s, p i) (∏ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (ι := ι))
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul (hp a (Finset.mem_insert_self _ _)) (ih (fun i hi => hp i (Finset.mem_insert_of_mem hi)))

end OMA.MDO4.PolynomialBounds

namespace OMA.MDO4.SectionPolynomial

open scoped BigOperators

open MvPolynomial PolynomialBounds

structure Term (s : ℕ) where
  coefficient : ℤ
  powers : Fin s → ℕ

variable {s : ℕ}

private noncomputable def termPolynomial (t : Term s) : MvPolynomial (Fin s) ℤ :=
  monomial (Finsupp.equivFunOnFinite.symm t.powers) t.coefficient

noncomputable def polynomial : List (Term s) → MvPolynomial (Fin s) ℤ
  | [] => 0
  | t :: l => termPolynomial t + polynomial l

def mass : List (Term s) → ℕ
  | [] => 0
  | t :: l => t.coefficient.natAbs + mass l

def value {R : Type*} [CommRing R] (x : Fin s → R) : List (Term s) → R
  | [] => 0
  | t :: l => (t.coefficient : R) * (∏ i, x i ^ t.powers i) + value x l

theorem eval₂_polynomial {R : Type*} [CommRing R] (x : Fin s → R) (l : List (Term s)) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) x (polynomial l) = value x l := by
  induction l with
  | nil => simp [polynomial, value]
  | cons t l ih =>
    simp only [polynomial, value, map_add, ih, termPolynomial, eval₂Hom_monomial,
      Finsupp.prod_pow, Finsupp.equivFunOnFinite_symm_apply_apply, Int.coe_castRingHom]

theorem eval_polynomial (x : Fin s → ℤ) (l : List (Term s)) :
    MvPolynomial.eval x (polynomial l) = value x l := by
  induction l with
  | nil => simp [polynomial, value]
  | cons t l ih =>
    simp only [polynomial, value, map_add, ih, termPolynomial, eval_monomial,
      Finsupp.prod_pow, Finsupp.equivFunOnFinite_symm_apply_apply, Int.cast_id]

private theorem term_bound (t : Term s) : Majorized (termPolynomial t) t.coefficient.natAbs := by
  rw [termPolynomial, monomial_eq, Finsupp.prod_pow]
  have h (i : Fin s) := PolynomialBounds.pow (variable_bound i) (t.powers i)
  have hp := PolynomialBounds.prod Finset.univ (fun i => (X i : MvPolynomial (Fin s) ℤ)^t.powers i)
    (fun _ => 1) (fun i _ => by simpa using h i)
  simpa using PolynomialBounds.mul (intConstant t.coefficient) hp

theorem majorized_polynomial (l : List (Term s)) : Majorized (polynomial l) (mass l) := by
  induction l with
  | nil => exact PolynomialBounds.zero
  | cons t l ih => exact PolynomialBounds.add (term_bound t) ih

theorem degreeOf_polynomial_le (l : List (Term s)) (i : Fin s) (d : ℕ)
    (hd : ∀ t ∈ l, t.powers i ≤ d) : (polynomial l).degreeOf i ≤ d := by
  induction l with
  | nil => simp [polynomial]
  | cons t l ih =>
    apply (degreeOf_add_le i (termPolynomial t) (polynomial l)).trans
    apply max_le _ (ih (fun u hu => hd u (List.mem_cons_of_mem _ hu)))
    by_cases hc : t.coefficient = 0
    · simp [termPolynomial, hc]
    · rw [termPolynomial, degreeOf_monomial_eq _ _ hc]
      exact hd t List.mem_cons_self

theorem value_nonneg (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) (l : List (Term s))
    (hl : ∀ t ∈ l, 0 ≤ t.coefficient) : 0 ≤ value x l := by
  induction l with
  | nil => exact le_rfl
  | cons t l ih =>
    have ht : (0 : ℝ) ≤ t.coefficient := by exact_mod_cast hl t List.mem_cons_self
    exact add_nonneg (mul_nonneg ht
      (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _))
      (ih (fun u hu => hl u (List.mem_cons_of_mem _ hu)))

end OMA.MDO4.SectionPolynomial

namespace OMA.MDO4.FourSectionData

def axes (j : Fin 40) : Fin 4 ↪ Fin 13 :=
  if j = 14 then ⟨![0, 3, 4, 9], by decide +kernel⟩ else
  ⟨![0, 1, 2, 3], by decide +kernel⟩

private def row14 : List (SectionPolynomial.Term 4) := [
  ⟨1, ![0, 0, 0, 0]⟩,
  ⟨2, ![0, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 0, 2]⟩,
  ⟨3, ![0, 0, 1, 0]⟩,
  ⟨4, ![0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 1, 2]⟩,
  ⟨3, ![0, 0, 2, 0]⟩,
  ⟨2, ![0, 0, 2, 1]⟩,
  ⟨1, ![0, 0, 3, 0]⟩,
  ⟨3, ![0, 1, 0, 0]⟩,
  ⟨4, ![0, 1, 0, 1]⟩,
  ⟨1, ![0, 1, 0, 2]⟩,
  ⟨9, ![0, 1, 1, 0]⟩,
  ⟨7, ![0, 1, 1, 1]⟩,
  ⟨9, ![0, 1, 2, 0]⟩,
  ⟨2, ![0, 1, 2, 1]⟩,
  ⟨-1, ![0, 1, 2, 2]⟩,
  ⟨3, ![0, 1, 3, 0]⟩,
  ⟨-1, ![0, 1, 3, 1]⟩,
  ⟨3, ![0, 2, 0, 0]⟩,
  ⟨2, ![0, 2, 0, 1]⟩,
  ⟨9, ![0, 2, 1, 0]⟩,
  ⟨2, ![0, 2, 1, 1]⟩,
  ⟨-1, ![0, 2, 1, 2]⟩,
  ⟨9, ![0, 2, 2, 0]⟩,
  ⟨-2, ![0, 2, 2, 1]⟩,
  ⟨-1, ![0, 2, 2, 2]⟩,
  ⟨3, ![0, 2, 3, 0]⟩,
  ⟨-2, ![0, 2, 3, 1]⟩,
  ⟨1, ![0, 3, 0, 0]⟩,
  ⟨3, ![0, 3, 1, 0]⟩,
  ⟨-1, ![0, 3, 1, 1]⟩,
  ⟨3, ![0, 3, 2, 0]⟩,
  ⟨-2, ![0, 3, 2, 1]⟩,
  ⟨1, ![0, 3, 3, 0]⟩,
  ⟨-1, ![0, 3, 3, 1]⟩,
  ⟨1, ![1, 0, 0, 0]⟩,
  ⟨2, ![1, 0, 0, 1]⟩,
  ⟨1, ![1, 0, 0, 2]⟩,
  ⟨3, ![1, 0, 1, 0]⟩,
  ⟨3, ![1, 0, 1, 1]⟩,
  ⟨3, ![1, 0, 2, 0]⟩,
  ⟨-1, ![1, 0, 2, 2]⟩,
  ⟨1, ![1, 0, 3, 0]⟩,
  ⟨-1, ![1, 0, 3, 1]⟩,
  ⟨3, ![1, 1, 0, 0]⟩,
  ⟨3, ![1, 1, 0, 1]⟩,
  ⟨8, ![1, 1, 1, 0]⟩,
  ⟨4, ![1, 1, 1, 1]⟩,
  ⟨7, ![1, 1, 2, 0]⟩,
  ⟨-1, ![1, 1, 2, 1]⟩,
  ⟨2, ![1, 1, 3, 0]⟩,
  ⟨-2, ![1, 1, 3, 1]⟩,
  ⟨3, ![1, 2, 0, 0]⟩,
  ⟨-1, ![1, 2, 0, 2]⟩,
  ⟨7, ![1, 2, 1, 0]⟩,
  ⟨-1, ![1, 2, 1, 1]⟩,
  ⟨5, ![1, 2, 2, 0]⟩,
  ⟨-2, ![1, 2, 2, 1]⟩,
  ⟨1, ![1, 2, 2, 2]⟩,
  ⟨1, ![1, 2, 3, 0]⟩,
  ⟨-1, ![1, 2, 3, 1]⟩,
  ⟨1, ![1, 3, 0, 0]⟩,
  ⟨-1, ![1, 3, 0, 1]⟩,
  ⟨2, ![1, 3, 1, 0]⟩,
  ⟨-2, ![1, 3, 1, 1]⟩,
  ⟨1, ![1, 3, 2, 0]⟩,
  ⟨-1, ![1, 3, 2, 1]⟩,
  ⟨1, ![2, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 2]⟩,
  ⟨2, ![2, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 1, 2]⟩,
  ⟨1, ![2, 0, 2, 1]⟩,
  ⟨2, ![2, 1, 0, 1]⟩,
  ⟨1, ![2, 1, 0, 2]⟩,
  ⟨4, ![2, 1, 1, 1]⟩,
  ⟨2, ![2, 1, 2, 1]⟩,
  ⟨-1, ![2, 1, 2, 2]⟩,
  ⟨1, ![2, 2, 0, 1]⟩,
  ⟨2, ![2, 2, 1, 1]⟩,
  ⟨-1, ![2, 2, 1, 2]⟩,
  ⟨1, ![2, 2, 2, 1]⟩,
  ⟨-1, ![2, 2, 2, 2]⟩]

def terms (j : Fin 40) : List (SectionPolynomial.Term 4) :=
  if j = 14 then row14 else
  []

end OMA.MDO4.FourSectionData

namespace OMA.MDO4.SectionBudget

open scoped BigOperators Matrix

open BlockGapCoordinates (exceptional ordinary ordinaryCost expectation)

open BlockGapRelabel (Mat)

open SpectralOrbit (Unitary4)

noncomputable section

def evaluate {s : ℕ} (x : Fin s → ℝ) : MvPolynomial (Fin s) ℤ →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x

end

end OMA.MDO4.SectionBudget

namespace OMA.MDO4.FiveChamberCosts

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open CanonicalMatrixBudget (canonicalObstruction)

def crossed {R : Type*} [CommRing R] (a b c : R) : R := (1+b)*(1+c)+a*(1-b*c)

def joint {R : Type*} [CommRing R] (a b c : R) : R := b+c-a*b*c

theorem dcf_nonneg (U : Unitary4) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcost : a*ordinaryCost (weight U) 0+b*ordinaryCost (weight U) 3+c*ordinaryCost (weight U) 9 <
      -expectation (weight U) exceptional) : 0 ≤ joint a b c := by
  rcases hb.eq_or_lt with hz | hb'
  · simp [joint, ← hz, hc]
  rcases hc.eq_or_lt with hz | hc'
  · simp [joint, ← hz, hb]
  have h := CanonicalMatrixBudget.unitary_dcf_reciprocal U a b c ha hb' hc'
    (by unfold canonicalObstruction; linarith only [hcost])
  rw [div_add_div _ _ hb'.ne' hc'.ne', lt_div_iff₀ (mul_pos hb' hc')] at h
  unfold joint
  nlinarith only [h]

theorem ccf_pos (U : Unitary4) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcost : a*ordinaryCost (weight U) 9+b*ordinaryCost (weight U) 3+c*ordinaryCost (weight U) 4 <
      -expectation (weight U) exceptional) : 0 < crossed a b c := by
  have h : b*ordinaryCost (weight U) 3+c*ordinaryCost (weight U) 4+a*ordinaryCost (weight U) 9 <
      -expectation (weight U) exceptional := by linarith only [hcost]
  have hp := ThreeAxisPositivity.mixedFactor_pos U 4 b c a hb hc ha h
  change 0 < b*c+b+c+a+1-b*c*a at hp
  unfold crossed
  nlinarith only [hp]

end OMA.MDO4.FiveChamberCosts

namespace OMA.MDO4.KroneckerCertificate

open scoped BigOperators Polynomial

open Polynomial

theorem polynomial_eq_zero_of_eval_zero (p : ℤ[X]) {b : ℤ} (hb : 0 < b)
    (hc : ∀ j, |p.coeff j| < b) (he : p.eval b = 0) : p = 0 := by
  have hmain : ∀ n : ℕ, ∀ q : ℤ[X], q.natDegree ≤ n →
      (∀ j, |q.coeff j| < b) → q.eval b = 0 → q = 0 := by
    intro n
    induction n with
    | zero =>
      intro q hd _ hv
      have hq := Polynomial.eq_C_of_natDegree_le_zero hd
      rw [hq, Polynomial.eval_C] at hv
      rw [hq, hv, map_zero]
    | succ n ih =>
      intro q hd hq hv
      have hsplit : b * q.divX.eval b + q.coeff 0 = 0 := by
        simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, hv] using
          congrArg (Polynomial.eval b) (Polynomial.X_mul_divX_add q)
      have hdvd : b ∣ q.coeff 0 := by
        refine ⟨-(q.divX.eval b), ?_⟩
        rw [mul_neg]
        exact eq_neg_of_add_eq_zero_right hsplit
      have hsmall : (q.coeff 0).natAbs < b.natAbs := by
        have hcast : ((q.coeff 0).natAbs : ℤ) < (b.natAbs : ℤ) := by
          rw [← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs, abs_of_pos hb]
          exact hq 0
        exact_mod_cast hcast
      have hz : q.coeff 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hsmall
      have heval : q.divX.eval b = 0 := by
        rw [hz, add_zero] at hsplit
        exact (mul_eq_zero.mp hsplit).resolve_left hb.ne'
      have hdeg : q.divX.natDegree ≤ n := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
        omega
      have htail := ih q.divX hdeg (fun j => by simpa only [Polynomial.coeff_divX] using hq (j+1)) heval
      rw [← Polynomial.X_mul_divX_add q, hz, htail, mul_zero, map_zero, add_zero]
  exact hmain p.natDegree p le_rfl hc he

private def digitsValue {s : ℕ} (r : ℕ) (f : Fin s → ℕ) : ℕ :=
  ∑ i, f i * r^i.val

private theorem digitsValue_cons {s : ℕ} (r : ℕ) (f : Fin (s+1) → ℕ) :
    digitsValue r f = f 0 + r * digitsValue r (f ∘ Fin.succ) := by
  unfold digitsValue
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Function.comp_apply, Fin.val_succ, pow_succ,
    Nat.mul_left_comm, Nat.mul_comm]

private theorem digitsValue_injective {s r : ℕ} (hr : 0 < r) {f g : Fin s → ℕ}
    (hf : ∀ i, f i < r) (hg : ∀ i, g i < r) (he : digitsValue r f = digitsValue r g) : f = g := by
  induction s with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ s ih =>
    rw [digitsValue_cons, digitsValue_cons] at he
    have hhead : f 0 = g 0 := by
      have h := congrArg (· % r) he
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] using h
    have htail : digitsValue r (f ∘ Fin.succ) = digitsValue r (g ∘ Fin.succ) := by
      rw [hhead] at he
      exact Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel he)
    have ht := ih (fun i => hf i.succ) (fun i => hg i.succ) htail
    funext i
    exact Fin.cases hhead (fun j => congrFun ht j) i

def exponent {s : ℕ} (d : ℕ) (m : Fin s →₀ ℕ) : ℕ :=
  digitsValue (d+1) m

theorem exponent_injective {s d : ℕ} {m n : Fin s →₀ ℕ}
    (hm : ∀ i, m i ≤ d) (hn : ∀ i, n i ≤ d) (he : exponent d m = exponent d n) : m = n := by
  apply DFunLike.coe_injective
  exact digitsValue_injective (Nat.succ_pos d) (fun i => Nat.lt_succ_of_le (hm i))
    (fun i => Nat.lt_succ_of_le (hn i)) he

noncomputable def encode {s : ℕ} (d : ℕ) : MvPolynomial (Fin s) ℤ →+* ℤ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => X ^ ((d+1)^i.val))

private theorem encode_monomial {s : ℕ} (d : ℕ) (m : Fin s →₀ ℕ) (c : ℤ) :
    encode d (MvPolynomial.monomial m c) = Polynomial.monomial (exponent d m) c := by
  rw [encode, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, exponent, digitsValue, Nat.mul_comm,
    Polynomial.C_mul_X_pow_eq_monomial]

private theorem encode_sum {s : ℕ} (d : ℕ) (p : MvPolynomial (Fin s) ℤ) :
    encode d p = ∑ m ∈ p.support, Polynomial.monomial (exponent d m) (p.coeff m) := by
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [encode_monomial]

theorem coeff_encode {s : ℕ} (d : ℕ) (p : MvPolynomial (Fin s) ℤ)
    (hd : ∀ i, p.degreeOf i ≤ d) {m : Fin s →₀ ℕ} (hm : m ∈ p.support) :
    (encode d p).coeff (exponent d m) = p.coeff m := by
  rw [encode_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
  · exact Polynomial.coeff_monomial_same _ _
  · intro n hn hnm
    apply Polynomial.coeff_monomial_of_ne
    exact fun he => hnm (exponent_injective (fun i => (MvPolynomial.degreeOf_le_iff.mp (hd i)) n hn)
      (fun i => (MvPolynomial.degreeOf_le_iff.mp (hd i)) m hm) he.symm)
  · exact fun hn => False.elim (hn hm)

theorem eval_encode {s : ℕ} (d : ℕ) (b : ℤ) (p : MvPolynomial (Fin s) ℤ) :
    (encode d p).eval b = MvPolynomial.eval (fun i => b^((d+1)^i.val)) p := by
  rw [encode_sum, Polynomial.eval_finsetSum, MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro m _
  simp only [Polynomial.eval_monomial, exponent, digitsValue, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, Nat.mul_comm]

theorem coeff_encode_bound {s : ℕ} (d : ℕ) (p : MvPolynomial (Fin s) ℤ) {b : ℤ}
    (hb : 0 < b) (hd : ∀ i, p.degreeOf i ≤ d) (hc : ∀ m, |p.coeff m| < b) (j : ℕ) :
    |(encode d p).coeff j| < b := by
  by_cases h : ∃ m ∈ p.support, exponent d m = j
  · obtain ⟨m, hm, hj⟩ := h
    rw [← hj, coeff_encode d p hd hm]
    exact hc m
  · have hz : (encode d p).coeff j = 0 := by
      rw [encode_sum, Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro m hm
      exact Polynomial.coeff_monomial_of_ne _ (fun h' => h ⟨m, hm, h'.symm⟩)
    simpa only [hz, abs_zero] using hb

theorem eq_zero_of_encode_eq_zero {s : ℕ} (d : ℕ) (p : MvPolynomial (Fin s) ℤ)
    (hd : ∀ i, p.degreeOf i ≤ d) (henc : encode d p = 0) : p = 0 := by
  by_contra hn
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hn
  have h := coeff_encode d p hd hm
  rw [henc, Polynomial.coeff_zero] at h
  exact (MvPolynomial.mem_support_iff.mp hm) h.symm

theorem eq_zero_of_kronecker_eval_zero {s : ℕ} (d : ℕ) (p : MvPolynomial (Fin s) ℤ)
    {b : ℤ} (hb : 0 < b) (hd : ∀ i, p.degreeOf i ≤ d) (hc : ∀ m, |p.coeff m| < b)
    (he : MvPolynomial.eval (fun i => b^((d+1)^i.val)) p = 0) : p = 0 :=
  eq_zero_of_encode_eq_zero d p hd (polynomial_eq_zero_of_eval_zero _ hb
    (coeff_encode_bound d p hb hd hc) ((eval_encode d b p).trans he))

theorem eq_of_kronecker_eval_eq {s : ℕ} (d : ℕ) (p q : MvPolynomial (Fin s) ℤ)
    {b : ℤ} (hb : 0 < b) (hp : ∀ i, p.degreeOf i ≤ d) (hq : ∀ i, q.degreeOf i ≤ d)
    (hc : ∀ m, |p.coeff m - q.coeff m| < b)
    (he : MvPolynomial.eval (fun i => b^((d+1)^i.val)) p =
      MvPolynomial.eval (fun i => b^((d+1)^i.val)) q) : p = q := by
  apply sub_eq_zero.mp
  apply eq_zero_of_kronecker_eval_zero d _ hb
  · exact fun i => (MvPolynomial.degreeOf_sub_le i p q).trans (max_le (hp i) (hq i))
  · intro m
    simpa only [MvPolynomial.coeff_sub] using hc m
  · rw [map_sub, sub_eq_zero]
    exact he

section FourCycleExample

open scoped Matrix

open Matrix

end FourCycleExample

end OMA.MDO4.KroneckerCertificate

namespace OMA.MDO4.SectionFactorization

open MvPolynomial PolynomialBounds SectionPolynomial

variable {s : ℕ}

def exponentBound (i : Fin s) : List (Term s) → ℕ
  | [] => 0
  | t :: l => max (t.powers i) (exponentBound i l)

private theorem powers_le (i : Fin s) (l : List (Term s)) (t : Term s) (ht : t ∈ l) :
    t.powers i ≤ exponentBound i l := by
  induction l with
  | nil => simp at ht
  | cons u l ih =>
    rcases List.mem_cons.mp ht with rfl | hm
    · exact le_max_left _ _
    · exact (ih hm).trans (le_max_right _ _)

theorem degree_le_exponentBound (i : Fin s) (l : List (Term s)) :
    (polynomial l).degreeOf i ≤ exponentBound i l :=
  degreeOf_polynomial_le l i _ (powers_le i l)

end OMA.MDO4.SectionFactorization

namespace OMA.MDO4.SectionFactorBudget

open scoped BigOperators

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open SectionPolynomial (Term polynomial value eval₂_polynomial)

open SpectralOrbit (Unitary4)

variable {s : ℕ}

def PositiveOnBudget (axes : Fin s ↪ Fin 13) (l : List (Term s)) : Prop :=
  ∀ (U : Unitary4) (x : Fin s → ℝ), (∀ i, 0 ≤ x i) →
    (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional →
    0 < SectionBudget.evaluate x (polynomial l)

end OMA.MDO4.SectionFactorBudget

namespace OMA.MDO4.TripleSectionData

private def axisOrder : Fin 16 → Fin 3 → Fin 13 := ![
  ![0,1,2],
  ![0,1,3],
  ![0,1,7],
  ![0,1,9],
  ![0,3,4],
  ![0,3,5],
  ![0,3,7],
  ![0,3,8],
  ![0,3,9],
  ![0,3,10],
  ![0,7,8],
  ![0,7,9],
  ![0,7,11],
  ![0,9,10],
  ![3,4,5],
  ![3,4,9]]

private theorem axisOrder_injective : ∀ j, Function.Injective (axisOrder j) := by
  decide +kernel

def axes (j : Fin 16) : Fin 3 ↪ Fin 13 := ⟨axisOrder j, axisOrder_injective j⟩

def terms : Fin 16 → List (SectionPolynomial.Term 3) := ![
  [
    ⟨1, ![0,0,0]⟩,
    ⟨1, ![0,0,1]⟩,
    ⟨1, ![0,1,0]⟩,
    ⟨-1, ![0,1,2]⟩,
    ⟨-1, ![0,2,1]⟩,
    ⟨-1, ![0,2,2]⟩,
    ⟨1, ![1,0,0]⟩,
    ⟨-1, ![1,0,2]⟩,
    ⟨-1, ![1,2,0]⟩,
    ⟨1, ![1,2,2]⟩,
    ⟨-1, ![2,0,1]⟩,
    ⟨-1, ![2,0,2]⟩,
    ⟨-1, ![2,1,0]⟩,
    ⟨1, ![2,1,2]⟩,
    ⟨-1, ![2,2,0]⟩,
    ⟨1, ![2,2,1]⟩,
    ⟨2, ![2,2,2]⟩],
  [
    ⟨1, ![0,0,0]⟩,
    ⟨3, ![0,0,1]⟩,
    ⟨3, ![0,0,2]⟩,
    ⟨1, ![0,0,3]⟩,
    ⟨1, ![0,1,0]⟩,
    ⟨3, ![0,1,1]⟩,
    ⟨3, ![0,1,2]⟩,
    ⟨1, ![0,1,3]⟩,
    ⟨1, ![1,0,0]⟩,
    ⟨3, ![1,0,1]⟩,
    ⟨3, ![1,0,2]⟩,
    ⟨1, ![1,0,3]⟩,
    ⟨1, ![1,1,1]⟩,
    ⟨2, ![1,1,2]⟩,
    ⟨1, ![1,1,3]⟩,
    ⟨-1, ![1,2,0]⟩,
    ⟨-2, ![1,2,1]⟩,
    ⟨-1, ![1,2,2]⟩,
    ⟨-1, ![2,1,0]⟩,
    ⟨-2, ![2,1,1]⟩,
    ⟨-1, ![2,1,2]⟩,
    ⟨-1, ![2,2,0]⟩,
    ⟨-2, ![2,2,1]⟩,
    ⟨-1, ![2,2,2]⟩],
  [
    ⟨1, ![0,0,0]⟩,
    ⟨2, ![0,0,1]⟩,
    ⟨1, ![0,0,2]⟩,
    ⟨1, ![0,1,0]⟩,
    ⟨2, ![0,1,1]⟩,
    ⟨1, ![0,1,2]⟩,
    ⟨1, ![1,0,0]⟩,
    ⟨2, ![1,0,1]⟩,
    ⟨1, ![1,0,2]⟩,
    ⟨-1, ![1,2,0]⟩,
    ⟨-2, ![1,2,1]⟩,
    ⟨-1, ![1,2,2]⟩,
    ⟨-1, ![2,1,0]⟩,
    ⟨-2, ![2,1,1]⟩,
    ⟨-1, ![2,1,2]⟩,
    ⟨-1, ![2,2,0]⟩,
    ⟨-2, ![2,2,1]⟩,
    ⟨-1, ![2,2,2]⟩],
  [
    ⟨1, ![0,0,0]⟩,
    ⟨2, ![0,0,1]⟩,
    ⟨1, ![0,0,2]⟩,
    ⟨1, ![0,1,0]⟩,
    ⟨2, ![0,1,1]⟩,
    ⟨1, ![0,1,2]⟩,
    ⟨1, ![1,0,0]⟩,
    ⟨2, ![1,0,1]⟩,
    ⟨1, ![1,0,2]⟩,
    ⟨-1, ![1,2,0]⟩,
    ⟨-2, ![1,2,1]⟩,
    ⟨-1, ![1,2,2]⟩,
    ⟨1, ![2,0,1]⟩,
    ⟨1, ![2,0,2]⟩,
    ⟨-1, ![2,1,0]⟩,
    ⟨1, ![2,1,2]⟩,
    ⟨-1, ![2,2,0]⟩,
    ⟨-1, ![2,2,1]⟩],
  [
    ⟨1, ![0,0,0]⟩,
    ⟨3, ![0,0,1]⟩,
    ⟨3, ![0,0,2]⟩,
    ⟨1, ![0,0,3]⟩,
    ⟨3, ![0,1,0]⟩,
    ⟨9, ![0,1,1]⟩,
    ⟨9, ![0,1,2]⟩,
    ⟨3, ![0,1,3]⟩,
    ⟨3, ![0,2,0]⟩,
    ⟨9, ![0,2,1]⟩,
    ⟨9, ![0,2,2]⟩,
    ⟨3, ![0,2,3]⟩,
    ⟨1, ![0,3,0]⟩,
    ⟨3, ![0,3,1]⟩,
    ⟨3, ![0,3,2]⟩,
    ⟨1, ![0,3,3]⟩,
    ⟨1, ![1,0,0]⟩,
    ⟨3, ![1,0,1]⟩,
    ⟨3, ![1,0,2]⟩,
    ⟨1, ![1,0,3]⟩,
    ⟨3, ![1,1,0]⟩,
    ⟨8, ![1,1,1]⟩,
    ⟨7, ![1,1,2]⟩,
    ⟨2, ![1,1,3]⟩,
    ⟨3, ![1,2,0]⟩,
    ⟨7, ![1,2,1]⟩,
    ⟨5, ![1,2,2]⟩,
    ⟨1, ![1,2,3]⟩,
    ⟨1, ![1,3,0]⟩,
    ⟨2, ![1,3,1]⟩,
    ⟨1, ![1,3,2]⟩],
  [
    ⟨1, ![0,0,0]⟩,
    ⟨3, ![0,0,1]⟩,
    ⟨3, ![0,0,2]⟩,
    ⟨1, ![0,0,3]⟩,
    ⟨3, ![0,1,0]⟩,
    ⟨9, ![0,1,1]⟩,
    ⟨9, ![0,1,2]⟩,
    ⟨3, ![0,1,3]⟩,
    ⟨3, ![0,2,0]⟩,
    ⟨9, ![0,2,1]⟩,
    ⟨9, ![0,2,2]⟩,
    ⟨3, ![0,2,3]⟩,
    ⟨1, ![0,3,0]⟩,
    ⟨3, ![0,3,1]⟩,
    ⟨3, ![0,3,2]⟩,
    ⟨1, ![0,3,3]⟩,
    ⟨1, ![1,0,0]⟩,
    ⟨3, ![1,0,1]⟩,
    ⟨3, ![1,0,2]⟩,
    ⟨1, ![1,0,3]⟩,
    ⟨3, ![1,1,0]⟩,
    ⟨9, ![1,1,1]⟩,
    ⟨9, ![1,1,2]⟩,
    ⟨3, ![1,1,3]⟩,
    ⟨3, ![1,2,0]⟩,
    ⟨9, ![1,2,1]⟩,
    ⟨9, ![1,2,2]⟩,
    ⟨3, ![1,2,3]⟩,
    ⟨1, ![1,3,0]⟩,
    ⟨3, ![1,3,1]⟩,
    ⟨3, ![1,3,2]⟩,
    ⟨1, ![1,3,3]⟩],
  [
    ⟨1, ![0,0,0]⟩,
    ⟨2, ![0,0,1]⟩,
    ⟨1, ![0,0,2]⟩,
    ⟨3, ![0,1,0]⟩,
    ⟨4, ![0,1,1]⟩,
    ⟨1, ![0,1,2]⟩,
    ⟨3, ![0,2,0]⟩,
    ⟨2, ![0,2,1]⟩,
    ⟨1, ![0,3,0]⟩,
    ⟨1, ![1,0,0]⟩,
    ⟨2, ![1,0,1]⟩,
    ⟨1, ![1,0,2]⟩,
    ⟨3, ![1,1,0]⟩,
    ⟨4, ![1,1,1]⟩,
    ⟨1, ![1,1,2]⟩,
    ⟨3, ![1,2,0]⟩,
    ⟨2, ![1,2,1]⟩,
    ⟨1, ![1,3,0]⟩],
  [
    ⟨1, ![0,0,0]⟩,
    ⟨2, ![0,0,1]⟩,
    ⟨1, ![0,0,2]⟩,
    ⟨3, ![0,1,0]⟩,
    ⟨6, ![0,1,1]⟩,
    ⟨3, ![0,1,2]⟩,
    ⟨3, ![0,2,0]⟩,
    ⟨6, ![0,2,1]⟩,
    ⟨3, ![0,2,2]⟩,
    ⟨1, ![0,3,0]⟩,
    ⟨2, ![0,3,1]⟩,
    ⟨1, ![0,3,2]⟩,
    ⟨1, ![1,0,0]⟩,
    ⟨2, ![1,0,1]⟩,
    ⟨1, ![1,0,2]⟩,
    ⟨3, ![1,1,0]⟩,
    ⟨6, ![1,1,1]⟩,
    ⟨3, ![1,1,2]⟩,
    ⟨3, ![1,2,0]⟩,
    ⟨6, ![1,2,1]⟩,
    ⟨3, ![1,2,2]⟩,
    ⟨1, ![1,3,0]⟩,
    ⟨2, ![1,3,1]⟩,
    ⟨1, ![1,3,2]⟩],
  [
    ⟨1, ![0,0,0]⟩,
    ⟨2, ![0,0,1]⟩,
    ⟨1, ![0,0,2]⟩,
    ⟨3, ![0,1,0]⟩,
    ⟨4, ![0,1,1]⟩,
    ⟨1, ![0,1,2]⟩,
    ⟨3, ![0,2,0]⟩,
    ⟨2, ![0,2,1]⟩,
    ⟨1, ![0,3,0]⟩,
    ⟨1, ![1,0,0]⟩,
    ⟨2, ![1,0,1]⟩,
    ⟨1, ![1,0,2]⟩,
    ⟨3, ![1,1,0]⟩,
    ⟨3, ![1,1,1]⟩,
    ⟨3, ![1,2,0]⟩,
    ⟨-1, ![1,2,2]⟩,
    ⟨1, ![1,3,0]⟩,
    ⟨-1, ![1,3,1]⟩,
    ⟨1, ![2,0,1]⟩,
    ⟨1, ![2,0,2]⟩,
    ⟨2, ![2,1,1]⟩,
    ⟨1, ![2,1,2]⟩,
    ⟨1, ![2,2,1]⟩],
  [
    ⟨1, ![0,0,0]⟩,
    ⟨2, ![0,0,1]⟩,
    ⟨1, ![0,0,2]⟩,
    ⟨3, ![0,1,0]⟩,
    ⟨6, ![0,1,1]⟩,
    ⟨3, ![0,1,2]⟩,
    ⟨3, ![0,2,0]⟩,
    ⟨6, ![0,2,1]⟩,
    ⟨3, ![0,2,2]⟩,
    ⟨1, ![0,3,0]⟩,
    ⟨2, ![0,3,1]⟩,
    ⟨1, ![0,3,2]⟩,
    ⟨1, ![1,0,0]⟩,
    ⟨2, ![1,0,1]⟩,
    ⟨1, ![1,0,2]⟩,
    ⟨3, ![1,1,0]⟩,
    ⟨6, ![1,1,1]⟩,
    ⟨3, ![1,1,2]⟩,
    ⟨3, ![1,2,0]⟩,
    ⟨6, ![1,2,1]⟩,
    ⟨3, ![1,2,2]⟩,
    ⟨1, ![1,3,0]⟩,
    ⟨2, ![1,3,1]⟩,
    ⟨1, ![1,3,2]⟩,
    ⟨1, ![2,0,1]⟩,
    ⟨1, ![2,0,2]⟩,
    ⟨2, ![2,1,1]⟩,
    ⟨2, ![2,1,2]⟩,
    ⟨1, ![2,2,1]⟩,
    ⟨1, ![2,2,2]⟩],
  [
    ⟨1, ![0,0,0]⟩,
    ⟨2, ![0,0,1]⟩,
    ⟨1, ![0,0,2]⟩,
    ⟨2, ![0,1,0]⟩,
    ⟨4, ![0,1,1]⟩,
    ⟨2, ![0,1,2]⟩,
    ⟨1, ![0,2,0]⟩,
    ⟨2, ![0,2,1]⟩,
    ⟨1, ![0,2,2]⟩,
    ⟨1, ![1,0,0]⟩,
    ⟨2, ![1,0,1]⟩,
    ⟨1, ![1,0,2]⟩,
    ⟨2, ![1,1,0]⟩,
    ⟨4, ![1,1,1]⟩,
    ⟨2, ![1,1,2]⟩,
    ⟨1, ![1,2,0]⟩,
    ⟨2, ![1,2,1]⟩,
    ⟨1, ![1,2,2]⟩],
  [
    ⟨1, ![0,0,0]⟩,
    ⟨2, ![0,0,1]⟩,
    ⟨1, ![0,0,2]⟩,
    ⟨2, ![0,1,0]⟩,
    ⟨4, ![0,1,1]⟩,
    ⟨2, ![0,1,2]⟩,
    ⟨1, ![0,2,0]⟩,
    ⟨2, ![0,2,1]⟩,
    ⟨1, ![0,2,2]⟩,
    ⟨1, ![1,0,0]⟩,
    ⟨2, ![1,0,1]⟩,
    ⟨1, ![1,0,2]⟩,
    ⟨2, ![1,1,0]⟩,
    ⟨4, ![1,1,1]⟩,
    ⟨2, ![1,1,2]⟩,
    ⟨1, ![1,2,0]⟩,
    ⟨2, ![1,2,1]⟩,
    ⟨1, ![1,2,2]⟩,
    ⟨1, ![2,0,1]⟩,
    ⟨1, ![2,0,2]⟩,
    ⟨2, ![2,1,1]⟩,
    ⟨2, ![2,1,2]⟩,
    ⟨1, ![2,2,1]⟩,
    ⟨1, ![2,2,2]⟩],
  [
    ⟨1, ![0,0,0]⟩,
    ⟨2, ![0,0,1]⟩,
    ⟨1, ![0,0,2]⟩,
    ⟨2, ![0,1,0]⟩,
    ⟨4, ![0,1,1]⟩,
    ⟨2, ![0,1,2]⟩,
    ⟨1, ![0,2,0]⟩,
    ⟨2, ![0,2,1]⟩,
    ⟨1, ![0,2,2]⟩,
    ⟨1, ![1,0,0]⟩,
    ⟨2, ![1,0,1]⟩,
    ⟨1, ![1,0,2]⟩,
    ⟨2, ![1,1,0]⟩,
    ⟨4, ![1,1,1]⟩,
    ⟨2, ![1,1,2]⟩,
    ⟨1, ![1,2,0]⟩,
    ⟨2, ![1,2,1]⟩,
    ⟨1, ![1,2,2]⟩],
  [
    ⟨1, ![0,0,0]⟩,
    ⟨2, ![0,0,1]⟩,
    ⟨1, ![0,0,2]⟩,
    ⟨2, ![0,1,0]⟩,
    ⟨4, ![0,1,1]⟩,
    ⟨2, ![0,1,2]⟩,
    ⟨1, ![0,2,0]⟩,
    ⟨2, ![0,2,1]⟩,
    ⟨1, ![0,2,2]⟩,
    ⟨1, ![1,0,0]⟩,
    ⟨2, ![1,0,1]⟩,
    ⟨1, ![1,0,2]⟩,
    ⟨2, ![1,1,0]⟩,
    ⟨4, ![1,1,1]⟩,
    ⟨2, ![1,1,2]⟩,
    ⟨1, ![1,2,0]⟩,
    ⟨2, ![1,2,1]⟩,
    ⟨1, ![1,2,2]⟩,
    ⟨1, ![2,0,1]⟩,
    ⟨1, ![2,0,2]⟩,
    ⟨1, ![2,1,0]⟩,
    ⟨-1, ![2,1,2]⟩,
    ⟨1, ![2,2,0]⟩,
    ⟨-1, ![2,2,1]⟩,
    ⟨-2, ![2,2,2]⟩],
  [
    ⟨1, ![0,0,0]⟩,
    ⟨3, ![0,0,1]⟩,
    ⟨3, ![0,0,2]⟩,
    ⟨1, ![0,0,3]⟩,
    ⟨3, ![0,1,0]⟩,
    ⟨9, ![0,1,1]⟩,
    ⟨9, ![0,1,2]⟩,
    ⟨3, ![0,1,3]⟩,
    ⟨3, ![0,2,0]⟩,
    ⟨9, ![0,2,1]⟩,
    ⟨9, ![0,2,2]⟩,
    ⟨3, ![0,2,3]⟩,
    ⟨1, ![0,3,0]⟩,
    ⟨3, ![0,3,1]⟩,
    ⟨3, ![0,3,2]⟩,
    ⟨1, ![0,3,3]⟩,
    ⟨3, ![1,0,0]⟩,
    ⟨9, ![1,0,1]⟩,
    ⟨9, ![1,0,2]⟩,
    ⟨3, ![1,0,3]⟩,
    ⟨9, ![1,1,0]⟩,
    ⟨27, ![1,1,1]⟩,
    ⟨27, ![1,1,2]⟩,
    ⟨9, ![1,1,3]⟩,
    ⟨9, ![1,2,0]⟩,
    ⟨27, ![1,2,1]⟩,
    ⟨27, ![1,2,2]⟩,
    ⟨9, ![1,2,3]⟩,
    ⟨3, ![1,3,0]⟩,
    ⟨9, ![1,3,1]⟩,
    ⟨9, ![1,3,2]⟩,
    ⟨3, ![1,3,3]⟩,
    ⟨3, ![2,0,0]⟩,
    ⟨9, ![2,0,1]⟩,
    ⟨9, ![2,0,2]⟩,
    ⟨3, ![2,0,3]⟩,
    ⟨9, ![2,1,0]⟩,
    ⟨27, ![2,1,1]⟩,
    ⟨27, ![2,1,2]⟩,
    ⟨9, ![2,1,3]⟩,
    ⟨9, ![2,2,0]⟩,
    ⟨27, ![2,2,1]⟩,
    ⟨27, ![2,2,2]⟩,
    ⟨9, ![2,2,3]⟩,
    ⟨3, ![2,3,0]⟩,
    ⟨9, ![2,3,1]⟩,
    ⟨9, ![2,3,2]⟩,
    ⟨3, ![2,3,3]⟩,
    ⟨1, ![3,0,0]⟩,
    ⟨3, ![3,0,1]⟩,
    ⟨3, ![3,0,2]⟩,
    ⟨1, ![3,0,3]⟩,
    ⟨3, ![3,1,0]⟩,
    ⟨9, ![3,1,1]⟩,
    ⟨9, ![3,1,2]⟩,
    ⟨3, ![3,1,3]⟩,
    ⟨3, ![3,2,0]⟩,
    ⟨9, ![3,2,1]⟩,
    ⟨9, ![3,2,2]⟩,
    ⟨3, ![3,2,3]⟩,
    ⟨1, ![3,3,0]⟩,
    ⟨3, ![3,3,1]⟩,
    ⟨3, ![3,3,2]⟩,
    ⟨1, ![3,3,3]⟩],
  [
    ⟨1, ![0,0,0]⟩,
    ⟨2, ![0,0,1]⟩,
    ⟨1, ![0,0,2]⟩,
    ⟨3, ![0,1,0]⟩,
    ⟨4, ![0,1,1]⟩,
    ⟨1, ![0,1,2]⟩,
    ⟨3, ![0,2,0]⟩,
    ⟨2, ![0,2,1]⟩,
    ⟨1, ![0,3,0]⟩,
    ⟨3, ![1,0,0]⟩,
    ⟨4, ![1,0,1]⟩,
    ⟨1, ![1,0,2]⟩,
    ⟨9, ![1,1,0]⟩,
    ⟨7, ![1,1,1]⟩,
    ⟨9, ![1,2,0]⟩,
    ⟨2, ![1,2,1]⟩,
    ⟨-1, ![1,2,2]⟩,
    ⟨3, ![1,3,0]⟩,
    ⟨-1, ![1,3,1]⟩,
    ⟨3, ![2,0,0]⟩,
    ⟨2, ![2,0,1]⟩,
    ⟨9, ![2,1,0]⟩,
    ⟨2, ![2,1,1]⟩,
    ⟨-1, ![2,1,2]⟩,
    ⟨9, ![2,2,0]⟩,
    ⟨-2, ![2,2,1]⟩,
    ⟨-1, ![2,2,2]⟩,
    ⟨3, ![2,3,0]⟩,
    ⟨-2, ![2,3,1]⟩,
    ⟨1, ![3,0,0]⟩,
    ⟨3, ![3,1,0]⟩,
    ⟨-1, ![3,1,1]⟩,
    ⟨3, ![3,2,0]⟩,
    ⟨-2, ![3,2,1]⟩,
    ⟨1, ![3,3,0]⟩,
    ⟨-1, ![3,3,1]⟩]
  ]

end OMA.MDO4.TripleSectionData

namespace OMA.MDO4.SixSectionData

def axes (j : Fin 103) : Fin 6 ↪ Fin 13 :=
  if j = 22 then ⟨![0, 1, 3, 4, 9, 11], by decide +kernel⟩ else
  ⟨![0, 1, 2, 3, 4, 5], by decide +kernel⟩

private def row22 : List (SectionPolynomial.Term 6) := [
  ⟨1, ![0, 0, 0, 0, 0, 0]⟩,
  ⟨2, ![0, 0, 0, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 0, 0, 0, 2]⟩,
  ⟨2, ![0, 0, 0, 0, 1, 0]⟩,
  ⟨4, ![0, 0, 0, 0, 1, 1]⟩,
  ⟨2, ![0, 0, 0, 0, 1, 2]⟩,
  ⟨1, ![0, 0, 0, 0, 2, 0]⟩,
  ⟨2, ![0, 0, 0, 0, 2, 1]⟩,
  ⟨1, ![0, 0, 0, 0, 2, 2]⟩,
  ⟨3, ![0, 0, 0, 1, 0, 0]⟩,
  ⟨6, ![0, 0, 0, 1, 0, 1]⟩,
  ⟨3, ![0, 0, 0, 1, 0, 2]⟩,
  ⟨4, ![0, 0, 0, 1, 1, 0]⟩,
  ⟨8, ![0, 0, 0, 1, 1, 1]⟩,
  ⟨4, ![0, 0, 0, 1, 1, 2]⟩,
  ⟨1, ![0, 0, 0, 1, 2, 0]⟩,
  ⟨2, ![0, 0, 0, 1, 2, 1]⟩,
  ⟨1, ![0, 0, 0, 1, 2, 2]⟩,
  ⟨3, ![0, 0, 0, 2, 0, 0]⟩,
  ⟨6, ![0, 0, 0, 2, 0, 1]⟩,
  ⟨3, ![0, 0, 0, 2, 0, 2]⟩,
  ⟨2, ![0, 0, 0, 2, 1, 0]⟩,
  ⟨4, ![0, 0, 0, 2, 1, 1]⟩,
  ⟨2, ![0, 0, 0, 2, 1, 2]⟩,
  ⟨1, ![0, 0, 0, 3, 0, 0]⟩,
  ⟨2, ![0, 0, 0, 3, 0, 1]⟩,
  ⟨1, ![0, 0, 0, 3, 0, 2]⟩,
  ⟨3, ![0, 0, 1, 0, 0, 0]⟩,
  ⟨4, ![0, 0, 1, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 1, 0, 0, 2]⟩,
  ⟨4, ![0, 0, 1, 0, 1, 0]⟩,
  ⟨6, ![0, 0, 1, 0, 1, 1]⟩,
  ⟨2, ![0, 0, 1, 0, 1, 2]⟩,
  ⟨1, ![0, 0, 1, 0, 2, 0]⟩,
  ⟨2, ![0, 0, 1, 0, 2, 1]⟩,
  ⟨1, ![0, 0, 1, 0, 2, 2]⟩,
  ⟨9, ![0, 0, 1, 1, 0, 0]⟩,
  ⟨12, ![0, 0, 1, 1, 0, 1]⟩,
  ⟨3, ![0, 0, 1, 1, 0, 2]⟩,
  ⟨7, ![0, 0, 1, 1, 1, 0]⟩,
  ⟨10, ![0, 0, 1, 1, 1, 1]⟩,
  ⟨3, ![0, 0, 1, 1, 1, 2]⟩,
  ⟨9, ![0, 0, 1, 2, 0, 0]⟩,
  ⟨12, ![0, 0, 1, 2, 0, 1]⟩,
  ⟨3, ![0, 0, 1, 2, 0, 2]⟩,
  ⟨2, ![0, 0, 1, 2, 1, 0]⟩,
  ⟨2, ![0, 0, 1, 2, 1, 1]⟩,
  ⟨-1, ![0, 0, 1, 2, 2, 0]⟩,
  ⟨-2, ![0, 0, 1, 2, 2, 1]⟩,
  ⟨-1, ![0, 0, 1, 2, 2, 2]⟩,
  ⟨3, ![0, 0, 1, 3, 0, 0]⟩,
  ⟨4, ![0, 0, 1, 3, 0, 1]⟩,
  ⟨1, ![0, 0, 1, 3, 0, 2]⟩,
  ⟨-1, ![0, 0, 1, 3, 1, 0]⟩,
  ⟨-2, ![0, 0, 1, 3, 1, 1]⟩,
  ⟨-1, ![0, 0, 1, 3, 1, 2]⟩,
  ⟨3, ![0, 0, 2, 0, 0, 0]⟩,
  ⟨2, ![0, 0, 2, 0, 0, 1]⟩,
  ⟨2, ![0, 0, 2, 0, 1, 0]⟩,
  ⟨3, ![0, 0, 2, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 2, 0, 1, 2]⟩,
  ⟨1, ![0, 0, 2, 0, 2, 1]⟩,
  ⟨1, ![0, 0, 2, 0, 2, 2]⟩,
  ⟨9, ![0, 0, 2, 1, 0, 0]⟩,
  ⟨6, ![0, 0, 2, 1, 0, 1]⟩,
  ⟨2, ![0, 0, 2, 1, 1, 0]⟩,
  ⟨4, ![0, 0, 2, 1, 1, 1]⟩,
  ⟨2, ![0, 0, 2, 1, 1, 2]⟩,
  ⟨-1, ![0, 0, 2, 1, 2, 0]⟩,
  ⟨1, ![0, 0, 2, 1, 2, 2]⟩,
  ⟨9, ![0, 0, 2, 2, 0, 0]⟩,
  ⟨6, ![0, 0, 2, 2, 0, 1]⟩,
  ⟨-2, ![0, 0, 2, 2, 1, 0]⟩,
  ⟨-1, ![0, 0, 2, 2, 1, 1]⟩,
  ⟨1, ![0, 0, 2, 2, 1, 2]⟩,
  ⟨-1, ![0, 0, 2, 2, 2, 0]⟩,
  ⟨-1, ![0, 0, 2, 2, 2, 1]⟩,
  ⟨3, ![0, 0, 2, 3, 0, 0]⟩,
  ⟨2, ![0, 0, 2, 3, 0, 1]⟩,
  ⟨-2, ![0, 0, 2, 3, 1, 0]⟩,
  ⟨-2, ![0, 0, 2, 3, 1, 1]⟩,
  ⟨1, ![0, 0, 3, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 3, 0, 1, 1]⟩,
  ⟨3, ![0, 0, 3, 1, 0, 0]⟩,
  ⟨-1, ![0, 0, 3, 1, 1, 0]⟩,
  ⟨2, ![0, 0, 3, 1, 1, 1]⟩,
  ⟨3, ![0, 0, 3, 2, 0, 0]⟩,
  ⟨-2, ![0, 0, 3, 2, 1, 0]⟩,
  ⟨1, ![0, 0, 3, 2, 1, 1]⟩,
  ⟨1, ![0, 0, 3, 3, 0, 0]⟩,
  ⟨-1, ![0, 0, 3, 3, 1, 0]⟩,
  ⟨1, ![0, 1, 0, 0, 0, 0]⟩,
  ⟨2, ![0, 1, 0, 0, 0, 1]⟩,
  ⟨1, ![0, 1, 0, 0, 0, 2]⟩,
  ⟨2, ![0, 1, 0, 0, 1, 0]⟩,
  ⟨4, ![0, 1, 0, 0, 1, 1]⟩,
  ⟨2, ![0, 1, 0, 0, 1, 2]⟩,
  ⟨1, ![0, 1, 0, 0, 2, 0]⟩,
  ⟨2, ![0, 1, 0, 0, 2, 1]⟩,
  ⟨1, ![0, 1, 0, 0, 2, 2]⟩,
  ⟨3, ![0, 1, 0, 1, 0, 0]⟩,
  ⟨6, ![0, 1, 0, 1, 0, 1]⟩,
  ⟨3, ![0, 1, 0, 1, 0, 2]⟩,
  ⟨4, ![0, 1, 0, 1, 1, 0]⟩,
  ⟨8, ![0, 1, 0, 1, 1, 1]⟩,
  ⟨4, ![0, 1, 0, 1, 1, 2]⟩,
  ⟨1, ![0, 1, 0, 1, 2, 0]⟩,
  ⟨2, ![0, 1, 0, 1, 2, 1]⟩,
  ⟨1, ![0, 1, 0, 1, 2, 2]⟩,
  ⟨3, ![0, 1, 0, 2, 0, 0]⟩,
  ⟨6, ![0, 1, 0, 2, 0, 1]⟩,
  ⟨3, ![0, 1, 0, 2, 0, 2]⟩,
  ⟨2, ![0, 1, 0, 2, 1, 0]⟩,
  ⟨4, ![0, 1, 0, 2, 1, 1]⟩,
  ⟨2, ![0, 1, 0, 2, 1, 2]⟩,
  ⟨1, ![0, 1, 0, 3, 0, 0]⟩,
  ⟨2, ![0, 1, 0, 3, 0, 1]⟩,
  ⟨1, ![0, 1, 0, 3, 0, 2]⟩,
  ⟨3, ![0, 1, 1, 0, 0, 0]⟩,
  ⟨3, ![0, 1, 1, 0, 0, 1]⟩,
  ⟨4, ![0, 1, 1, 0, 1, 0]⟩,
  ⟨3, ![0, 1, 1, 0, 1, 1]⟩,
  ⟨-1, ![0, 1, 1, 0, 1, 2]⟩,
  ⟨1, ![0, 1, 1, 0, 2, 0]⟩,
  ⟨-1, ![0, 1, 1, 0, 2, 2]⟩,
  ⟨9, ![0, 1, 1, 1, 0, 0]⟩,
  ⟨10, ![0, 1, 1, 1, 0, 1]⟩,
  ⟨1, ![0, 1, 1, 1, 0, 2]⟩,
  ⟨8, ![0, 1, 1, 1, 1, 0]⟩,
  ⟨7, ![0, 1, 1, 1, 1, 1]⟩,
  ⟨-1, ![0, 1, 1, 1, 1, 2]⟩,
  ⟨1, ![0, 1, 1, 1, 2, 0]⟩,
  ⟨-1, ![0, 1, 1, 1, 2, 2]⟩,
  ⟨9, ![0, 1, 1, 2, 0, 0]⟩,
  ⟨11, ![0, 1, 1, 2, 0, 1]⟩,
  ⟨2, ![0, 1, 1, 2, 0, 2]⟩,
  ⟨4, ![0, 1, 1, 2, 1, 0]⟩,
  ⟨4, ![0, 1, 1, 2, 1, 1]⟩,
  ⟨3, ![0, 1, 1, 3, 0, 0]⟩,
  ⟨4, ![0, 1, 1, 3, 0, 1]⟩,
  ⟨1, ![0, 1, 1, 3, 0, 2]⟩,
  ⟨3, ![0, 1, 2, 0, 0, 0]⟩,
  ⟨-1, ![0, 1, 2, 0, 0, 2]⟩,
  ⟨2, ![0, 1, 2, 0, 1, 0]⟩,
  ⟨-1, ![0, 1, 2, 0, 1, 1]⟩,
  ⟨-1, ![0, 1, 2, 0, 1, 2]⟩,
  ⟨9, ![0, 1, 2, 1, 0, 0]⟩,
  ⟨2, ![0, 1, 2, 1, 0, 1]⟩,
  ⟨-2, ![0, 1, 2, 1, 0, 2]⟩,
  ⟨4, ![0, 1, 2, 1, 1, 0]⟩,
  ⟨-1, ![0, 1, 2, 1, 1, 1]⟩,
  ⟨-1, ![0, 1, 2, 1, 1, 2]⟩,
  ⟨9, ![0, 1, 2, 2, 0, 0]⟩,
  ⟨4, ![0, 1, 2, 2, 0, 1]⟩,
  ⟨-1, ![0, 1, 2, 2, 0, 2]⟩,
  ⟨2, ![0, 1, 2, 2, 1, 0]⟩,
  ⟨3, ![0, 1, 2, 3, 0, 0]⟩,
  ⟨2, ![0, 1, 2, 3, 0, 1]⟩,
  ⟨1, ![0, 1, 3, 0, 0, 0]⟩,
  ⟨-1, ![0, 1, 3, 0, 0, 1]⟩,
  ⟨3, ![0, 1, 3, 1, 0, 0]⟩,
  ⟨-2, ![0, 1, 3, 1, 0, 1]⟩,
  ⟨3, ![0, 1, 3, 2, 0, 0]⟩,
  ⟨-1, ![0, 1, 3, 2, 0, 1]⟩,
  ⟨1, ![0, 1, 3, 3, 0, 0]⟩,
  ⟨1, ![0, 2, 0, 0, 0, 1]⟩,
  ⟨1, ![0, 2, 0, 0, 0, 2]⟩,
  ⟨2, ![0, 2, 0, 0, 1, 1]⟩,
  ⟨2, ![0, 2, 0, 0, 1, 2]⟩,
  ⟨1, ![0, 2, 0, 0, 2, 1]⟩,
  ⟨1, ![0, 2, 0, 0, 2, 2]⟩,
  ⟨2, ![0, 2, 0, 1, 0, 1]⟩,
  ⟨2, ![0, 2, 0, 1, 0, 2]⟩,
  ⟨2, ![0, 2, 0, 1, 1, 1]⟩,
  ⟨2, ![0, 2, 0, 1, 1, 2]⟩,
  ⟨1, ![0, 2, 0, 2, 0, 1]⟩,
  ⟨1, ![0, 2, 0, 2, 0, 2]⟩,
  ⟨2, ![0, 2, 1, 0, 0, 1]⟩,
  ⟨1, ![0, 2, 1, 0, 0, 2]⟩,
  ⟨2, ![0, 2, 1, 0, 1, 1]⟩,
  ⟨1, ![0, 2, 1, 0, 1, 2]⟩,
  ⟨4, ![0, 2, 1, 1, 0, 1]⟩,
  ⟨2, ![0, 2, 1, 1, 0, 2]⟩,
  ⟨2, ![0, 2, 1, 1, 1, 1]⟩,
  ⟨1, ![0, 2, 1, 1, 1, 2]⟩,
  ⟨2, ![0, 2, 1, 2, 0, 1]⟩,
  ⟨1, ![0, 2, 1, 2, 0, 2]⟩,
  ⟨1, ![0, 2, 2, 0, 0, 1]⟩,
  ⟨2, ![0, 2, 2, 1, 0, 1]⟩,
  ⟨1, ![0, 2, 2, 2, 0, 1]⟩,
  ⟨1, ![1, 0, 0, 0, 0, 0]⟩,
  ⟨2, ![1, 0, 0, 0, 0, 1]⟩,
  ⟨1, ![1, 0, 0, 0, 0, 2]⟩,
  ⟨2, ![1, 0, 0, 0, 1, 0]⟩,
  ⟨4, ![1, 0, 0, 0, 1, 1]⟩,
  ⟨2, ![1, 0, 0, 0, 1, 2]⟩,
  ⟨1, ![1, 0, 0, 0, 2, 0]⟩,
  ⟨2, ![1, 0, 0, 0, 2, 1]⟩,
  ⟨1, ![1, 0, 0, 0, 2, 2]⟩,
  ⟨3, ![1, 0, 0, 1, 0, 0]⟩,
  ⟨6, ![1, 0, 0, 1, 0, 1]⟩,
  ⟨3, ![1, 0, 0, 1, 0, 2]⟩,
  ⟨3, ![1, 0, 0, 1, 1, 0]⟩,
  ⟨6, ![1, 0, 0, 1, 1, 1]⟩,
  ⟨3, ![1, 0, 0, 1, 1, 2]⟩,
  ⟨3, ![1, 0, 0, 2, 0, 0]⟩,
  ⟨6, ![1, 0, 0, 2, 0, 1]⟩,
  ⟨3, ![1, 0, 0, 2, 0, 2]⟩,
  ⟨-1, ![1, 0, 0, 2, 2, 0]⟩,
  ⟨-2, ![1, 0, 0, 2, 2, 1]⟩,
  ⟨-1, ![1, 0, 0, 2, 2, 2]⟩,
  ⟨1, ![1, 0, 0, 3, 0, 0]⟩,
  ⟨2, ![1, 0, 0, 3, 0, 1]⟩,
  ⟨1, ![1, 0, 0, 3, 0, 2]⟩,
  ⟨-1, ![1, 0, 0, 3, 1, 0]⟩,
  ⟨-2, ![1, 0, 0, 3, 1, 1]⟩,
  ⟨-1, ![1, 0, 0, 3, 1, 2]⟩,
  ⟨3, ![1, 0, 1, 0, 0, 0]⟩,
  ⟨4, ![1, 0, 1, 0, 0, 1]⟩,
  ⟨1, ![1, 0, 1, 0, 0, 2]⟩,
  ⟨3, ![1, 0, 1, 0, 1, 0]⟩,
  ⟨3, ![1, 0, 1, 0, 1, 1]⟩,
  ⟨-1, ![1, 0, 1, 0, 2, 1]⟩,
  ⟨-1, ![1, 0, 1, 0, 2, 2]⟩,
  ⟨8, ![1, 0, 1, 1, 0, 0]⟩,
  ⟨10, ![1, 0, 1, 1, 0, 1]⟩,
  ⟨2, ![1, 0, 1, 1, 0, 2]⟩,
  ⟨4, ![1, 0, 1, 1, 1, 0]⟩,
  ⟨4, ![1, 0, 1, 1, 1, 1]⟩,
  ⟨7, ![1, 0, 1, 2, 0, 0]⟩,
  ⟨8, ![1, 0, 1, 2, 0, 1]⟩,
  ⟨1, ![1, 0, 1, 2, 0, 2]⟩,
  ⟨-1, ![1, 0, 1, 2, 1, 0]⟩,
  ⟨-1, ![1, 0, 1, 2, 1, 1]⟩,
  ⟨1, ![1, 0, 1, 2, 2, 1]⟩,
  ⟨1, ![1, 0, 1, 2, 2, 2]⟩,
  ⟨2, ![1, 0, 1, 3, 0, 0]⟩,
  ⟨2, ![1, 0, 1, 3, 0, 1]⟩,
  ⟨-2, ![1, 0, 1, 3, 1, 0]⟩,
  ⟨-2, ![1, 0, 1, 3, 1, 1]⟩,
  ⟨3, ![1, 0, 2, 0, 0, 0]⟩,
  ⟨2, ![1, 0, 2, 0, 0, 1]⟩,
  ⟨-1, ![1, 0, 2, 0, 1, 1]⟩,
  ⟨-1, ![1, 0, 2, 0, 2, 0]⟩,
  ⟨-1, ![1, 0, 2, 0, 2, 1]⟩,
  ⟨7, ![1, 0, 2, 1, 0, 0]⟩,
  ⟨4, ![1, 0, 2, 1, 0, 1]⟩,
  ⟨-1, ![1, 0, 2, 1, 1, 0]⟩,
  ⟨-2, ![1, 0, 2, 1, 1, 1]⟩,
  ⟨5, ![1, 0, 2, 2, 0, 0]⟩,
  ⟨2, ![1, 0, 2, 2, 0, 1]⟩,
  ⟨-2, ![1, 0, 2, 2, 1, 0]⟩,
  ⟨-1, ![1, 0, 2, 2, 1, 1]⟩,
  ⟨1, ![1, 0, 2, 2, 2, 0]⟩,
  ⟨1, ![1, 0, 2, 2, 2, 1]⟩,
  ⟨1, ![1, 0, 2, 3, 0, 0]⟩,
  ⟨-1, ![1, 0, 2, 3, 1, 0]⟩,
  ⟨1, ![1, 0, 3, 0, 0, 0]⟩,
  ⟨-1, ![1, 0, 3, 0, 1, 0]⟩,
  ⟨2, ![1, 0, 3, 1, 0, 0]⟩,
  ⟨-2, ![1, 0, 3, 1, 1, 0]⟩,
  ⟨1, ![1, 0, 3, 2, 0, 0]⟩,
  ⟨-1, ![1, 0, 3, 2, 1, 0]⟩,
  ⟨-1, ![1, 1, 0, 0, 1, 1]⟩,
  ⟨-1, ![1, 1, 0, 0, 1, 2]⟩,
  ⟨-1, ![1, 1, 0, 0, 2, 1]⟩,
  ⟨-1, ![1, 1, 0, 0, 2, 2]⟩,
  ⟨1, ![1, 1, 0, 1, 0, 0]⟩,
  ⟨2, ![1, 1, 0, 1, 0, 1]⟩,
  ⟨1, ![1, 1, 0, 1, 0, 2]⟩,
  ⟨1, ![1, 1, 0, 1, 1, 0]⟩,
  ⟨-1, ![1, 1, 0, 1, 1, 2]⟩,
  ⟨-1, ![1, 1, 0, 1, 2, 1]⟩,
  ⟨-1, ![1, 1, 0, 1, 2, 2]⟩,
  ⟨2, ![1, 1, 0, 2, 0, 0]⟩,
  ⟨4, ![1, 1, 0, 2, 0, 1]⟩,
  ⟨2, ![1, 1, 0, 2, 0, 2]⟩,
  ⟨1, ![1, 1, 0, 2, 1, 0]⟩,
  ⟨1, ![1, 1, 0, 2, 1, 1]⟩,
  ⟨1, ![1, 1, 0, 3, 0, 0]⟩,
  ⟨2, ![1, 1, 0, 3, 0, 1]⟩,
  ⟨1, ![1, 1, 0, 3, 0, 2]⟩,
  ⟨1, ![1, 1, 1, 0, 0, 0]⟩,
  ⟨1, ![1, 1, 1, 0, 0, 1]⟩,
  ⟨1, ![1, 1, 1, 0, 1, 0]⟩,
  ⟨4, ![1, 1, 1, 1, 0, 0]⟩,
  ⟨4, ![1, 1, 1, 1, 0, 1]⟩,
  ⟨2, ![1, 1, 1, 1, 1, 0]⟩,
  ⟨-2, ![1, 1, 1, 1, 1, 1]⟩,
  ⟨-2, ![1, 1, 1, 1, 1, 2]⟩,
  ⟨5, ![1, 1, 1, 2, 0, 0]⟩,
  ⟨5, ![1, 1, 1, 2, 0, 1]⟩,
  ⟨1, ![1, 1, 1, 2, 1, 0]⟩,
  ⟨-2, ![1, 1, 1, 2, 1, 1]⟩,
  ⟨-2, ![1, 1, 1, 2, 1, 2]⟩,
  ⟨2, ![1, 1, 1, 3, 0, 0]⟩,
  ⟨2, ![1, 1, 1, 3, 0, 1]⟩,
  ⟨2, ![1, 1, 2, 0, 0, 0]⟩,
  ⟨1, ![1, 1, 2, 0, 0, 1]⟩,
  ⟨1, ![1, 1, 2, 0, 1, 0]⟩,
  ⟨5, ![1, 1, 2, 1, 0, 0]⟩,
  ⟨2, ![1, 1, 2, 1, 0, 1]⟩,
  ⟨1, ![1, 1, 2, 1, 1, 0]⟩,
  ⟨-2, ![1, 1, 2, 1, 1, 1]⟩,
  ⟨4, ![1, 1, 2, 2, 0, 0]⟩,
  ⟨1, ![1, 1, 2, 2, 0, 1]⟩,
  ⟨-2, ![1, 1, 2, 2, 1, 1]⟩,
  ⟨1, ![1, 1, 2, 3, 0, 0]⟩,
  ⟨1, ![1, 1, 3, 0, 0, 0]⟩,
  ⟨2, ![1, 1, 3, 1, 0, 0]⟩,
  ⟨1, ![1, 1, 3, 2, 0, 0]⟩,
  ⟨-1, ![1, 2, 0, 0, 0, 0]⟩,
  ⟨1, ![1, 2, 0, 0, 0, 2]⟩,
  ⟨-2, ![1, 2, 0, 0, 1, 0]⟩,
  ⟨-1, ![1, 2, 0, 0, 1, 1]⟩,
  ⟨1, ![1, 2, 0, 0, 1, 2]⟩,
  ⟨-1, ![1, 2, 0, 0, 2, 0]⟩,
  ⟨-1, ![1, 2, 0, 0, 2, 1]⟩,
  ⟨-2, ![1, 2, 0, 1, 0, 0]⟩,
  ⟨2, ![1, 2, 0, 1, 0, 2]⟩,
  ⟨-2, ![1, 2, 0, 1, 1, 0]⟩,
  ⟨-1, ![1, 2, 0, 1, 1, 1]⟩,
  ⟨1, ![1, 2, 0, 1, 1, 2]⟩,
  ⟨-1, ![1, 2, 0, 2, 0, 0]⟩,
  ⟨1, ![1, 2, 0, 2, 0, 2]⟩,
  ⟨-2, ![1, 2, 1, 0, 0, 0]⟩,
  ⟨1, ![1, 2, 1, 0, 0, 1]⟩,
  ⟨1, ![1, 2, 1, 0, 0, 2]⟩,
  ⟨-2, ![1, 2, 1, 0, 1, 0]⟩,
  ⟨-4, ![1, 2, 1, 1, 0, 0]⟩,
  ⟨2, ![1, 2, 1, 1, 0, 1]⟩,
  ⟨2, ![1, 2, 1, 1, 0, 2]⟩,
  ⟨-2, ![1, 2, 1, 1, 1, 0]⟩,
  ⟨-2, ![1, 2, 1, 2, 0, 0]⟩,
  ⟨1, ![1, 2, 1, 2, 0, 1]⟩,
  ⟨1, ![1, 2, 1, 2, 0, 2]⟩,
  ⟨-1, ![1, 2, 2, 0, 0, 0]⟩,
  ⟨1, ![1, 2, 2, 0, 0, 1]⟩,
  ⟨-2, ![1, 2, 2, 1, 0, 0]⟩,
  ⟨2, ![1, 2, 2, 1, 0, 1]⟩,
  ⟨-1, ![1, 2, 2, 2, 0, 0]⟩,
  ⟨1, ![1, 2, 2, 2, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 1, 0]⟩,
  ⟨2, ![2, 0, 0, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 1, 2]⟩,
  ⟨1, ![2, 0, 0, 0, 2, 0]⟩,
  ⟨2, ![2, 0, 0, 0, 2, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 2, 2]⟩,
  ⟨2, ![2, 0, 0, 1, 1, 0]⟩,
  ⟨4, ![2, 0, 0, 1, 1, 1]⟩,
  ⟨2, ![2, 0, 0, 1, 1, 2]⟩,
  ⟨1, ![2, 0, 0, 1, 2, 0]⟩,
  ⟨2, ![2, 0, 0, 1, 2, 1]⟩,
  ⟨1, ![2, 0, 0, 1, 2, 2]⟩,
  ⟨1, ![2, 0, 0, 2, 1, 0]⟩,
  ⟨2, ![2, 0, 0, 2, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 2, 1, 2]⟩,
  ⟨2, ![2, 0, 1, 0, 1, 0]⟩,
  ⟨2, ![2, 0, 1, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 1, 0, 2, 0]⟩,
  ⟨1, ![2, 0, 1, 0, 2, 1]⟩,
  ⟨4, ![2, 0, 1, 1, 1, 0]⟩,
  ⟨4, ![2, 0, 1, 1, 1, 1]⟩,
  ⟨2, ![2, 0, 1, 2, 1, 0]⟩,
  ⟨2, ![2, 0, 1, 2, 1, 1]⟩,
  ⟨-1, ![2, 0, 1, 2, 2, 0]⟩,
  ⟨-1, ![2, 0, 1, 2, 2, 1]⟩,
  ⟨1, ![2, 0, 2, 0, 1, 0]⟩,
  ⟨2, ![2, 0, 2, 1, 1, 0]⟩,
  ⟨-1, ![2, 0, 2, 1, 2, 0]⟩,
  ⟨1, ![2, 0, 2, 2, 1, 0]⟩,
  ⟨-1, ![2, 0, 2, 2, 2, 0]⟩,
  ⟨-1, ![2, 1, 0, 0, 0, 0]⟩,
  ⟨-2, ![2, 1, 0, 0, 0, 1]⟩,
  ⟨-1, ![2, 1, 0, 0, 0, 2]⟩,
  ⟨-1, ![2, 1, 0, 0, 1, 1]⟩,
  ⟨-1, ![2, 1, 0, 0, 1, 2]⟩,
  ⟨1, ![2, 1, 0, 0, 2, 0]⟩,
  ⟨1, ![2, 1, 0, 0, 2, 1]⟩,
  ⟨-2, ![2, 1, 0, 1, 0, 0]⟩,
  ⟨-4, ![2, 1, 0, 1, 0, 1]⟩,
  ⟨-2, ![2, 1, 0, 1, 0, 2]⟩,
  ⟨1, ![2, 1, 0, 1, 1, 0]⟩,
  ⟨-1, ![2, 1, 0, 1, 1, 2]⟩,
  ⟨1, ![2, 1, 0, 1, 2, 0]⟩,
  ⟨1, ![2, 1, 0, 1, 2, 1]⟩,
  ⟨-1, ![2, 1, 0, 2, 0, 0]⟩,
  ⟨-2, ![2, 1, 0, 2, 0, 1]⟩,
  ⟨-1, ![2, 1, 0, 2, 0, 2]⟩,
  ⟨1, ![2, 1, 0, 2, 1, 0]⟩,
  ⟨1, ![2, 1, 0, 2, 1, 1]⟩,
  ⟨-2, ![2, 1, 1, 0, 0, 0]⟩,
  ⟨-2, ![2, 1, 1, 0, 0, 1]⟩,
  ⟨1, ![2, 1, 1, 0, 1, 0]⟩,
  ⟨1, ![2, 1, 1, 0, 2, 0]⟩,
  ⟨-4, ![2, 1, 1, 1, 0, 0]⟩,
  ⟨-4, ![2, 1, 1, 1, 0, 1]⟩,
  ⟨4, ![2, 1, 1, 1, 1, 0]⟩,
  ⟨2, ![2, 1, 1, 1, 1, 1]⟩,
  ⟨1, ![2, 1, 1, 1, 2, 0]⟩,
  ⟨-2, ![2, 1, 1, 2, 0, 0]⟩,
  ⟨-2, ![2, 1, 1, 2, 0, 1]⟩,
  ⟨3, ![2, 1, 1, 2, 1, 0]⟩,
  ⟨2, ![2, 1, 1, 2, 1, 1]⟩,
  ⟨-1, ![2, 1, 2, 0, 0, 0]⟩,
  ⟨1, ![2, 1, 2, 0, 1, 0]⟩,
  ⟨-2, ![2, 1, 2, 1, 0, 0]⟩,
  ⟨3, ![2, 1, 2, 1, 1, 0]⟩,
  ⟨-1, ![2, 1, 2, 2, 0, 0]⟩,
  ⟨2, ![2, 1, 2, 2, 1, 0]⟩,
  ⟨-1, ![2, 2, 0, 0, 0, 0]⟩,
  ⟨-1, ![2, 2, 0, 0, 0, 1]⟩,
  ⟨-1, ![2, 2, 0, 0, 1, 0]⟩,
  ⟨-1, ![2, 2, 0, 0, 1, 1]⟩,
  ⟨-2, ![2, 2, 0, 1, 0, 0]⟩,
  ⟨-2, ![2, 2, 0, 1, 0, 1]⟩,
  ⟨-1, ![2, 2, 0, 1, 1, 0]⟩,
  ⟨-1, ![2, 2, 0, 1, 1, 1]⟩,
  ⟨-1, ![2, 2, 0, 2, 0, 0]⟩,
  ⟨-1, ![2, 2, 0, 2, 0, 1]⟩,
  ⟨-2, ![2, 2, 1, 0, 0, 0]⟩,
  ⟨-1, ![2, 2, 1, 0, 0, 1]⟩,
  ⟨-1, ![2, 2, 1, 0, 1, 0]⟩,
  ⟨-4, ![2, 2, 1, 1, 0, 0]⟩,
  ⟨-2, ![2, 2, 1, 1, 0, 1]⟩,
  ⟨-1, ![2, 2, 1, 1, 1, 0]⟩,
  ⟨-2, ![2, 2, 1, 2, 0, 0]⟩,
  ⟨-1, ![2, 2, 1, 2, 0, 1]⟩,
  ⟨-1, ![2, 2, 2, 0, 0, 0]⟩,
  ⟨-2, ![2, 2, 2, 1, 0, 0]⟩,
  ⟨-1, ![2, 2, 2, 2, 0, 0]⟩]

def terms (j : Fin 103) : List (SectionPolynomial.Term 6) :=
  if j = 22 then row22 else
  []

end OMA.MDO4.SixSectionData

namespace OMA.MDO4.FiveSectionData

def axes (j : Fin 73) : Fin 5 ↪ Fin 13 :=
  if j = 7 then ⟨![0, 1, 3, 4, 9], by decide +kernel⟩ else
  ⟨![0, 1, 2, 3, 4], by decide +kernel⟩

private def row7 : List (SectionPolynomial.Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨2, ![0, 0, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 0, 0, 2]⟩,
  ⟨3, ![0, 0, 0, 1, 0]⟩,
  ⟨4, ![0, 0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 0, 1, 2]⟩,
  ⟨3, ![0, 0, 0, 2, 0]⟩,
  ⟨2, ![0, 0, 0, 2, 1]⟩,
  ⟨1, ![0, 0, 0, 3, 0]⟩,
  ⟨3, ![0, 0, 1, 0, 0]⟩,
  ⟨4, ![0, 0, 1, 0, 1]⟩,
  ⟨1, ![0, 0, 1, 0, 2]⟩,
  ⟨9, ![0, 0, 1, 1, 0]⟩,
  ⟨7, ![0, 0, 1, 1, 1]⟩,
  ⟨9, ![0, 0, 1, 2, 0]⟩,
  ⟨2, ![0, 0, 1, 2, 1]⟩,
  ⟨-1, ![0, 0, 1, 2, 2]⟩,
  ⟨3, ![0, 0, 1, 3, 0]⟩,
  ⟨-1, ![0, 0, 1, 3, 1]⟩,
  ⟨3, ![0, 0, 2, 0, 0]⟩,
  ⟨2, ![0, 0, 2, 0, 1]⟩,
  ⟨9, ![0, 0, 2, 1, 0]⟩,
  ⟨2, ![0, 0, 2, 1, 1]⟩,
  ⟨-1, ![0, 0, 2, 1, 2]⟩,
  ⟨9, ![0, 0, 2, 2, 0]⟩,
  ⟨-2, ![0, 0, 2, 2, 1]⟩,
  ⟨-1, ![0, 0, 2, 2, 2]⟩,
  ⟨3, ![0, 0, 2, 3, 0]⟩,
  ⟨-2, ![0, 0, 2, 3, 1]⟩,
  ⟨1, ![0, 0, 3, 0, 0]⟩,
  ⟨3, ![0, 0, 3, 1, 0]⟩,
  ⟨-1, ![0, 0, 3, 1, 1]⟩,
  ⟨3, ![0, 0, 3, 2, 0]⟩,
  ⟨-2, ![0, 0, 3, 2, 1]⟩,
  ⟨1, ![0, 0, 3, 3, 0]⟩,
  ⟨-1, ![0, 0, 3, 3, 1]⟩,
  ⟨1, ![0, 1, 0, 0, 0]⟩,
  ⟨2, ![0, 1, 0, 0, 1]⟩,
  ⟨1, ![0, 1, 0, 0, 2]⟩,
  ⟨3, ![0, 1, 0, 1, 0]⟩,
  ⟨4, ![0, 1, 0, 1, 1]⟩,
  ⟨1, ![0, 1, 0, 1, 2]⟩,
  ⟨3, ![0, 1, 0, 2, 0]⟩,
  ⟨2, ![0, 1, 0, 2, 1]⟩,
  ⟨1, ![0, 1, 0, 3, 0]⟩,
  ⟨3, ![0, 1, 1, 0, 0]⟩,
  ⟨4, ![0, 1, 1, 0, 1]⟩,
  ⟨1, ![0, 1, 1, 0, 2]⟩,
  ⟨9, ![0, 1, 1, 1, 0]⟩,
  ⟨8, ![0, 1, 1, 1, 1]⟩,
  ⟨1, ![0, 1, 1, 1, 2]⟩,
  ⟨9, ![0, 1, 1, 2, 0]⟩,
  ⟨4, ![0, 1, 1, 2, 1]⟩,
  ⟨3, ![0, 1, 1, 3, 0]⟩,
  ⟨3, ![0, 1, 2, 0, 0]⟩,
  ⟨2, ![0, 1, 2, 0, 1]⟩,
  ⟨9, ![0, 1, 2, 1, 0]⟩,
  ⟨4, ![0, 1, 2, 1, 1]⟩,
  ⟨9, ![0, 1, 2, 2, 0]⟩,
  ⟨2, ![0, 1, 2, 2, 1]⟩,
  ⟨3, ![0, 1, 2, 3, 0]⟩,
  ⟨1, ![0, 1, 3, 0, 0]⟩,
  ⟨3, ![0, 1, 3, 1, 0]⟩,
  ⟨3, ![0, 1, 3, 2, 0]⟩,
  ⟨1, ![0, 1, 3, 3, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨2, ![1, 0, 0, 0, 1]⟩,
  ⟨1, ![1, 0, 0, 0, 2]⟩,
  ⟨3, ![1, 0, 0, 1, 0]⟩,
  ⟨3, ![1, 0, 0, 1, 1]⟩,
  ⟨3, ![1, 0, 0, 2, 0]⟩,
  ⟨-1, ![1, 0, 0, 2, 2]⟩,
  ⟨1, ![1, 0, 0, 3, 0]⟩,
  ⟨-1, ![1, 0, 0, 3, 1]⟩,
  ⟨3, ![1, 0, 1, 0, 0]⟩,
  ⟨3, ![1, 0, 1, 0, 1]⟩,
  ⟨8, ![1, 0, 1, 1, 0]⟩,
  ⟨4, ![1, 0, 1, 1, 1]⟩,
  ⟨7, ![1, 0, 1, 2, 0]⟩,
  ⟨-1, ![1, 0, 1, 2, 1]⟩,
  ⟨2, ![1, 0, 1, 3, 0]⟩,
  ⟨-2, ![1, 0, 1, 3, 1]⟩,
  ⟨3, ![1, 0, 2, 0, 0]⟩,
  ⟨-1, ![1, 0, 2, 0, 2]⟩,
  ⟨7, ![1, 0, 2, 1, 0]⟩,
  ⟨-1, ![1, 0, 2, 1, 1]⟩,
  ⟨5, ![1, 0, 2, 2, 0]⟩,
  ⟨-2, ![1, 0, 2, 2, 1]⟩,
  ⟨1, ![1, 0, 2, 2, 2]⟩,
  ⟨1, ![1, 0, 2, 3, 0]⟩,
  ⟨-1, ![1, 0, 2, 3, 1]⟩,
  ⟨1, ![1, 0, 3, 0, 0]⟩,
  ⟨-1, ![1, 0, 3, 0, 1]⟩,
  ⟨2, ![1, 0, 3, 1, 0]⟩,
  ⟨-2, ![1, 0, 3, 1, 1]⟩,
  ⟨1, ![1, 0, 3, 2, 0]⟩,
  ⟨-1, ![1, 0, 3, 2, 1]⟩,
  ⟨1, ![1, 1, 0, 1, 0]⟩,
  ⟨1, ![1, 1, 0, 1, 1]⟩,
  ⟨2, ![1, 1, 0, 2, 0]⟩,
  ⟨1, ![1, 1, 0, 2, 1]⟩,
  ⟨1, ![1, 1, 0, 3, 0]⟩,
  ⟨1, ![1, 1, 1, 0, 0]⟩,
  ⟨1, ![1, 1, 1, 0, 1]⟩,
  ⟨4, ![1, 1, 1, 1, 0]⟩,
  ⟨2, ![1, 1, 1, 1, 1]⟩,
  ⟨5, ![1, 1, 1, 2, 0]⟩,
  ⟨1, ![1, 1, 1, 2, 1]⟩,
  ⟨2, ![1, 1, 1, 3, 0]⟩,
  ⟨2, ![1, 1, 2, 0, 0]⟩,
  ⟨1, ![1, 1, 2, 0, 1]⟩,
  ⟨5, ![1, 1, 2, 1, 0]⟩,
  ⟨1, ![1, 1, 2, 1, 1]⟩,
  ⟨4, ![1, 1, 2, 2, 0]⟩,
  ⟨1, ![1, 1, 2, 3, 0]⟩,
  ⟨1, ![1, 1, 3, 0, 0]⟩,
  ⟨2, ![1, 1, 3, 1, 0]⟩,
  ⟨1, ![1, 1, 3, 2, 0]⟩,
  ⟨-1, ![1, 2, 0, 0, 0]⟩,
  ⟨-2, ![1, 2, 0, 0, 1]⟩,
  ⟨-1, ![1, 2, 0, 0, 2]⟩,
  ⟨-2, ![1, 2, 0, 1, 0]⟩,
  ⟨-2, ![1, 2, 0, 1, 1]⟩,
  ⟨-1, ![1, 2, 0, 2, 0]⟩,
  ⟨-2, ![1, 2, 1, 0, 0]⟩,
  ⟨-2, ![1, 2, 1, 0, 1]⟩,
  ⟨-4, ![1, 2, 1, 1, 0]⟩,
  ⟨-2, ![1, 2, 1, 1, 1]⟩,
  ⟨-2, ![1, 2, 1, 2, 0]⟩,
  ⟨-1, ![1, 2, 2, 0, 0]⟩,
  ⟨-2, ![1, 2, 2, 1, 0]⟩,
  ⟨-1, ![1, 2, 2, 2, 0]⟩,
  ⟨1, ![2, 0, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 2]⟩,
  ⟨2, ![2, 0, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 1, 2]⟩,
  ⟨1, ![2, 0, 0, 2, 1]⟩,
  ⟨2, ![2, 0, 1, 0, 1]⟩,
  ⟨1, ![2, 0, 1, 0, 2]⟩,
  ⟨4, ![2, 0, 1, 1, 1]⟩,
  ⟨2, ![2, 0, 1, 2, 1]⟩,
  ⟨-1, ![2, 0, 1, 2, 2]⟩,
  ⟨1, ![2, 0, 2, 0, 1]⟩,
  ⟨2, ![2, 0, 2, 1, 1]⟩,
  ⟨-1, ![2, 0, 2, 1, 2]⟩,
  ⟨1, ![2, 0, 2, 2, 1]⟩,
  ⟨-1, ![2, 0, 2, 2, 2]⟩,
  ⟨-1, ![2, 1, 0, 0, 0]⟩,
  ⟨1, ![2, 1, 0, 0, 2]⟩,
  ⟨-2, ![2, 1, 0, 1, 0]⟩,
  ⟨1, ![2, 1, 0, 1, 1]⟩,
  ⟨1, ![2, 1, 0, 1, 2]⟩,
  ⟨-1, ![2, 1, 0, 2, 0]⟩,
  ⟨1, ![2, 1, 0, 2, 1]⟩,
  ⟨-2, ![2, 1, 1, 0, 0]⟩,
  ⟨1, ![2, 1, 1, 0, 1]⟩,
  ⟨1, ![2, 1, 1, 0, 2]⟩,
  ⟨-4, ![2, 1, 1, 1, 0]⟩,
  ⟨4, ![2, 1, 1, 1, 1]⟩,
  ⟨1, ![2, 1, 1, 1, 2]⟩,
  ⟨-2, ![2, 1, 1, 2, 0]⟩,
  ⟨3, ![2, 1, 1, 2, 1]⟩,
  ⟨-1, ![2, 1, 2, 0, 0]⟩,
  ⟨1, ![2, 1, 2, 0, 1]⟩,
  ⟨-2, ![2, 1, 2, 1, 0]⟩,
  ⟨3, ![2, 1, 2, 1, 1]⟩,
  ⟨-1, ![2, 1, 2, 2, 0]⟩,
  ⟨2, ![2, 1, 2, 2, 1]⟩,
  ⟨-1, ![2, 2, 0, 0, 0]⟩,
  ⟨-1, ![2, 2, 0, 0, 1]⟩,
  ⟨-2, ![2, 2, 0, 1, 0]⟩,
  ⟨-1, ![2, 2, 0, 1, 1]⟩,
  ⟨-1, ![2, 2, 0, 2, 0]⟩,
  ⟨-2, ![2, 2, 1, 0, 0]⟩,
  ⟨-1, ![2, 2, 1, 0, 1]⟩,
  ⟨-4, ![2, 2, 1, 1, 0]⟩,
  ⟨-1, ![2, 2, 1, 1, 1]⟩,
  ⟨-2, ![2, 2, 1, 2, 0]⟩,
  ⟨-1, ![2, 2, 2, 0, 0]⟩,
  ⟨-2, ![2, 2, 2, 1, 0]⟩,
  ⟨-1, ![2, 2, 2, 2, 0]⟩]

def terms (j : Fin 73) : List (SectionPolynomial.Term 5) :=
  if j = 7 then row7 else
  []

end OMA.MDO4.FiveSectionData

namespace OMA.MDO4.SparseSpecialFour

open scoped BigOperators Matrix

open SpectralOrbit (Unitary4 principal_star_budget)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open CanonicalMatrixBudget (canonicalObstruction unitary_principal_product)

open FourAxisFactors (axes signedFactor factoredPolynomial)

open SectionFactorBudget (PositiveOnBudget)

open SectionPolynomial (value)

private noncomputable abbrev cost (U : Unitary4) := ordinaryCost (weight U)

private noncomputable abbrev threshold (U : Unitary4) := -expectation (weight U) exceptional

section Formulas

variable {R : Type*} [CommRing R]

private def principalSingletonPair (a b c : R) : R := a^2*c+(1+a)*(1+b+c)-a*b*c

private def twoSingletonsPair (b c d : R) : R := (1+b)*(1+c)+d-b*c*d

private def shiftedSingletons (a b c d : R) : R :=
  let T := twoSingletonsPair b c d
  ((1+b)*(1+c)+d)*twoSingletonsPair b (c+a) d +
    a*(c*T+d*(c*(b-c)+b+1+d*(1+(b-1)*c))+a*d*T)

end Formulas

private theorem principalSingletonPair_pos (U : Unitary4) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a*cost U 0+b*cost U 3+c*cost U 9 < threshold U) : 0 < principalSingletonPair a b c := by
  have hp := FiveChamberCosts.dcf_nonneg U ha hb hc h
  change 0 ≤ b+c-a*b*c at hp
  unfold principalSingletonPair
  nlinarith only [hp, ha, mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg (sq_nonneg a) hc]

private theorem twoSingletonsPair_pos (U : Unitary4) (r : Fin 24) {b c d : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : b*cost U (ContactOrbitData.axis r 3)+c*cost U (ContactOrbitData.axis r 4)+
      d*cost U (ContactOrbitData.axis r 9) < threshold U) : 0 < twoSingletonsPair b c d := by
  let V := BudgetSymmetry.stabilizerUnitary r U
  have hV : b*cost V 3+c*cost V 4+d*cost V 9 < threshold V := by
    simpa only [V, cost, threshold, BudgetSymmetry.ordinaryCost_stabilizer,
      BudgetSymmetry.exceptional_stabilizer] using h
  have hp := FiveChamberCosts.ccf_pos V hd hb hc (by linarith only [hV])
  unfold FiveChamberCosts.crossed at hp
  unfold twoSingletonsPair
  nlinarith only [hp]

private theorem shiftedSingletons_ordered_pos {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcb : c ≤ b) (hT : 0 < twoSingletonsPair b c d)
    (hT' : 0 < twoSingletonsPair b (c+a) d) : 0 < shiftedSingletons a b c d := by
  have hdiff := sub_nonneg.mpr hcb
  have hsmall : 0 ≤ 1+(b-1)*c := by
    by_cases h : 1 ≤ b
    · have hp : 0 ≤ b-1 := sub_nonneg.mpr h
      positivity
    · have hle : c ≤ 1 := hcb.trans (le_of_lt (lt_of_not_ge h))
      nlinarith only [hle, mul_nonneg hb hc]
  unfold shiftedSingletons
  positivity

private theorem shiftedSingletons_pos (U : Unitary4) {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcost : a*cost U 0+b*cost U 3+c*cost U 4+d*cost U 9 < threshold U) :
    0 < shiftedSingletons a b c d := by
  have h0 : b*cost U 3+c*cost U 4+d*cost U 9 < threshold U := by
    linarith only [hcost, mul_nonneg ha (ordinaryCost_nonneg U 0)]
  have hT := twoSingletonsPair_pos U 0 hb hc hd h0
  have hcost' : a*cost U 0+b*cost U 3+c*cost U 4+d*cost U 9 < 2*canonicalObstruction (weight U) := by
    dsimp only [canonicalObstruction]
    linarith only [hcost]
  obtain ⟨hleft, hright⟩ := CanonicalCrossedBudget.unitary_shifted_ccf U a b c d ha hb hc hd hcost'
  have hL : 0 < twoSingletonsPair b (c+a) d := by
    unfold twoSingletonsPair
    nlinarith only [hleft]
  have hR : 0 < twoSingletonsPair c (b+a) d := by
    unfold twoSingletonsPair
    nlinarith only [hright]
  rcases le_total c b with hcb | hbc
  · exact shiftedSingletons_ordered_pos ha hb hc hd hcb hT hL
  · rw [show shiftedSingletons a b c d = shiftedSingletons a c b d by simp only [shiftedSingletons, twoSingletonsPair]; ring]
    refine shiftedSingletons_ordered_pos ha hc hb hd hbc ?_ hR
    simpa only [twoSingletonsPair, mul_comm c b, mul_comm (1+c) (1+b)] using hT

private theorem signed14 (U : Unitary4) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i*cost U (axes 4 i)) < threshold U) :
    0 < signedFactor 4 (x 0) (x 1) (x 2) (x 3) := by
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have hc : 0 ≤ c := hx 2
  have hd : 0 ≤ d := hx 3
  have hm (i : Fin 13) : 0 ≤ cost U i := ordinaryCost_nonneg U i
  rw [Fin.sum_univ_four] at hcost
  change a*cost U (axes 4 0)+b*cost U (axes 4 1)+c*cost U (axes 4 2)+d*cost U (axes 4 3) < threshold U at hcost
  change 0 < signedFactor 4 a b c d
  exact shiftedSingletons_pos U ha hb hc hd hcost

theorem factored14 (U : Unitary4) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i*cost U (axes 4 i)) < threshold U) :
    0 < factoredPolynomial 4 (x 0) (x 1) (x 2) (x 3) :=
  mul_pos (FourAxisFactors.positiveFactor_pos 4 (hx 0) (hx 1) (hx 2) (hx 3))
    (signed14 U x hx hcost)

private theorem powers_at_literal (a b c d : ℕ) :
    let p : Fin 4 → ℕ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.elim0 : Fin 0 → ℕ))))
    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem rowValue14 (x : Fin 4 → ℝ) : value x (FourSectionData.terms 14) =
    factoredPolynomial 4 (x 0) (x 1) (x 2) (x 3) := by
  simp [OMA.MDO4.FourAxisFactors.factoredPolynomial, OMA.MDO4.FourAxisFactors.positiveFactor, OMA.MDO4.FourAxisFactors.signedFactor, OMA.MDO4.FourAxisFactors.threePrincipalsSingleton, OMA.MDO4.FourAxisFactors.twoPrincipalsTwoPairs, OMA.MDO4.FourAxisFactors.shiftedSingletons, OMA.MDO4.FourAxisFactors.singletonTwoPairs, OMA.MDO4.FourAxisFactors.principalTriple, OMA.MDO4.FourAxisFactors.principalSingletonPair, OMA.MDO4.FourAxisFactors.principalTwoPairs, OMA.MDO4.FourAxisFactors.twoSingletonsPair]
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_four, powers_at_literal]
  ring

theorem row14 : PositiveOnBudget (FourSectionData.axes 14) (FourSectionData.terms 14) := by
  intro U x hx hc
  have hAxes : FourSectionData.axes 14 = axes 4 := by
    apply Function.Embedding.ext
    decide +kernel
  rw [hAxes] at hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, rowValue14]
  exact factored14 U x hx hc

private theorem powers_at_three (a b c : ℕ) :
    let p : Fin 3 → ℕ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.elim0 : Fin 0 → ℕ)))
    p 0 = a ∧ p 1 = b ∧ p 2 = c := ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
private theorem tripleValue8 (x : Fin 3 → ℝ) : value x (TripleSectionData.terms 8) = (1+(x 1))*(1+(x 1)+(x 2))*principalSingletonPair (x 0) (x 1) (x 2) := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_three, powers_at_three,
    principalSingletonPair, twoSingletonsPair]
  ring

theorem triple8 : PositiveOnBudget (TripleSectionData.axes 8) (TripleSectionData.terms 8) := by
  intro U x hx hcost
  let a := x 0
  let b := x 1
  let c := x 2
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have hc : 0 ≤ c := hx 2
  rw [Fin.sum_univ_three] at hcost
  change a*cost U 0+b*cost U 3+c*cost U 9 < threshold U at hcost
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, tripleValue8]
  change 0 < (1+b)*(1+b+c)*principalSingletonPair a b c
  have h := principalSingletonPair_pos U ha hb hc hcost
  positivity

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
private theorem tripleValue15 (x : Fin 3 → ℝ) : value x (TripleSectionData.terms 15) = (1+(x 0))*(1+(x 1))*((x 0)*(x 1)+(x 0)+(x 1)+(x 2)+1)*twoSingletonsPair (x 0) (x 1) (x 2) := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_three, powers_at_three,
    principalSingletonPair, twoSingletonsPair]
  ring

theorem triple15 : PositiveOnBudget (TripleSectionData.axes 15) (TripleSectionData.terms 15) := by
  intro U x hx hcost
  let a := x 0
  let b := x 1
  let c := x 2
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have hc : 0 ≤ c := hx 2
  rw [Fin.sum_univ_three] at hcost
  change a*cost U 3+b*cost U 4+c*cost U 9 < threshold U at hcost
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, tripleValue15]
  change 0 < (1+a)*(1+b)*(a*b+a+b+c+1)*twoSingletonsPair a b c
  have h := twoSingletonsPair_pos U 0 ha hb hc hcost
  positivity

end OMA.MDO4.SparseSpecialFour

namespace OMA.MDO4.FiveSectionProjection

open scoped BigOperators

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open SectionPolynomial (value polynomial)

open FiveSectionData (axes terms)

private def ccf {R : Type*} [CommRing R] (a b d : R) : R :=
  (1+a)*(1+b)+d*(1-a*b)

private theorem ccf_pos (U : Unitary4) {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hcost : a*ordinaryCost (weight U) 3 + b*ordinaryCost (weight U) 4 +
      d*ordinaryCost (weight U) 9 < -expectation (weight U) exceptional) :
    0 < ccf a b d := by
  have ht := ThreeAxisPositivity.mixedFactor_pos U 4 a b d ha hb hd hcost
  change 0 < a*b+a+b+d+1-a*b*d at ht
  unfold ccf
  nlinarith only [ht]

private theorem powers_at_literal (a b c d f : ℕ) :
    let p : Fin 5 → ℕ :=
      Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons f (Fin.elim0 : Fin 0 → ℕ)))))
    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d ∧ p 4 = f :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private def principalCoefficient {R : Type*} [CommRing R] (u v p f : R) : R :=
  (p+2-u-v)*f^2 + (p*(4-2*u-v)+v*(2-u-v)+2)*f + (u+v)*(1+v+p)

private def twoPrincipals {R : Type*} [CommRing R] (a b c d f : R) : R :=
  let r := a*b
  let u := 1-r
  let v := c+d
  let p := c*d
  let K := 1+v+p
  let W := K+f
  let T := ccf c d f
  K*(W*(T+r*(v-r))+a*principalCoefficient u v p f+a^2*f*T) + b*(p+v+u)*W^2

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 24000 in
private theorem value_row7 {R : Type*} [CommRing R] (x : Fin 5 → R) :
    value x (terms 7) = twoPrincipals (x 0) (x 1) (x 2) (x 3) (x 4) := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal]
  simp only [twoPrincipals, principalCoefficient, ccf]
  ring

private theorem twoPrincipals_face (a c d f : ℝ) :
    twoPrincipals a 0 c d f = FourAxisFactors.factoredPolynomial 4 a c d f := by
  simp [OMA.MDO4.FourAxisFactors.factoredPolynomial, OMA.MDO4.FourAxisFactors.positiveFactor, OMA.MDO4.FourAxisFactors.signedFactor, OMA.MDO4.FourAxisFactors.threePrincipalsSingleton, OMA.MDO4.FourAxisFactors.twoPrincipalsTwoPairs, OMA.MDO4.FourAxisFactors.shiftedSingletons, OMA.MDO4.FourAxisFactors.singletonTwoPairs, OMA.MDO4.FourAxisFactors.principalTriple, OMA.MDO4.FourAxisFactors.principalSingletonPair, OMA.MDO4.FourAxisFactors.principalTwoPairs, OMA.MDO4.FourAxisFactors.twoSingletonsPair]
  simp only [twoPrincipals, principalCoefficient, ccf]
  ring

private theorem twoPrincipals_pos {a b c d f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hu : 0 < 1-a*b) (hT : 0 < ccf c d f)
    (hscaled : 0 < ccf (c/(1-a*b)) (d/(1-a*b)) (f/(1-a*b)))
    (hface : 0 < twoPrincipals a 0 c d f) : 0 < twoPrincipals a b c d f := by
  let r := a*b
  let u := 1-r
  let v := c+d
  let p := c*d
  let K := 1+v+p
  let W := K+f
  let T := ccf c d f
  let L := T+r*(v-r)
  let Xi := f*(2*p+v+f)-K
  have hr : 0 ≤ r := mul_nonneg ha hb
  have hu' : 0 < u := hu
  have hrel : u+r=1 := by dsimp [u]; ring
  have hu1 : u ≤ 1 := by linarith only [hr, hrel]
  have hv : 0 ≤ v := add_nonneg hc hd
  have hp : 0 ≤ p := mul_nonneg hc hd
  have hK : 0 < K := by dsimp only [K]; positivity
  have hW : 0 < W := add_pos_of_pos_of_nonneg hK hf
  have hLid : L-u^3*ccf (c/u) (d/u) (f/u) =
      (1-u)*p+(2-u-u^2)*(v+u)+(1-u^2)*f := by
    dsimp only [L, T, ccf, p, v]
    rw [show r = 1-u by linarith only [hrel]]
    field_simp [hu'.ne']
    ring
  have hu2 : 0 ≤ 1-u^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu1) (show 0 ≤ 1+u by positivity)]
  have hrema : 0 ≤ (1-u)*p+(2-u-u^2)*(v+u)+(1-u^2)*f := by
    have hA : 0 ≤ 1-u := sub_nonneg.mpr hu1
    have hB : 0 ≤ 2-u-u^2 := by linarith only [hA,hu2]
    positivity
  have hL : 0 < L := by
    have h : 0 < ccf (c/u) (d/u) (f/u) := hscaled
    linarith only [hLid, hrema, mul_pos (pow_pos hu' 3) h]
  have hpos_of_G (hG : 0 ≤ principalCoefficient u v p f) : 0 < twoPrincipals a b c d f := by
    change 0 < K*(W*L+a*principalCoefficient u v p f+a^2*f*T) + b*(p+v+u)*W^2
    have hT' : 0 < T := hT
    positivity
  by_cases hXi : Xi ≤ 0
  · apply hpos_of_G
    have hid : principalCoefficient u v p f + v*Xi =
        (p+2-u)*f^2+(p*(4-2*u+v)+v*(2-u)+2)*f+u*K := by
      dsimp only [principalCoefficient, Xi, K]
      ring
    have hrhs : 0 ≤ (p+2-u)*f^2+(p*(4-2*u+v)+v*(2-u)+2)*f+u*K := by
      have hp1 : 0 ≤ p+2-u := by linarith only [hp,hu1]
      have hp2 : 0 ≤ 4-2*u+v := by linarith only [hv,hu1]
      have hp3 : 0 ≤ 2-u := by linarith only [hu1]
      positivity
    nlinarith only [hid, hrhs, mul_nonpos_of_nonneg_of_nonpos hv hXi]
  by_cases hvr : v ≤ r
  · apply hpos_of_G
    have hc1 : 0 ≤ 2-u-v := by linarith only [hrel,hvr]
    have hc2 : 0 ≤ p+2-u-v := by linarith only [hc1,hp]
    have hc3 : 0 ≤ 4-2*u-v := by linarith only [hc1,hu1]
    have hk' : 0 < 1+v+p := hK
    unfold principalCoefficient
    positivity
  have hdiff : twoPrincipals a b c d f - twoPrincipals a 0 c d f =
      K*(W*(r*(v-r))+a*(r*Xi))+b*(p+v+u)*W^2 := by
    dsimp only [twoPrincipals, principalCoefficient, ccf, Xi, K, W, r, u, v, p]
    ring
  have hdiff₀ : 0 ≤ twoPrincipals a b c d f - twoPrincipals a 0 c d f := by
    have hvr₀ : 0 ≤ v-r := sub_nonneg.mpr (lt_of_not_ge hvr).le
    have hXi₀ : 0 ≤ Xi := (lt_of_not_ge hXi).le
    rw [hdiff]
    positivity
  linarith only [hface, hdiff₀]

private theorem axes_row7 : ∀ i : Fin 5, axes 7 i = (![0, 1, 3, 4, 9] : Fin 5 → Fin 13) i := by
  decide +kernel

theorem compress_principal_pair (U : Unitary4) {a b E : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hE : 0 ≤ E)
    (hcost : a*ordinaryCost (weight U) 0+b*ordinaryCost (weight U) 1+E <
      -expectation (weight U) exceptional) :
    0 < 1-a*b ∧ a*ordinaryCost (weight U) 0+E/(1-a*b) <
      -expectation (weight U) exceptional := by
  let m := ordinaryCost (weight U)
  let τ := CanonicalMatrixBudget.canonicalObstruction (weight U)
  have hm (i : Fin 13) : 0 ≤ m i := ordinaryCost_nonneg U i
  have hsum : a*m 0+b*m 1+E < 2*τ := by
    dsimp only [τ, CanonicalMatrixBudget.canonicalObstruction]
    linarith only [hcost]
  have hτ : 0 < τ := by
    linarith only [hsum, mul_nonneg ha (hm 0), mul_nonneg hb (hm 1), hE]
  have hAB : τ^2 ≤ m 0*m 1 :=
    CanonicalMatrixBudget.unitary_principal_product U 1 2 (by decide) (by decide) (by decide) hτ.le
  have hA : 0 < m 0 := by
    rcases (hm 0).eq_or_lt with hz | hp
    · rw [← hz, zero_mul] at hAB
      nlinarith only [hAB, sq_pos_of_pos hτ]
    · exact hp
  have hcomp : 0 < 1-a*b ∧ a*m 0+E/(1-a*b) < 2*τ := by
    simpa using SpectralOrbit.compress_principal_budget (c := 0) hτ hA ha hb (le_refl 0) hE
      hAB hAB (by simpa using hsum)
  refine ⟨hcomp.1, ?_⟩
  have h := hcomp.2
  dsimp only [τ, CanonicalMatrixBudget.canonicalObstruction] at h
  linarith only [h]

theorem evaluate_pos_two_principals_ccf (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i * ordinaryCost (weight U) (axes 7 i)) <
      -expectation (weight U) exceptional) :
    0 < SectionBudget.evaluate x (polynomial (terms 7)) := by
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let f := x 4
  let m := ordinaryCost (weight U)
  let E := c*m 3+d*m 4+f*m 9
  have hm (i : Fin 13) : 0 ≤ m i := ordinaryCost_nonneg U i
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have hc : 0 ≤ c := hx 2
  have hd : 0 ≤ d := hx 3
  have hf : 0 ≤ f := hx 4
  have hE : 0 ≤ E := add_nonneg (add_nonneg (mul_nonneg hc (hm 3)) (mul_nonneg hd (hm 4)))
    (mul_nonneg hf (hm 9))
  simp only [Fin.sum_univ_five, axes_row7] at hcost
  change a*m 0+b*m 1+c*m 3+d*m 4+f*m 9 < -expectation (weight U) exceptional at hcost
  have hsum : a*m 0+b*m 1+E < -expectation (weight U) exceptional := by
    dsimp only [E]
    linarith only [hcost]
  have haCost := mul_nonneg ha (hm 0)
  have hbCost := mul_nonneg hb (hm 1)
  have hcomp := compress_principal_pair U ha hb hE hsum
  let u := 1-a*b
  have hu : 0 < u := hcomp.1
  have hT : 0 < ccf c d f := ccf_pos U hc hd hf (by linarith only [hcost, haCost, hbCost])
  have hScaled : 0 < ccf (c/u) (d/u) (f/u) := by
    apply ccf_pos U (div_nonneg hc hu.le) (div_nonneg hd hu.le) (div_nonneg hf hu.le)
    have hval : c/u*m 3+d/u*m 4+f/u*m 9 = E/u := by dsimp only [E]; ring
    rw [hval]
    linarith only [hcomp.2, haCost]
  have hface : 0 < twoPrincipals a 0 c d f := by
    rw [twoPrincipals_face]
    let y : Fin 4 → ℝ := ![a,c,d,f]
    have hy : ∀ i, 0 ≤ y i := by
      intro i
      fin_cases i
      · exact ha
      · exact hc
      · exact hd
      · exact hf
    apply SparseSpecialFour.factored14 U y hy
    rw [Fin.sum_univ_four]
    change a*m 0+c*m 3+d*m 4+f*m 9 < -expectation (weight U) exceptional
    linarith only [hcost,hbCost]
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, value_row7]
  exact twoPrincipals_pos ha hb hc hd hf hu hT hScaled hface

end OMA.MDO4.FiveSectionProjection

namespace OMA.MDO4.PackedSignCertificate

open scoped BigOperators Polynomial

private def base (w : ℕ) : ℕ := 2^(w+1)

private def midpoint (w : ℕ) : ℕ := 2^w

private theorem midpoint_lt (w : ℕ) : midpoint w < base w := by
  rw [base,midpoint,pow_succ]
  have h := Nat.two_pow_pos w
  omega

private def mask (w n : ℕ) : ℕ := ((1 <<< ((w+1)*n))-1)/(base w-1)*midpoint w

private def packed (b n : ℕ) (a : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range n, a i*b^i

private theorem mask_eq_packed (w n : ℕ) : mask w n = packed (base w) n (fun _ => midpoint w) := by
  have hb : 1 < base w := (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans_lt (midpoint_lt w)
  have h : (∑ i ∈ Finset.range n, (base w)^i) * (base w-1) = (base w)^n-1 :=
    geom_sum_mul_of_one_le hb.le n
  rw [mask, Nat.shiftLeft_eq, one_mul, pow_mul, ← show base w = 2^(w+1) from rfl,
    ← Nat.eq_div_of_mul_eq_left (by omega) h, packed, Finset.sum_mul]
  simp only [mul_comm]

private theorem packed_succ (b n : ℕ) (a : ℕ → ℕ) :
    packed b (n+1) a = b*packed b n (a ∘ Nat.succ)+a 0 := by
  rw [packed, Finset.sum_range_succ', packed, Finset.mul_sum]
  simp only [pow_zero,mul_one,Function.comp_apply,pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem packed_testBit (w n : ℕ) (a : ℕ → ℕ) (ha : ∀ i, a i < base w)
    (j : ℕ) (hj : j < n) :
    (packed (base w) n a).testBit ((w+1)*j+w) = (a j).testBit w := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    rw [packed_succ,base,Nat.testBit_two_pow_mul_add _ (ha 0)]
    cases j with
    | zero => simp
    | succ j =>
      have h : (w+1)*(j+1)+w ≥ w+1 := by simp only [Nat.mul_succ]; omega
      have he : (w+1)*(j+1)+w-(w+1) = (w+1)*j+w := by simp only [Nat.mul_succ]; omega
      rw [if_neg (not_lt_of_ge h),he]
      exact ih (a ∘ Nat.succ) (fun i => ha (i+1)) j (by omega)

def checkValue (w n : ℕ) (v : ℤ) : Bool :=
  let m := mask w n
  let shifted := v+(m : ℤ)
  decide (0 ≤ shifted) && decide (shifted.toNat &&& m = m)

theorem nonneg_coeff_of_check (w n : ℕ) (p : Polynomial ℤ) (hd : p.natDegree < n)
    (hc : ∀ j, |p.coeff j| < (midpoint w : ℤ))
    (hcheck : checkValue w n (p.eval (base w : ℤ)) = true) (j : ℕ) : 0 ≤ p.coeff j := by
  by_cases hj : j < n
  · let a : ℕ → ℕ := fun i => (p.coeff i+(midpoint w : ℤ)).toNat
    have ha (i : ℕ) : (a i : ℤ) = p.coeff i+(midpoint w : ℤ) :=
      Int.toNat_of_nonneg (by linarith only [(abs_lt.mp (hc i)).1])
    have hb (i : ℕ) : a i < base w := by
      have h : (base w : ℤ) = 2*(midpoint w : ℤ) := by simp only [base,midpoint,pow_succ,Nat.cast_mul,Nat.cast_pow]; ring
      have hp := (abs_lt.mp (hc i)).2
      exact_mod_cast (by rw [ha,h]; linarith only [hp] : (a i : ℤ) < (base w : ℤ))
    simp only [checkValue,Bool.and_eq_true,decide_eq_true_eq] at hcheck
    have hvalue : (p.eval (base w : ℤ)+(mask w n : ℤ)).toNat = packed (base w) n a := by
      apply Int.ofNat_inj.mp
      rw [Int.toNat_of_nonneg hcheck.1,mask_eq_packed,Polynomial.eval_eq_sum_range' hd]
      simp only [packed, Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,ha,add_mul,Finset.sum_add_distrib]
    have hbit := congrArg (fun m : ℕ => m.testBit ((w+1)*j+w)) hcheck.2
    rw [Nat.testBit_land,hvalue,mask_eq_packed,packed_testBit w n a hb j hj,
      packed_testBit w n _ (fun _ => midpoint_lt w) j hj] at hbit
    change (Nat.testBit (a j) w && Nat.testBit (2^w) w) = Nat.testBit (2^w) w at hbit
    rw [Nat.testBit_two_pow_self,Bool.and_true] at hbit
    have he : midpoint w ≤ a j := by
      by_contra! hn
      have ht := Nat.testBit_lt_two_pow hn
      rw [ht] at hbit
      contradiction
    have ht : (midpoint w : ℤ) ≤ a j := by exact_mod_cast he
    rw [ha] at ht
    linarith only [ht]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j)]

private def address : {s : ℕ} → (Fin s → ℕ) → (Fin s → ℕ) → ℕ
  | 0, _, _ => 0
  | _s+1, d, a => a 0+(d 0+1)*address (d ∘ Fin.succ) (a ∘ Fin.succ)

private def slots : {s : ℕ} → (Fin s → ℕ) → ℕ
  | 0, _ => 1
  | _s+1, d => (d 0+1)*slots (d ∘ Fin.succ)

private theorem slots_pos {s : ℕ} (d : Fin s → ℕ) : 0 < slots d := by
  induction s with
  | zero => exact Nat.zero_lt_one
  | succ s ih => exact Nat.mul_pos (by omega : 0 < d 0+1) (ih (d ∘ Fin.succ))

private theorem address_lt {s : ℕ} (d a : Fin s → ℕ) (h : ∀ i, a i ≤ d i) : address d a < slots d := by
  induction s with
  | zero => exact Nat.zero_lt_one
  | succ s ih =>
    have ht := ih (d ∘ Fin.succ) (a ∘ Fin.succ) (fun i => h i.succ)
    change a 0+(d 0+1)*address (d ∘ Fin.succ) (a ∘ Fin.succ) < (d 0+1)*slots (d ∘ Fin.succ)
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt ht))
    rw [Nat.mul_succ]
    linarith only [h 0]

private theorem address_injective {s : ℕ} (d a b : Fin s → ℕ) (ha : ∀ i, a i ≤ d i)
    (hb : ∀ i, b i ≤ d i) (he : address d a = address d b) : a = b := by
  induction s with
  | zero => funext i; exact Fin.elim0 i
  | succ s ih =>
    simp only [address] at he
    have h0 : a 0 = b 0 := by
      have hh := congrArg (· % (d 0+1)) he
      simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (ha 0)),
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hb 0))] using hh
    have ht : address (d ∘ Fin.succ) (a ∘ Fin.succ) = address (d ∘ Fin.succ) (b ∘ Fin.succ) := by
      rw [h0] at he
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_left_cancel he)
    have ih' := ih (d ∘ Fin.succ) (a ∘ Fin.succ) (b ∘ Fin.succ) (fun i => ha i.succ) (fun i => hb i.succ) ht
    funext i
    exact Fin.cases h0 (fun j => congrFun ih' j) i

private theorem address_zero {s : ℕ} (d : Fin s → ℕ) : address d (fun _ => 0) = 0 := by
  induction s with
  | zero => rfl
  | succ s ih => simp [address,Function.comp_def,ih]

def place {s : ℕ} (d : Fin s → ℕ) (i : Fin s) : ℕ := address d (fun j => if j = i then 1 else 0)

private theorem place_zero {s : ℕ} (d : Fin (s+1) → ℕ) : place d 0 = 1 := by
  simp [place,address,Function.comp_def,address_zero]

private theorem place_succ {s : ℕ} (d : Fin (s+1) → ℕ) (i : Fin s) :
    place d i.succ = (d 0+1)*place (d ∘ Fin.succ) i := by
  simp [place,address,Function.comp_def,(Fin.succ_ne_zero i).symm]

private theorem address_eq_sum {s : ℕ} (d a : Fin s → ℕ) : address d a = ∑ i, a i*place d i := by
  induction s with
  | zero => simp [address]
  | succ s ih =>
    rw [address,Fin.sum_univ_succ,place_zero,mul_one,ih,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [place_succ]
    simp only [Function.comp_def]
    ring

private noncomputable def encode {s : ℕ} (d : Fin s → ℕ) :
    MvPolynomial (Fin s) ℤ →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.X^(place d i))

private theorem encode_sum {s : ℕ} (d : Fin s → ℕ) (p : MvPolynomial (Fin s) ℤ) :
    encode d p = ∑ a ∈ p.support, Polynomial.monomial (address d a) (p.coeff a) := by
  conv_lhs => rw [p.as_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [encode,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [← pow_mul,Finset.prod_pow_eq_pow_sum,address_eq_sum,Nat.mul_comm,
    Polynomial.C_mul_X_pow_eq_monomial]

private theorem eval_encode {s : ℕ} (d : Fin s → ℕ) (p : MvPolynomial (Fin s) ℤ) (b : ℤ) :
    (encode d p).eval b = MvPolynomial.eval (fun i => b^(place d i)) p := by
  rw [encode_sum,Polynomial.eval_finsetSum,MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro m _
  simp only [Polynomial.eval_monomial,address_eq_sum,← pow_mul,Finset.prod_pow_eq_pow_sum,Nat.mul_comm]

private theorem coeff_encode {s : ℕ} (d : Fin s → ℕ) (p : MvPolynomial (Fin s) ℤ)
    (hd : ∀ i, p.degreeOf i ≤ d i) {m : Fin s →₀ ℕ} (hm : m ∈ p.support) :
    (encode d p).coeff (address d m) = p.coeff m := by
  rw [encode_sum,Polynomial.finsetSum_coeff,Finset.sum_eq_single m]
  · exact Polynomial.coeff_monomial_same _ _
  · intro n hn hnm
    apply Polynomial.coeff_monomial_of_ne
    intro h
    apply hnm
    exact DFunLike.coe_injective (address_injective d n m
      (fun i => MvPolynomial.degreeOf_le_iff.mp (hd i) n hn)
      (fun i => MvPolynomial.degreeOf_le_iff.mp (hd i) m hm) h.symm)
  · intro h; exact (h hm).elim

private theorem coeff_encode_zero {s : ℕ} (d : Fin s → ℕ) (p : MvPolynomial (Fin s) ℤ) (j : ℕ)
    (h : ¬ ∃ m ∈ p.support, address d m = j) : (encode d p).coeff j = 0 := by
  rw [encode_sum,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro m hm
  exact Polynomial.coeff_monomial_of_ne _ (fun h' => h ⟨m,hm,h'.symm⟩)

private theorem encode_degree {s : ℕ} (d : Fin s → ℕ) (p : MvPolynomial (Fin s) ℤ)
    (hd : ∀ i, p.degreeOf i ≤ d i) : (encode d p).natDegree < slots d := by
  have h : (encode d p).natDegree ≤ slots d-1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    apply coeff_encode_zero
    rintro ⟨m,hm,rfl⟩
    have ht := address_lt d m (fun i => MvPolynomial.degreeOf_le_iff.mp (hd i) m hm)
    omega
  have := slots_pos d
  omega

private theorem encoded_coeff_bound {s : ℕ} (d : Fin s → ℕ) (p : MvPolynomial (Fin s) ℤ)
    (hd : ∀ i, p.degreeOf i ≤ d i) {b : ℤ} (hb : 0 < b) (hc : ∀ m, |p.coeff m| < b)
    (j : ℕ) : |(encode d p).coeff j| < b := by
  by_cases h : ∃ m ∈ p.support, address d m = j
  · obtain ⟨a,ha,rfl⟩ := h
    rw [coeff_encode d p hd ha]
    exact hc a
  · rw [coeff_encode_zero d p j h,abs_zero]
    exact hb

def checkBox {s : ℕ} (d : Fin s → ℕ) (w : ℕ) (evalAt : (Fin s → ℤ) → ℤ) : Bool :=
  checkValue w (slots d) (evalAt (fun i => ((1 : ℕ) <<< ((w+1)*place d i) : ℕ)))

theorem nonneg_coeff_of_box {s : ℕ} (d : Fin s → ℕ) (w : ℕ) (p : MvPolynomial (Fin s) ℤ)
    (hd : ∀ i, p.degreeOf i ≤ d i) (hc : ∀ m, |p.coeff m| < (2:ℤ)^w)
    (hcheck : checkBox d w (fun x => MvPolynomial.eval x p) = true) (m : Fin s →₀ ℕ) : 0 ≤ p.coeff m := by
  by_cases hm : m ∈ p.support
  · have hcheck' : checkValue w (slots d) ((encode d p).eval (base w : ℤ)) = true := by
      rw [eval_encode]
      simpa only [checkBox,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul,base] using hcheck
    have hb : 0 < (midpoint w : ℤ) := by exact_mod_cast (Nat.two_pow_pos w)
    have hc' (m : Fin s →₀ ℕ) : |p.coeff m| < (midpoint w : ℤ) := by
      simpa only [midpoint,Nat.cast_pow,Nat.cast_ofNat] using hc m
    rw [← coeff_encode d p hd hm]
    exact nonneg_coeff_of_check w _ _ (encode_degree d p hd) (encoded_coeff_bound d p hd hb hc') hcheck' _
  · rw [MvPolynomial.notMem_support_iff.mp hm]

end OMA.MDO4.PackedSignCertificate

namespace OMA.MDO4.SectionExpression

open MvPolynomial PolynomialBounds SectionPolynomial

variable {s : ℕ}

inductive Expr (s : ℕ)
  | table (l : List (Term s))
  | add (a b : Expr s)
  | mul (a b : Expr s)
  | neg (a : Expr s)

namespace Expr

def value {R : Type*} [CommRing R] : Expr s → (Fin s → R) → R
  | .table l, x => SectionPolynomial.value x l
  | .add a b, x => a.value x + b.value x
  | .mul a b, x => a.value x * b.value x
  | .neg a, x => -a.value x

private noncomputable def poly : Expr s → MvPolynomial (Fin s) ℤ
  | .table l => polynomial l
  | .add a b => a.poly + b.poly
  | .mul a b => a.poly * b.poly
  | .neg a => -a.poly

private def bound : Expr s → ℕ
  | .table l => mass l
  | .add a b => a.bound + b.bound
  | .mul a b => a.bound * b.bound
  | .neg a => a.bound

private def deg (i : Fin s) : Expr s → ℕ
  | .table l => SectionFactorization.exponentBound i l
  | .add a b => max (a.deg i) (b.deg i)
  | .mul a b => a.deg i + b.deg i
  | .neg a => a.deg i

private theorem size (a : Expr s) : Majorized a.poly a.bound := by
  induction a with
  | table l => exact majorized_polynomial l
  | add a b ha hb => exact PolynomialBounds.add ha hb
  | mul a b ha hb => exact PolynomialBounds.mul ha hb
  | neg a ha => exact PolynomialBounds.neg ha

private theorem degree (i : Fin s) (a : Expr s) : a.poly.degreeOf i ≤ a.deg i := by
  induction a with
  | table l => exact SectionFactorization.degree_le_exponentBound i l
  | add a b ha hb => exact (degreeOf_add_le i _ _).trans (max_le_max ha hb)
  | mul a b ha hb => exact (degreeOf_mul_le i _ _).trans (Nat.add_le_add ha hb)
  | neg a ha => simpa only [poly, deg, degreeOf_neg] using ha

private theorem eval₂_poly {R : Type*} [CommRing R] (x : Fin s → R) (a : Expr s) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) x a.poly = a.value x := by
  induction a with
  | table l => exact eval₂_polynomial x l
  | add a b ha hb => simp only [poly, value, map_add, ha, hb]
  | mul a b ha hb => simp only [poly, value, map_mul, ha, hb]
  | neg a ha => simp only [poly, value, map_neg, ha]

private theorem eval_poly (x : Fin s → ℤ) (a : Expr s) :
    MvPolynomial.eval x a.poly = a.value x := by
  induction a with
  | table l => exact eval_polynomial x l
  | add a b ha hb => simp only [poly, value, map_add, ha, hb]
  | mul a b ha hb => simp only [poly, value, map_mul, ha, hb]
  | neg a ha => simp only [poly, value, map_neg, ha]

end Expr

private def base (a b : Expr s) : ℤ := ((a.bound + b.bound + 1 : ℕ) : ℤ)

def check (d : ℕ) (a b : Expr s) : Bool :=
  let x := fun i : Fin s => (base a b)^((d+1)^i.val)
  decide (∀ i, a.deg i ≤ d ∧ b.deg i ≤ d) && decide (a.value x = b.value x)

theorem value_eq_of_check {R : Type*} [CommRing R] (d : ℕ) (a b : Expr s)
    (h : check d a b = true) (x : Fin s → R) : a.value x = b.value x := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd, hv⟩ := h
  have he : a.poly = b.poly := by
    apply KroneckerCertificate.eq_of_kronecker_eval_eq d _ _ (b := base a b)
    · dsimp only [base]
      positivity
    · exact fun i => (a.degree i).trans (hd i).1
    · exact fun i => (b.degree i).trans (hd i).2
    · intro m
      have hm := (abs_sub _ _).trans (add_le_add (abs_coeff_le a.size m) (abs_coeff_le b.size m))
      exact hm.trans_lt (by simp [base])
    · simpa only [Expr.eval_poly] using hv
  rw [← Expr.eval₂_poly, ← Expr.eval₂_poly, he]

def checkNonnegativeAt (d : Fin s → ℕ) (w : ℕ) (e : Expr s) : Bool :=
  decide (e.bound < 2^w) && (decide (∀ i, e.deg i ≤ d i) && PackedSignCertificate.checkBox d w e.value)

private theorem coeff_nonneg_of_box_test (d : Fin s → ℕ) (w : ℕ) (e : Expr s)
    (hw : e.bound < 2^w) (hd : ∀ i, e.deg i ≤ d i) (he : PackedSignCertificate.checkBox d w e.value = true)
    (m : Fin s →₀ ℕ) : 0 ≤ e.poly.coeff m := by
  have hc (m : Fin s →₀ ℕ) : |e.poly.coeff m| < (2:ℤ)^w :=
    (abs_coeff_le e.size m).trans_lt (by exact_mod_cast hw)
  exact PackedSignCertificate.nonneg_coeff_of_box d w e.poly (fun i => (e.degree i).trans (hd i)) hc
    (by simpa only [Expr.eval_poly] using he) m

private theorem coeff_nonneg_of_checkAt (d : Fin s → ℕ) (w : ℕ) (e : Expr s)
    (h : checkNonnegativeAt d w e = true) (m : Fin s →₀ ℕ) : 0 ≤ e.poly.coeff m := by
  simp only [checkNonnegativeAt,Bool.and_eq_true,decide_eq_true_eq] at h
  exact coeff_nonneg_of_box_test d w e h.1 h.2.1 h.2.2 m

private theorem nonneg_of_nonneg_coeff (e : Expr s) (h : ∀ m, 0 ≤ e.poly.coeff m)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ e.value x := by
  rw [← Expr.eval₂_poly,e.poly.as_sum,map_sum]
  apply Finset.sum_nonneg
  intro m _
  simp only [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Int.coe_castRingHom]
  exact mul_nonneg (by exact_mod_cast h m)
    (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _)

theorem nonneg_of_checkNonnegativeAt (d : Fin s → ℕ) (w : ℕ) (e : Expr s)
    (h : checkNonnegativeAt d w e = true) (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ e.value x :=
  nonneg_of_nonneg_coeff e (coeff_nonneg_of_checkAt d w e h) x hx

end OMA.MDO4.SectionExpression

namespace OMA.MDO4.FiveChamberCertificate

open scoped BigOperators

open SectionExpression (Expr)

open SectionPolynomial (Term value value_nonneg)

variable {s n : ℕ}

def constant (c : ℤ) : Expr s := .table [⟨c, fun _ => 0⟩]

def coordinate (i : Fin s) : Expr s := .table [⟨1, fun j => if j = i then 1 else 0⟩]

def sub (a b : Expr s) : Expr s := .add a (.neg b)

@[simp] theorem constant_value {R : Type*} [CommRing R] (x : Fin s → R) (c : ℤ) :
    (constant c : Expr s).value x = (c : R) := by simp [constant, Expr.value, value]

@[simp] theorem coordinate_value {R : Type*} [CommRing R] (x : Fin s → R) (i : Fin s) :
    (coordinate i).value x = x i := by
  simp [coordinate, Expr.value, value]

@[simp] theorem sub_value {R : Type*} [CommRing R] (a b : Expr s) (x : Fin s → R) :
    (sub a b).value x = a.value x-b.value x := by simp [sub, Expr.value, sub_eq_add_neg]

end OMA.MDO4.FiveChamberCertificate

namespace OMA.MDO4.SectionEmbedding

open scoped BigOperators

open SectionPolynomial (Term value polynomial eval₂_polynomial)

open SectionFactorBudget (PositiveOnBudget)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open BudgetSymmetry (stabilizerUnitary exceptional_stabilizer ordinaryCost_stabilizer)

variable {m n : ℕ}

private def extendPowers (f : Fin m → Fin n) (a : Fin m → ℕ) (j : Fin n) : ℕ :=
  ∑ i, if f i = j then a i else 0

private theorem extend_at (f : Fin m → Fin n) (hf : Function.Injective f) (a : Fin m → ℕ) (j : Fin m) :
    extendPowers f a (f j) = a j := by simp [extendPowers, hf.eq_iff]

private theorem extend_outside (f : Fin m ↪ Fin n) (a : Fin m → ℕ) (j : Fin n)
    (h : j ∉ Finset.univ.map f) : extendPowers f a j = 0 := by
  have hne (i : Fin m) : f i ≠ j := fun hi => h (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  simp [extendPowers, hne]

def liftTable (f : Fin m → Fin n) (l : List (Term m)) : List (Term n) :=
  l.map fun t => ⟨t.coefficient, extendPowers f t.powers⟩

private theorem prod_lift {R : Type*} [CommRing R] (e : Fin m ↪ Fin n) (x : Fin n → R) (a : Fin m → ℕ) :
    (∏ j, x j ^ extendPowers e a j) = ∏ i, x (e i) ^ a i := by
  let g := fun j => x j ^ extendPowers e a j
  calc
    (∏ j, g j) = ∏ j ∈ Finset.univ.map e, g j := by
      apply Eq.symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro j _ hj
      simp [g, extend_outside e a j hj]
    _ = _ := by simp only [Finset.prod_map, g, extend_at e e.injective]

theorem value_lift {R : Type*} [CommRing R] (f : Fin m → Fin n) (hf : Function.Injective f)
    (l : List (Term m)) (x : Fin n → R) : value x (liftTable f l) = value (x ∘ f) l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    let e : Fin m ↪ Fin n := ⟨f,hf⟩
    change (t.coefficient : R)*(∏ j, x j^extendPowers e t.powers j) + value x (liftTable f l) =
      (t.coefficient : R)*(∏ i, x (e i)^t.powers i) + value (x ∘ f) l
    rw [prod_lift e x t.powers, ih]

theorem restrict_budget (U : SpectralOrbit.Unitary4) (r : Fin 24) (small : Fin m ↪ Fin 13)
    (large : Fin n ↪ Fin 13) (f : Fin m ↪ Fin n) (haxes : ∀ i, ContactOrbitData.axis r (small i) = large (f i))
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (large i)) < -expectation (weight U) exceptional) :
    (∑ i, (x ∘ f) i * ordinaryCost (weight (stabilizerUnitary r U)) (small i)) <
      -expectation (weight (stabilizerUnitary r U)) exceptional := by
  rw [exceptional_stabilizer]
  simp only [ordinaryCost_stabilizer, haxes, Function.comp_apply]
  apply lt_of_le_of_lt _ hc
  let F := fun i => x i * ordinaryCost (weight U) (large i)
  change (∑ i, F (f i)) ≤ ∑ i, F i
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ =>
    mul_nonneg (hx i) (ordinaryCost_nonneg U _))

theorem positive_lift (r : Fin 24) (small : Fin m ↪ Fin 13) (large : Fin n ↪ Fin 13)
    (f : Fin m → Fin n) (hf : Function.Injective f) (haxes : ∀ i, ContactOrbitData.axis r (small i) = large (f i))
    (l : List (Term m)) (h : PositiveOnBudget small l) : PositiveOnBudget large (liftTable f l) := by
  intro U x hx hc
  let e : Fin m ↪ Fin n := ⟨f,hf⟩
  have hh := h (stabilizerUnitary r U) (x ∘ f) (fun i => hx (f i))
    (restrict_budget U r small large e haxes x hx hc)
  rw [SectionBudget.evaluate, eval₂_polynomial, value_lift f hf]
  simpa only [SectionBudget.evaluate, eval₂_polynomial] using hh

end OMA.MDO4.SectionEmbedding

namespace OMA.MDO4.FiveChamberGenerators

open scoped BigOperators Matrix

open SectionExpression (Expr)

open FiveChamberCertificate (constant coordinate sub)

open BlockGapCoordinates (ordinaryCost expectation exceptional)

open SpectralOrbit (Unitary4)

open SectionPolynomial (Term value)

open SectionFactorBudget (PositiveOnBudget)

open SectionEmbedding (restrict_budget liftTable)

open ContactOrbitData (axis)

open BudgetSymmetry (stabilizerUnitary)

variable {s m : ℕ}

def dcfLabels : Fin 3 ↪ Fin 13 := ⟨![0,3,9], by decide +kernel⟩

def ccfLabels : Fin 3 ↪ Fin 13 := ⟨![9,3,4], by decide +kernel⟩

def dcf (f : Fin 3 → Fin s) : Expr s :=
  sub (.add (coordinate (f 1)) (coordinate (f 2)))
    (.mul (.mul (coordinate (f 0)) (coordinate (f 1))) (coordinate (f 2)))

def crossed (f : Fin 3 → Fin s) : Expr s :=
  let a := coordinate (f 0)
  let b := coordinate (f 1)
  let c := coordinate (f 2)
  let one := constant 1
  .add (.mul (.add one b) (.add one c)) (.mul a (sub one (.mul b c)))

@[simp] theorem dcf_value (f : Fin 3 → Fin s) (x : Fin s → ℝ) :
    (dcf f).value x = FiveChamberCosts.joint (x (f 0)) (x (f 1)) (x (f 2)) := by
  simp [dcf, Expr.value, FiveChamberCosts.joint]

@[simp] theorem crossed_value (f : Fin 3 → Fin s) (x : Fin s → ℝ) :
    (crossed f).value x = FiveChamberCosts.crossed (x (f 0)) (x (f 1)) (x (f 2)) := by
  simp [crossed, Expr.value, FiveChamberCosts.crossed]

theorem dcf_nonneg (U : Unitary4) (axes : Fin s ↪ Fin 13) (r : Fin 24)
    (f : Fin 3 ↪ Fin s) (hf : ∀ i, axis r (dcfLabels i) = axes (f i))
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    0 ≤ (dcf f).value x := by
  have h := restrict_budget U r dcfLabels axes f hf x hx hc
  rw [Fin.sum_univ_three] at h
  rw [dcf_value]
  exact FiveChamberCosts.dcf_nonneg (stabilizerUnitary r U) (hx _) (hx _) (hx _) h

theorem ccf_pos (U : Unitary4) (axes : Fin s ↪ Fin 13) (r : Fin 24)
    (f : Fin 3 ↪ Fin s) (hf : ∀ i, axis r (ccfLabels i) = axes (f i))
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    0 < (crossed f).value x := by
  have h := restrict_budget U r ccfLabels axes f hf x hx hc
  rw [Fin.sum_univ_three] at h
  rw [crossed_value]
  exact FiveChamberCosts.ccf_pos (stabilizerUnitary r U) (hx _) (hx _) (hx _) h

theorem lift_pos (U : Unitary4) (r : Fin 24) (lower : Fin m ↪ Fin 13) (upper : Fin s ↪ Fin 13)
    (f : Fin m → Fin s) (hf : Function.Injective f) (haxes : ∀ i, axis r (lower i) = upper (f i))
    (g : List (Term m)) (hg : PositiveOnBudget lower g)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (upper i)) < -expectation (weight U) exceptional) :
    0 < (Expr.table (liftTable f g)).value x := by
  have hp := SectionEmbedding.positive_lift r lower upper f hf haxes g hg U x hx hc
  simpa only [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, Expr.value] using hp

end OMA.MDO4.FiveChamberGenerators

namespace OMA.MDO4.CompactCoefficientExpressions

open scoped BigOperators

open SectionPolynomial (Term value)

open SectionExpression (Expr)

variable {s : ℕ}

private def mulTerm (a b : Term s) : Term s :=
  ⟨a.coefficient * b.coefficient, fun i => a.powers i + b.powers i⟩

private def mul (a b : List (Term s)) : List (Term s) :=
  a.flatMap fun t => b.map (mulTerm t)

private def negTerm (a : Term s) : Term s := ⟨-a.coefficient, a.powers⟩

def terms : Expr s → List (Term s)
  | .table l => l
  | .add a b => terms a ++ terms b
  | .mul a b => mul (terms a) (terms b)
  | .neg a => (terms a).map negTerm

section

variable {R : Type*} [CommRing R]

private def termValue (x : Fin s → R) (t : Term s) : R :=
  (t.coefficient : R) * ∏ i, x i ^ t.powers i

private theorem value_append (x : Fin s → R) (a b : List (Term s)) :
    value x (a ++ b) = value x a + value x b := by
  induction a with
  | nil => simp [value]
  | cons t a ih => simp only [List.cons_append, value, ih, add_assoc]

private theorem term_mul (x : Fin s → R) (a b : Term s) :
    termValue x (mulTerm a b) = termValue x a * termValue x b := by
  simp only [termValue, mulTerm, Int.cast_mul, pow_add, Finset.prod_mul_distrib]
  ring

private theorem value_row (x : Fin s → R) (a : Term s) (b : List (Term s)) :
    value x (b.map (mulTerm a)) = termValue x a * value x b := by
  induction b with
  | nil => simp [value]
  | cons t b ih =>
    change termValue x (mulTerm a t) + value x (b.map (mulTerm a)) =
      termValue x a * (termValue x t + value x b)
    rw [term_mul, ih, mul_add]

private theorem value_mul (x : Fin s → R) (a b : List (Term s)) :
    value x (mul a b) = value x a * value x b := by
  induction a with
  | nil => simp [mul, value]
  | cons t a ih =>
    change value x (b.map (mulTerm t) ++ mul a b) = (termValue x t + value x a) * value x b
    rw [value_append, value_row, ih, add_mul]

private theorem value_neg (x : Fin s → R) (l : List (Term s)) :
    value x (l.map negTerm) = -value x l := by
  induction l with
  | nil => simp [value]
  | cons t l ih =>
    change termValue x (negTerm t) + value x (l.map negTerm) = -(termValue x t + value x l)
    simp [termValue, negTerm, ih, add_comm]

@[simp] theorem value_terms (e : Expr s) (x : Fin s → R) : value x (terms e) = e.value x := by
  induction e <;> simp [terms, Expr.value, value_append, value_mul, value_neg, *]

end

end OMA.MDO4.CompactCoefficientExpressions

namespace OMA.MDO4.FiveFractionalBudget

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open CanonicalMatrixBudget (canonicalObstruction unitary_dcf)

open CanonicalCrossedBudget (unitary_dcf_other_singleton)

noncomputable section

private abbrev cost (U : Unitary4) := ordinaryCost (weight U)

private abbrev limit (U : Unitary4) := -expectation (weight U) exceptional

def singletonTotal {R : Type*} [CommRing R] (g : Fin 3) (b c : R) : R :=
  if g = 0 then b else if g = 1 then c else b+c

def spectralDff {R : Type*} [CommRing R] (a d e : R) : R :=
  1+a+(1+a+a^2)*(d+e)+(1+a-2*a^2)*d*e

private theorem singletonTotal_nonneg (g : Fin 3) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ singletonTotal g b c := by
  fin_cases g
  · exact hb
  · exact hc
  · exact add_nonneg hb hc

private theorem singleton_witness (U : Unitary4) (g : Fin 3) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ Y : ℝ, 0 ≤ Y ∧
      canonicalObstruction (weight U) ≤ Real.sqrt (cost U 0)*(Y+Real.sqrt (cost U 9)) ∧
      singletonTotal g b c*Y^2 ≤ b*cost U 3+c*cost U 4 := by
  have h3 := Real.sq_sqrt (ordinaryCost_nonneg U 3)
  have h4 := Real.sq_sqrt (ordinaryCost_nonneg U 4)
  fin_cases g
  · refine ⟨Real.sqrt (cost U 3), Real.sqrt_nonneg _, unitary_dcf U, ?_⟩
    change b*(Real.sqrt (cost U 3))^2 ≤ _
    rw [h3]
    exact le_add_of_nonneg_right (mul_nonneg hc (ordinaryCost_nonneg U 4))
  · refine ⟨Real.sqrt (cost U 4), Real.sqrt_nonneg _, unitary_dcf_other_singleton U, ?_⟩
    change c*(Real.sqrt (cost U 4))^2 ≤ _
    rw [h4]
    exact le_add_of_nonneg_left (mul_nonneg hb (ordinaryCost_nonneg U 3))
  · rcases le_total (cost U 3) (cost U 4) with hh | hh
    · refine ⟨Real.sqrt (cost U 3), Real.sqrt_nonneg _, unitary_dcf U, ?_⟩
      change (b+c)*(Real.sqrt (cost U 3))^2 ≤ _
      rw [h3]
      nlinarith only [mul_le_mul_of_nonneg_left hh hc]
    · refine ⟨Real.sqrt (cost U 4), Real.sqrt_nonneg _, unitary_dcf_other_singleton U, ?_⟩
      change (b+c)*(Real.sqrt (cost U 4))^2 ≤ _
      rw [h4]
      nlinarith only [mul_le_mul_of_nonneg_left hh hb]

private theorem reserve (U : Unitary4) {a s d e Y : ℝ} {θ : ℝ}
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hd : 0 ≤ d) (he : 0 ≤ e) (hY : 0 ≤ Y)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hV : 0 < s+θ*d)
    (hroot : canonicalObstruction (weight U) ≤ Real.sqrt (cost U 0)*(Y+Real.sqrt (cost U 9)))
    (h : a*cost U 0+s*Y^2+d*cost U 9+e*cost U 10 < limit U) :
    let u := 1-a*(s*(θ*d)/(s+θ*d))
    0 < u ∧ a*cost U 0+((1-θ)*d/u)*cost U 9+(e/u)*cost U 10 < limit U := by
  let τ := canonicalObstruction (weight U)
  let A := Real.sqrt (cost U 0)
  let F := Real.sqrt (cost U 9)
  let G := Real.sqrt (cost U 10)
  have hA := Real.sqrt_nonneg (cost U 0)
  have hF := Real.sqrt_nonneg (cost U 9)
  have hm₀ : A^2 = cost U 0 := Real.sq_sqrt (ordinaryCost_nonneg U 0)
  have hm₁ : F^2 = cost U 9 := Real.sq_sqrt (ordinaryCost_nonneg U 9)
  have hm₂ : G^2 = cost U 10 := Real.sq_sqrt (ordinaryCost_nonneg U 10)
  have hcost : a*A^2+s*Y^2+d*F^2+e*G^2 < 2*τ := by
    rw [hm₀,hm₁,hm₂]
    dsimp only [τ, canonicalObstruction]
    linarith only [h]
  have hτ : 0 < τ := by
    have hn : 0 ≤ a*A^2+s*Y^2+d*F^2+e*G^2 := by positivity
    linarith only [hcost,hn]
  have hA' : 0 < A := by
    rcases (show 0 ≤ A from hA).eq_or_lt with hz | hz
    · have hr : τ ≤ A*(Y+F) := hroot
      rw [← hz, zero_mul] at hr
      linarith only [hτ,hr]
    · exact hz
  let paid := s*(θ*d)/(s+θ*d)
  let R := s*Y^2+(θ*d)*F^2
  let S := ((1-θ)*d)*F^2+e*G^2
  have hpaid : 0 ≤ paid := div_nonneg (mul_nonneg hs (mul_nonneg hθ hd)) hV.le
  have hreserve : paid*τ^2 ≤ A^2*R :=
    SpectralOrbit.harmonic_root_budget hτ.le hA hY hF hs (mul_nonneg hθ hd) hV hroot
  have hθc : 0 ≤ 1-θ := sub_nonneg.mpr hθ1
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hsum : a*A^2+R+S < 2*τ := by dsimp only [R,S]; linarith only [hcost]
  obtain ⟨hu,hpart⟩ := SpectralOrbit.compress_by_mass_bound (sq_pos_of_pos hA')
    ha hpaid hS hreserve hsum
  let u := 1-a*paid
  have heq : (((1-θ)*d)/u)*cost U 9+(e/u)*cost U 10 = S/u := by
    rw [← hm₁, ← hm₂]
    dsimp only [S]
    ring
  have hfinal : a*cost U 0+(((1-θ)*d)/u)*cost U 9+(e/u)*cost U 10 < limit U := by
    rw [add_assoc, heq, ← hm₀]
    dsimp only [τ, canonicalObstruction] at hpart
    linarith only [hpart]
  exact ⟨hu,hfinal⟩

private theorem collapsed (U : Unitary4) (g : Fin 3) {a b c d e : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a*cost U 0+b*cost U 3+c*cost U 4+d*cost U 9+e*cost U 10 < limit U) :
    ∃ Y : ℝ, 0 ≤ Y ∧
      canonicalObstruction (weight U) ≤ Real.sqrt (cost U 0)*(Y+Real.sqrt (cost U 9)) ∧
      a*cost U 0+singletonTotal g b c*Y^2+d*cost U 9+e*cost U 10 < limit U := by
  obtain ⟨Y,hY,hroot,hbound⟩ := singleton_witness U g hb hc
  exact ⟨Y,hY,hroot,by linarith only [h,hbound]⟩

theorem merged_nonneg (U : Unitary4) (g : Fin 3) {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : a*cost U 0+b*cost U 3+c*cost U 4+d*cost U 9+e*cost U 10 < limit U) :
    0 ≤ FiveChamberCosts.joint a (singletonTotal g b c) d := by
  let s := singletonTotal g b c
  have hs : 0 ≤ s := singletonTotal_nonneg g hb hc
  by_cases hV : 0 < s+d
  · obtain ⟨Y,hY,hroot,hcost⟩ := collapsed U g hb hc h
    obtain ⟨hu,_⟩ := reserve U ha hs hd he hY (θ := 1) (by norm_num) (le_refl 1)
      (by simpa using hV) hroot hcost
    simp only [one_mul] at hu
    have hr : (s+d)*(1-a*(s*d/(s+d))) = FiveChamberCosts.joint a s d := by
      unfold FiveChamberCosts.joint
      field_simp [hV.ne']
    rw [← hr]
    exact (mul_pos hV hu).le
  · have hs0 : s = 0 := by linarith only [hs,hd,hV]
    have hd0 : d = 0 := by linarith only [hs,hd,hV]
    change 0 ≤ FiveChamberCosts.joint a s d
    simp [FiveChamberCosts.joint,hs0,hd0]

theorem shifted_pos (U : Unitary4) {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : a*cost U 0+b*cost U 3+c*cost U 4+d*cost U 9+e*cost U 10 < limit U) :
    0 < FiveChamberCosts.crossed d b (c+a) ∧ 0 < FiveChamberCosts.crossed d c (b+a) := by
  apply CanonicalCrossedBudget.unitary_shifted_ccf U a b c d ha hb hc hd
  unfold canonicalObstruction
  linarith only [h,mul_nonneg he (ordinaryCost_nonneg U 10)]

end

end OMA.MDO4.FiveFractionalBudget

namespace OMA.MDO4.SixChamberMergedCosts

open scoped BigOperators Matrix

open SectionExpression (Expr)

open FiveChamberCertificate (constant coordinate sub)

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost expectation exceptional)

open BudgetSymmetry (stabilizerUnitary)

variable {s : ℕ}

def labels : Fin 4 ↪ Fin 13 := ⟨![0,3,4,9], by decide +kernel⟩

def merged (f : Fin 4 → Fin s) : Expr s :=
  let s := .add (coordinate (f 1)) (coordinate (f 2))
  let d := coordinate (f 3)
  sub (.add s d) (.mul (.mul (coordinate (f 0)) s) d)

def shifted (flip : Bool) (f : Fin 4 → Fin s) : Expr s :=
  let a := coordinate (f 0)
  let b := coordinate (f (if flip then 2 else 1))
  let c := coordinate (f (if flip then 1 else 2))
  let e := coordinate (f 3)
  let one := constant 1
  .add (.mul (.add one b) (.add one (.add c a))) (.mul e (sub one (.mul b (.add c a))))

private theorem restrict_cost (U : Unitary4) (axes : Fin s ↪ Fin 13) (r : Fin 24)
    (f : Fin 4 ↪ Fin s) (hmap : ∀ i, ContactOrbitData.axis r (labels i) = axes (f i))
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    let V := stabilizerUnitary r U
    x (f 0)*ordinaryCost (weight V) 0+x (f 1)*ordinaryCost (weight V) 3+
      x (f 2)*ordinaryCost (weight V) 4+x (f 3)*ordinaryCost (weight V) 9 <
        -expectation (weight V) exceptional := by
  have h := SectionEmbedding.restrict_budget U r labels axes f hmap x hx hc
  rw [Fin.sum_univ_four] at h
  exact h

theorem merged_nonneg (U : Unitary4) (axes : Fin s ↪ Fin 13) (r : Fin 24)
    (f : Fin 4 ↪ Fin s) (hmap : ∀ i, ContactOrbitData.axis r (labels i) = axes (f i))
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    0 ≤ (merged f).value x := by
  have h := restrict_cost U axes r f hmap x hx hc
  have hp := FiveFractionalBudget.merged_nonneg (stabilizerUnitary r U) 2
    (hx (f 0)) (hx (f 1)) (hx (f 2)) (hx (f 3)) (le_refl (0 : ℝ))
    (by simpa only [zero_mul, add_zero] using h)
  simpa [merged, Expr.value, FiveChamberCosts.joint,
    FiveFractionalBudget.singletonTotal] using hp

theorem shifted_pos (U : Unitary4) (flip : Bool) (axes : Fin s ↪ Fin 13) (r : Fin 24)
    (f : Fin 4 ↪ Fin s) (hmap : ∀ i, ContactOrbitData.axis r (labels i) = axes (f i))
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    0 < (shifted flip f).value x := by
  have h := restrict_cost U axes r f hmap x hx hc
  obtain ⟨h₁,h₂⟩ := FiveFractionalBudget.shifted_pos (stabilizerUnitary r U)
    (hx (f 0)) (hx (f 1)) (hx (f 2)) (hx (f 3)) (le_refl (0 : ℝ))
    (by simpa only [zero_mul, add_zero] using h)
  cases flip
  · simpa [shifted, Expr.value, FiveChamberCosts.crossed] using h₁
  · simpa [shifted, Expr.value, FiveChamberCosts.crossed] using h₂

end OMA.MDO4.SixChamberMergedCosts

namespace OMA.MDO4.CFFScalar

noncomputable section

private def front (x y z w : ℝ) : ℝ := max |x-z| |y-w|

private def back (x y z w : ℝ) : ℝ := max |x-w| |y-z|

private theorem front_le_back {x y z w : ℝ} (hxy : x ≤ y) (hzw : z ≤ w) :
    front x y z w ≤ back x y z w := by
  unfold front back
  have hA := abs_le.mp (le_max_left |x-w| |y-z|)
  have hB := abs_le.mp (le_max_right |x-w| |y-z|)
  exact max_le (abs_le.mpr ⟨by linarith only [hA.1,hzw], by linarith only [hB.2,hxy]⟩)
    (abs_le.mpr ⟨by linarith only [hA.1,hxy], by linarith only [hB.2,hzw]⟩)

set_option maxHeartbeats 1200000 in
private theorem sqrt_gap_ordered {x y z w : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hxy : x ≤ y) (hzw : z ≤ w) (hprod : x*y ≤ z*w) :
    (Real.sqrt (x*y) - Real.sqrt (z*w))^2 ≤ 2*front x y z w*back x y z w := by
  let m := front x y z w
  let n := back x y z w
  have hm : 0 ≤ m := (abs_nonneg _).trans (le_max_left _ _)
  have hn₀ : m ≤ n := front_le_back hxy hzw
  have hy := hx.trans hxy
  have hw := hz.trans hzw
  have hZ : |x-z| ≤ m := le_max_left _ _
  have hW : |y-w| ≤ m := le_max_right _ _
  have hzn : z ≤ x+m := by linarith only [(abs_le.mp hZ).1]
  have hwn : w ≤ y+m := by linarith only [(abs_le.mp hW).1]
  let L := y-x
  have hL : 0 ≤ L := sub_nonneg.mpr hxy
  let A := Real.sqrt (x*y)
  let B := Real.sqrt (z*w)
  have hA := Real.sqrt_nonneg (x*y)
  have hBA : A ≤ B := Real.sqrt_le_sqrt hprod
  have hA2 : A^2 = x*y := Real.sq_sqrt (mul_nonneg hx hy)
  have hB2 : B^2 = z*w := Real.sq_sqrt (mul_nonneg hz hw)
  change (A-B)^2 ≤ 2*m*n
  by_cases hwy : y ≤ w
  · have hN : |x-w| ≤ n := le_max_left _ _
    have hLn : L ≤ n := by dsimp only [L]; linarith only [(abs_le.mp hN).1,hwy]
    let T := Real.sqrt (m*(m+L))
    have hT : 0 ≤ T := Real.sqrt_nonneg _
    have hT2 : T^2 = m*(m+L) := Real.sq_sqrt (by positivity)
    have hAT : (m*x)^2 ≤ (A*T)^2 := by
      rw [mul_pow m, mul_pow A, hA2, hT2]
      have h₁ := mul_le_mul_of_nonneg_left hxy (mul_nonneg hx (sq_nonneg m))
      have h₂ := mul_nonneg (mul_nonneg (mul_nonneg hx hy) hm) hL
      nlinarith only [h₁,h₂]
    have hAT' : m*x ≤ A*T := (sq_le_sq₀ (mul_nonneg hm hx) (mul_nonneg hA hT)).mp hAT
    have hB_bound : B^2 ≤ (A+T)^2 := by
      have h := mul_le_mul hzn hwn hw (add_nonneg hx hm)
      dsimp only [L] at hT2
      nlinarith only [h,hAT',hA2,hB2,hT2]
    have hgap := (sq_le_sq₀ (sub_nonneg.mpr hBA) hT).mpr
      (sub_le_iff_le_add.mpr (by
        rw [add_comm]
        exact (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg hA hT)).mp hB_bound))
    have hTn := mul_le_mul_of_nonneg_left (add_le_add hn₀ hLn) hm
    nlinarith only [hgap,hTn,hT2]
  · have hN : |y-z| ≤ n := le_max_right _ _
    have hLn : L ≤ 2*n := by dsimp only [L]; linarith only [(abs_le.mp hN).2,hzn,hn₀]
    by_cases hm0 : m = 0
    · have he : x = z := abs_eq_zero.mp (le_antisymm (hm0 ▸ hZ) (abs_nonneg _)) |> sub_eq_zero.mp
      have he' : y = w := abs_eq_zero.mp (le_antisymm (hm0 ▸ hW) (abs_nonneg _)) |> sub_eq_zero.mp
      have hAB : A = B := by simp only [A,B,he,he']
      simp [hAB,hm0]
    have hXm : 0 < x+m := add_pos_of_nonneg_of_pos hx (lt_of_le_of_ne hm (Ne.symm hm0))
    let R := Real.sqrt (x+m)
    let Q := Real.sqrt x
    let Y := Real.sqrt y
    have hR := Real.sqrt_nonneg (x+m)
    have hQ := Real.sqrt_nonneg x
    have hY := Real.sqrt_nonneg y
    have hQR : Q ≤ R := Real.sqrt_le_sqrt (le_add_of_nonneg_right hm)
    have hR2 : R^2 = x+m := Real.sq_sqrt hXm.le
    have hQ2 : Q^2 = x := Real.sq_sqrt hx
    have hY2 : Y^2 = y := Real.sq_sqrt hy
    have hAQ : A = Q*Y := Real.sqrt_mul hx _
    have hBR : B ≤ R*Y := by
      have hb := Real.sqrt_le_sqrt (mul_le_mul hzn (le_of_not_ge hwy) hw hXm.le)
      rwa [Real.sqrt_mul hXm.le] at hb
    have hRR : R*(R-Q) ≤ m := by
      nlinarith only [hR2,hQ2,mul_nonneg hQ (sub_nonneg.mpr hQR)]
    have hRR2 := (sq_le_sq₀ (mul_nonneg hR (sub_nonneg.mpr hQR)) hm).mpr hRR
    have hgap : (B-A)^2 ≤ ((R-Q)*Y)^2 := by
      refine (sq_le_sq₀ (sub_nonneg.mpr hBA) (mul_nonneg (sub_nonneg.mpr hQR) hY)).mpr ?_
      nlinarith only [hBR,hAQ]
    have hbudget : m^2*y ≤ (x+m)*(2*m*n) := by
      have h₁ := mul_le_mul_of_nonneg_right hn₀ (mul_nonneg hm hx)
      have h₂ := mul_le_mul_of_nonneg_left hLn (sq_nonneg m)
      have h₃ := mul_nonneg hx (sq_nonneg m)
      dsimp only [L] at h₂
      nlinarith only [h₁,h₂,h₃]
    have hgap' := mul_le_mul_of_nonneg_left hgap hXm.le
    have hRR2' := mul_le_mul_of_nonneg_right hRR2 hy
    rw [mul_pow, hR2] at hRR2'
    have hgoal : (x+m)*(A-B)^2 ≤ (x+m)*(2*m*n) := by
      rw [mul_pow, hY2] at hgap'
      nlinarith only [hgap',hRR2',hbudget]
    exact le_of_mul_le_mul_left hgoal hXm

private theorem swap_first (x y z w : ℝ) :
    2*front y x z w*back y x z w = 2*front x y z w*back x y z w := by
  unfold front back
  rw [max_comm |y-z| |x-w|, max_comm |y-w| |x-z|]
  ring

private theorem swap_second (x y z w : ℝ) :
    2*front x y w z*back x y w z = 2*front x y z w*back x y z w := by
  unfold front back
  ring

private theorem swap_both (x y z w : ℝ) :
    2*front z w x y*back z w x y = 2*front x y z w*back x y z w := by
  unfold front back
  rw [abs_sub_comm z x, abs_sub_comm w y, abs_sub_comm z y, abs_sub_comm w x, max_comm |y-z| |x-w|]

private theorem sqrt_gap_sorted {x y z w : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hxy : x ≤ y) (hzw : z ≤ w) :
    (Real.sqrt (x*y)-Real.sqrt (z*w))^2 ≤ 2*front x y z w*back x y z w := by
  rcases le_total (x*y) (z*w) with h | h
  · exact sqrt_gap_ordered hx hz hxy hzw h
  · have h' := sqrt_gap_ordered hz hx hzw hxy h
    rw [swap_both] at h'
    nlinarith only [h']

theorem sqrt_gap {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    (Real.sqrt (x*y)-Real.sqrt (z*w))^2 ≤ 2 * max |x-z| |y-w| * max |x-w| |y-z| := by
  change _ ≤ 2*front x y z w*back x y z w
  rcases le_total x y with hxy | hxy <;> rcases le_total z w with hzw | hzw
  · exact sqrt_gap_sorted hx hz hxy hzw
  · simpa only [swap_second, mul_comm w z] using sqrt_gap_sorted hx hw hxy hzw
  · simpa only [swap_first, mul_comm y x] using sqrt_gap_sorted hy hz hxy hzw
  · simpa only [swap_first, swap_second, mul_comm y x, mul_comm w z] using sqrt_gap_sorted hy hw hxy hzw

end

end OMA.MDO4.CFFScalar

namespace OMA.MDO4.CFFQuartic

noncomputable section

def phi (a b c d t u v w : ℝ) : ℝ :=
  2*(a*b*c*d+t*u*v*w)-(a^2*t^2+b^2*u^2+c^2*v^2+d^2*w^2)

def delta (a b c d t u v w : ℝ) : ℝ :=
  (a^2+b^2+c^2+d^2-(t^2+u^2+v^2+w^2))/2

def first (a b c d t u v w : ℝ) : ℝ :=
  (a^2+b^2+t^2+u^2-(c^2+d^2+v^2+w^2))/2

def second (a b c d t u v w : ℝ) : ℝ :=
  (a^2+c^2+t^2+v^2-(b^2+d^2+u^2+w^2))/2

private def m (x y z w : ℝ) : ℝ := max |x+z| |y+w|

private def n (x y z w : ℝ) : ℝ := max |x+w| |y+z|

private theorem product_le {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : x*y ≤ a*b := by
  have h := mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [← abs_mul] at h
  exact (le_abs_self _).trans h

private theorem abs_max_add_sub (x y : ℝ) : max |x+y| |x-y| = |x| + |y| := by
  refine le_antisymm (max_le (abs_add_le _ _) ?_) ?_
  · simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · calc
      |x| + |y| = |x+y| := by rw [abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg (add_nonneg hx hy)]
      _ ≤ _ := le_max_left _ _
  · calc
      |x| + |y| = |x-y| := by rw [abs_of_nonneg hx,abs_of_nonpos hy,abs_of_nonneg (sub_nonneg.mpr (hy.trans hx)),sub_eq_add_neg]
      _ ≤ _ := le_max_right _ _
  · calc
      |x| + |y| = |x-y| := by rw [abs_of_nonpos hx,abs_of_nonneg hy,abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]; ring
      _ ≤ _ := le_max_right _ _
  · calc
      |x| + |y| = |x+y| := by rw [abs_of_nonpos hx,abs_of_nonpos hy,abs_of_nonpos (add_nonpos hx hy),neg_add]
      _ ≤ _ := le_max_left _ _

private theorem product_x (x y z w : ℝ) :
    (x+z)*(x+w) ≤ m x y z w*n x y z w :=
  product_le (le_max_left _ _) (le_max_left _ _)

private theorem product_y (x y z w : ℝ) :
    (y+w)*(y+z) ≤ m x y z w*n x y z w :=
  product_le (le_max_right _ _) (le_max_right _ _)

private theorem product_z (x y z w : ℝ) :
    (x+z)*(y+z) ≤ m x y z w*n x y z w :=
  product_le (le_max_left _ _) (le_max_right _ _)

private theorem product_w (x y z w : ℝ) :
    (y+w)*(x+w) ≤ m x y z w*n x y z w :=
  product_le (le_max_right _ _) (le_max_left _ _)

private theorem negative_pair_pos_sum {x y z w : ℝ} (hS : 0 ≤ x+y+z+w) (h : x*y ≤ 0 ∨ z*w ≤ 0) :
    x*y+z*w ≤ m x y z w*n x y z w := by
  rcases h with h | h
  · by_cases hx : 0 ≤ x
    · nlinarith only [h, product_x x y z w, mul_nonneg hx hS]
    · have hy : 0 ≤ y := by
        by_contra hy
        exact (not_lt_of_ge h) (mul_pos_of_neg_of_neg (lt_of_not_ge hx) (lt_of_not_ge hy))
      nlinarith only [h, product_y x y z w, mul_nonneg hy hS]
  · by_cases hz : 0 ≤ z
    · nlinarith only [h, product_z x y z w, mul_nonneg hz hS]
    · have hw : 0 ≤ w := by
        by_contra hw
        exact (not_lt_of_ge h) (mul_pos_of_neg_of_neg (lt_of_not_ge hz) (lt_of_not_ge hw))
      nlinarith only [h, product_w x y z w, mul_nonneg hw hS]

private theorem negative_pair {x y z w : ℝ} (h : x*y ≤ 0 ∨ z*w ≤ 0) :
    x*y+z*w ≤ m x y z w*n x y z w := by
  rcases le_total 0 (x+y+z+w) with hS | hS
  · exact negative_pair_pos_sum hS h
  · have hs : 0 ≤ -x + -y + -z + -w := by linarith only [hS]
    have h' : -x * -y ≤ 0 ∨ -z * -w ≤ 0 := by simpa only [neg_mul_neg] using h
    simpa only [m,n,neg_mul_neg,← neg_add,abs_neg] using negative_pair_pos_sum hs h'

private theorem all_nonnegative {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    x*y+z*w ≤ m x y z w*n x y z w := by
  rcases le_total x y with h | h
  · nlinarith only [product_y x y z w, mul_le_mul_of_nonneg_right h hy, mul_nonneg hy (add_nonneg hz hw)]
  · nlinarith only [product_x x y z w, mul_le_mul_of_nonneg_left h hx, mul_nonneg hx (add_nonneg hz hw)]

private theorem opposing {x y z w p q r s : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ≤ 0) (hw : w ≤ 0)
    (hp : r ≤ p) (hq : q ≤ s) (hp' : x*y ≤ (p-r)^2) (hq' : z*w ≤ (q-s)^2) :
    x*y+z*w-(p-q)^2-(r-s)^2 ≤ m x y z w*n x y z w := by
  let A := Real.sqrt (x*y)
  let B := Real.sqrt (z*w)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A^2 = x*y := Real.sq_sqrt (mul_nonneg hx hy)
  have hB2 : B^2 = z*w := Real.sq_sqrt (mul_nonneg_of_nonpos_of_nonpos hz hw)
  have hA' : A ≤ p-r := by
    apply (sq_le_sq₀ hA (sub_nonneg.mpr hp)).mp
    rwa [hA2]
  have hB' : B ≤ s-q := by
    apply (sq_le_sq₀ hB (sub_nonneg.mpr hq)).mp
    rw [hB2]
    nlinarith only [hq']
  have hsum : (A+B)^2 ≤ (p-r+(s-q))^2 :=
    (sq_le_sq₀ (add_nonneg hA hB) (add_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq))).mpr (add_le_add hA' hB')
  have hs := CFFScalar.sqrt_gap hx hy (neg_nonneg.mpr hz) (neg_nonneg.mpr hw)
  simp only [neg_mul_neg,sub_neg_eq_add] at hs
  change (A-B)^2 ≤ 2*m x y z w*n x y z w at hs
  nlinarith only [hs, hsum, hA2, hB2, sq_nonneg ((p-q)+(r-s))]

private theorem ordered_product {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : 0 ≤ a^2-c^2) (h₂ : 0 ≤ b^2-d^2) : c*d ≤ a*b := by
  exact mul_le_mul ((sq_le_sq₀ hc ha).mp (sub_nonneg.mp h₁))
    ((sq_le_sq₀ hd hb).mp (sub_nonneg.mp h₂)) hd ha

private theorem two_nonnegative_or_nonpositive {x y : ℝ} (h : 0 < x*y) :
    (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0) := by
  rcases mul_pos_iff.mp h with h | h
  · exact Or.inl ⟨h.1.le,h.2.le⟩
  · exact Or.inr ⟨h.1.le,h.2.le⟩

set_option maxHeartbeats 1500000 in
private theorem paired_quartic {a b c d t u v w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    let x := a^2-w^2
    let y := d^2-t^2
    let z := b^2-v^2
    let f := c^2-u^2
    phi a b c d t u v w ≤ m x y z f*n x y z f := by
  intro x y z f
  let p := a*d
  let q := b*c
  let r := t*w
  let s := u*v
  have hφ : phi a b c d t u v w = x*y+z*f-(p-q)^2-(r-s)^2 := by
    dsimp only [phi,x,y,z,f,p,q,r,s]
    ring
  rw [hφ]
  by_cases h : x*y ≤ 0 ∨ z*f ≤ 0
  · nlinarith only [negative_pair h, sq_nonneg (p-q), sq_nonneg (r-s)]
  push Not at h
  rcases two_nonnegative_or_nonpositive h.1 with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;>
    rcases two_nonnegative_or_nonpositive h.2 with ⟨hz,hf⟩ | ⟨hz,hf⟩
  · nlinarith only [all_nonnegative hx hy hz hf, sq_nonneg (p-q), sq_nonneg (r-s)]
  · have hp : r ≤ p := by simpa only [r,p,mul_comm t w] using ordered_product ha hd hw ht hx hy
    have hq : q ≤ s := by
      simpa only [q,s,mul_comm u v] using ordered_product hv hu hb hc
        (by dsimp only [z] at hz; linarith only [hz]) (by dsimp only [f] at hf; linarith only [hf])
    have hp' : x*y ≤ (p-r)^2 := by
      dsimp only [x,y,p,r]
      nlinarith only [sq_nonneg (a*t-d*w)]
    have hq' : z*f ≤ (q-s)^2 := by
      dsimp only [z,f,q,s]
      nlinarith only [sq_nonneg (b*u-c*v)]
    exact opposing hx hy hz hf hp hq hp' hq'
  · have hp : p ≤ r := by
      simpa only [r,p,mul_comm t w] using ordered_product hw ht ha hd
        (by dsimp only [x] at hx; linarith only [hx]) (by dsimp only [y] at hy; linarith only [hy])
    have hq : s ≤ q := by simpa only [q,s,mul_comm u v] using ordered_product hb hc hv hu hz hf
    have hp' : x*y ≤ (p-r)^2 := by
      dsimp only [x,y,p,r]
      nlinarith only [sq_nonneg (a*t-d*w)]
    have hq' : z*f ≤ (q-s)^2 := by
      dsimp only [z,f,q,s]
      nlinarith only [sq_nonneg (b*u-c*v)]
    have h := opposing hz hf hx hy hq hp hq' hp'
    unfold m n at h ⊢
    rw [add_comm z x,add_comm f y,add_comm z y,add_comm f x,max_comm |y+z| |x+f|] at h
    nlinarith only [h]
  · have h := all_nonnegative (neg_nonneg.mpr hx) (neg_nonneg.mpr hy) (neg_nonneg.mpr hz) (neg_nonneg.mpr hf)
    simp only [m,n,neg_mul_neg,← neg_add,abs_neg] at h
    change x*y+z*f ≤ m x y z f*n x y z f at h
    nlinarith only [h, sq_nonneg (p-q), sq_nonneg (r-s)]

theorem quartic (a b c d t u v w : ℝ) :
    phi a b c d t u v w ≤ (|first a b c d t u v w| + |delta a b c d t u v w|)*
      (|second a b c d t u v w| + |delta a b c d t u v w|) := by
  have hp := le_abs_self (a*b*c*d)
  have hq := le_abs_self (t*u*v*w)
  simp only [abs_mul] at hp hq
  have hphi : phi a b c d t u v w ≤ phi |a| |b| |c| |d| |t| |u| |v| |w| := by
    simp only [phi,sq_abs]
    linarith only [hp,hq]
  have h := paired_quartic (abs_nonneg a) (abs_nonneg b) (abs_nonneg c) (abs_nonneg d)
    (abs_nonneg t) (abs_nonneg u) (abs_nonneg v) (abs_nonneg w)
  dsimp only at h
  simp only [sq_abs, m, n] at h
  let L := delta a b c d t u v w
  let A := first a b c d t u v w
  let B := second a b c d t u v w
  rw [show a^2-w^2+(b^2-v^2) = L+A by dsimp [L,A,delta,first]; ring,
    show d^2-t^2+(c^2-u^2) = L-A by dsimp [L,A,delta,first]; ring,
    show a^2-w^2+(c^2-u^2) = L+B by dsimp [L,B,delta,second]; ring,
    show d^2-t^2+(b^2-v^2) = L-B by dsimp [L,B,delta,second]; ring,
    abs_max_add_sub,abs_max_add_sub,add_comm |L| |A|,add_comm |L| |B|] at h
  exact hphi.trans h

end

end OMA.MDO4.CFFQuartic

namespace OMA.MDO4.CFFSpin

open CFFQuartic (phi delta first second)

noncomputable section

set_option maxRecDepth 22000 in
set_option maxHeartbeats 36000000 in
theorem bound (a b c d t u v w : ℝ) (h : a^2+b^2+c^2+d^2 = t^2+u^2+v^2+w^2) :
    let y := |a*t+b*u+c*v+d*w|
    let F := |a*b-c*d+t*u-v*w|
    let H := |a*c-b*d+t*v-u*w|
    2*phi a b c d t u v w ≤ y^2+2*y*(F+H)+2*F*H := by
  intro y F H
  let a' := a-b-c-d+t-u-v-w
  let b' := -a+b-c-d-t+u-v-w
  let c' := -a-b+c-d-t-u+v-w
  let d' := -a-b-c+d-t-u-v+w
  let t' := a-b-c-d-t+u+v+w
  let u' := -a+b-c-d+t-u+v+w
  let v' := -a-b+c-d+t+u-v+w
  let w' := -a-b-c+d+t+u+v-w
  let B := a*t+b*u+c*v+d*w
  let X := a*b-c*d+t*u-v*w
  let Y := a*c-b*d+t*v-u*w
  have hD : delta a b c d t u v w = 0 := by unfold delta; linarith only [h]
  have hB : delta a' b' c' d' t' u' v' w' = 8*B := by
    dsimp only [a',b',c',d',t',u',v',w',delta,B]
    ring
  have hX : first a' b' c' d' t' u' v' w' = -(8*X) := by
    dsimp only [a',b',c',d',t',u',v',w',first,X]
    ring
  have hY : second a' b' c' d' t' u' v' w' = -(8*Y) := by
    dsimp only [a',b',c',d',t',u',v',w',second,Y]
    ring
  have hΦ : 2*phi a' b' c' d' t' u' v' w' + (8*delta a b c d t u v w)^2 =
      64*(2*phi a b c d t u v w+B^2) := by
    dsimp only [a',b',c',d',t',u',v',w',phi,delta,B]
    ring
  have hquartic := CFFQuartic.quartic a' b' c' d' t' u' v' w'
  rw [hB,hX,hY] at hquartic
  simp only [abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 8)] at hquartic
  rw [hD, mul_zero, zero_pow (by decide), add_zero, ← sq_abs B] at hΦ
  change phi a' b' c' d' t' u' v' w' ≤ (8*F+8*y)*(8*H+8*y) at hquartic
  change 2*phi a' b' c' d' t' u' v' w' = 64*(2*phi a b c d t u v w+y^2) at hΦ
  nlinarith only [hquartic,hΦ]

end

end OMA.MDO4.CFFSpin

namespace OMA.MDO4.CanonicalCFFBudget

open scoped BigOperators

open SpectralOrbit (Unitary4 Orthogonal4)

open BlockGapCoordinates (ordinaryCost)

open CanonicalMatrixBudget (canonicalObstruction exists_orthogonal_cff_spin_costs)

theorem orthogonal_cff (O : Orthogonal4) :
    let w := weight (complexOrthogonal O)
    let Y := Real.sqrt (ordinaryCost w 3)
    let F := Real.sqrt (ordinaryCost w 9)
    let H := Real.sqrt (ordinaryCost w 11)
    2*canonicalObstruction w ≤ ordinaryCost w 3 + 2*Y*(F+H) + 2*F*H := by
  dsimp only
  obtain ⟨q,r,hq,hr,hτ,hY,hF,hH⟩ := exists_orthogonal_cff_spin_costs O
  rw [hτ,hY,hF,hH]
  simp only [Real.sqrt_sq_eq_abs,Fin.sum_univ_four] at hq hr ⊢
  have h := CFFSpin.bound (q 0) (q 1) (q 2) (q 3) (r 0) (r 1) (r 2) (r 3) (hq.trans hr.symm)
  dsimp only [CFFQuartic.phi] at h
  rw [sq_abs] at h
  exact h

theorem unitary_cff (U : Unitary4) :
    let w := weight U
    let Y := Real.sqrt (ordinaryCost w 3)
    let F := Real.sqrt (ordinaryCost w 9)
    let H := Real.sqrt (ordinaryCost w 11)
    2*canonicalObstruction w ≤ ordinaryCost w 3 + 2*Y*(F+H) + 2*F*H :=
  CanonicalCrossedBudget.unitary_three_block_bound U 3 9 11 orthogonal_cff

end OMA.MDO4.CanonicalCFFBudget

namespace OMA.MDO4.SixDisjointCosts

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open CanonicalMatrixBudget (canonicalObstruction unitary_dcf)

open CanonicalCrossedBudget (unitary_dff unitary_dcf_other_singleton)

open FiveFractionalBudget (singletonTotal spectralDff)

open FiveChamberCosts (crossed)

noncomputable section

theorem spectral_pos_of_crossed {a d e : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hbudget : 0 < crossed a d e) : 0 < spectralDff a d e := by
  unfold crossed at hbudget
  unfold spectralDff
  by_cases h₁ : a ≤ 1
  · have hd' : 0 ≤ 1+a-2*a^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 2*a+1 by positivity)]
    positivity
  let L := 2*(a+1)-(a-1)*(d+e)
  by_cases hL : 0 < L
  · have hq : 0 ≤ 2*a^2-a-1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h₁)))
        (show 0 ≤ 2*a+1 by positivity)]
    have hp := mul_pos hL (show 0 < (2*a+1)*(d+e)+2 by positivity)
    dsimp only [L] at hp
    nlinarith only [hp,mul_nonneg hq (sq_nonneg (d-e))]
  · have hp := mul_pos (show 0 < 2*a+1 by positivity) hbudget
    have hn := mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt hL)
    dsimp only [L] at hn
    nlinarith only [hp,hn]

def shiftedFactor {R : Type*} [CommRing R] (spectral : Bool) (a d e : R) : R :=
  if spectral then spectralDff a d e else crossed a d e

end

end OMA.MDO4.SixDisjointCosts

namespace OMA.MDO4.SixCrossedCosts

open scoped BigOperators

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open CanonicalMatrixBudget (canonicalObstruction unitary_dcf)

open SixDisjointCosts (shiftedFactor spectral_pos_of_crossed)

open FiveChamberCosts (crossed)

noncomputable section

private abbrev cost (U : Unitary4) := ordinaryCost (weight U)

private abbrev limit (U : Unitary4) := -expectation (weight U) exceptional

theorem clip_pos (U : Unitary4) (spectral : Bool) {a b f g : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hc : a*cost U 0+b*cost U 3+f*cost U 9+g*cost U 11 < limit U) :
    0 < shiftedFactor spectral b f (g+a) := by
  let A := Real.sqrt (cost U 0)
  let Y := Real.sqrt (cost U 3)
  let F := Real.sqrt (cost U 9)
  let H := Real.sqrt (cost U 11)
  let T := min H A
  let τ := canonicalObstruction (weight U)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hT : 0 ≤ T := le_min hH hA
  have hA2 : A^2 = cost U 0 := Real.sq_sqrt (ordinaryCost_nonneg U 0)
  have hY2 : Y^2 = cost U 3 := Real.sq_sqrt (ordinaryCost_nonneg U 3)
  have hF2 : F^2 = cost U 9 := Real.sq_sqrt (ordinaryCost_nonneg U 9)
  have hH2 : H^2 = cost U 11 := Real.sq_sqrt (ordinaryCost_nonneg U 11)
  have hmatrix : 2*τ ≤ Y^2+2*Y*(F+T)+2*F*T := by
    rcases le_total H A with ht | ht
    · rw [show T=H from min_eq_left ht, hY2]
      exact CanonicalCFFBudget.unitary_cff U
    · rw [show T=A from min_eq_right ht]
      have hdcf : τ ≤ A*(Y+F) := unitary_dcf U
      nlinarith only [hdcf,sq_nonneg Y,mul_nonneg hY hF]
  have hag : (g+a)*T^2 ≤ g*cost U 11+a*cost U 0 := by
    rw [← hA2, ← hH2]
    have hg' := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hT hH).2 (min_le_left _ _)) hg
    have ha' := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hT hA).2 (min_le_right _ _)) ha
    nlinarith only [hg',ha']
  have hclip : b*Y^2+f*F^2+(g+a)*T^2 < 2*τ := by
    rw [hY2,hF2]
    dsimp only [τ,canonicalObstruction]
    linarith only [hc,hag]
  have hp : 0 < crossed b f (g+a) := SpectralOrbit.crossed_pair_cost_pos hb hf (add_nonneg hg ha) hmatrix hclip
  cases spectral
  · exact hp
  · exact spectral_pos_of_crossed hb hf (add_nonneg hg ha) hp

def cffLabels : Fin 3 ↪ Fin 13 := ⟨![3,9,11], by decide +kernel⟩

def shiftedLabels : Fin 4 ↪ Fin 13 := ⟨![0,3,9,11], by decide +kernel⟩

open ContactOrbitData (axis)

open SectionEmbedding (restrict_budget)

open BudgetSymmetry (stabilizerUnitary)

theorem cff_pos {s : ℕ} (U : Unitary4) (spectral : Bool) (axes : Fin s ↪ Fin 13) (r : Fin 24)
    (f : Fin 3 ↪ Fin s) (hf : ∀ i, axis r (cffLabels i) = axes (f i))
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * cost U (axes i)) < limit U) :
    0 < shiftedFactor spectral (x (f 0)) (x (f 1)) (x (f 2)) := by
  have h := restrict_budget U r cffLabels axes f hf x hx hc
  rw [Fin.sum_univ_three] at h
  let V := stabilizerUnitary r U
  change x (f 0)*cost V 3+x (f 1)*cost V 9+x (f 2)*cost V 11 < limit V at h
  have h' := clip_pos V spectral (a := 0) (le_refl 0)
    (hx (f 0)) (hx (f 1)) (hx (f 2)) (by simpa only [zero_mul,zero_add] using h)
  simpa only [add_zero] using h'

theorem shifted_pos {s : ℕ} (U : Unitary4) (spectral : Bool) (axes : Fin s ↪ Fin 13) (r : Fin 24)
    (f : Fin 4 ↪ Fin s) (hf : ∀ i, axis r (shiftedLabels i) = axes (f i))
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * cost U (axes i)) < limit U) :
    0 < shiftedFactor spectral (x (f 1)) (x (f 2)) (x (f 3)+x (f 0)) := by
  have h := restrict_budget U r shiftedLabels axes f hf x hx hc
  rw [Fin.sum_univ_four] at h
  exact clip_pos (stabilizerUnitary r U) spectral (hx (f 0)) (hx (f 1)) (hx (f 2)) (hx (f 3)) h

end

end OMA.MDO4.SixCrossedCosts

namespace OMA.MDO4.FiveChamberCoordinates

open scoped BigOperators

open SectionExpression (Expr)

open SectionPolynomial (Term value)

open FiveChamberCertificate (constant coordinate)

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

variable {s n : ℕ}

def power (a : Expr s) : ℕ → Expr s
  | 0 => constant 1
  | k+1 => .mul (power a k) a

@[simp] theorem power_value {R : Type*} [CommRing R] (a : Expr s) (k : ℕ) (x : Fin s → R) :
    (power a k).value x = (a.value x)^k := by
  induction k with
  | zero => simp [power]
  | succ k ih => simp [power, Expr.value, ih, pow_succ]

private def stripPower (i : Fin s) (t : Term s) : Term s :=
  ⟨t.coefficient, Function.update t.powers i 0⟩

private theorem update_term_value {R : Type*} [CommRing R] (x : Fin s → R) (i : Fin s)
    (v : R) (t : Term s) :
    value (Function.update x i v) [t] = value x [stripPower i t] * v^t.powers i := by
  let J := (Finset.univ : Finset (Fin s)).erase i
  have hL : (∏ j, (Function.update x i v) j ^ t.powers j) = v^t.powers i * ∏ j ∈ J, x j^t.powers j := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hR : (∏ j, x j ^ (Function.update t.powers i 0) j) = ∏ j ∈ J, x j^t.powers j := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, pow_zero, one_mul]
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  simp only [value, stripPower, add_zero, hL, hR]
  ring

private def replaceTerm (i : Fin s) (a : Expr s) (t : Term s) : Expr s :=
  if t.powers i = 0 then .table [t]
  else .mul (.table [stripPower i t]) (power a (t.powers i))

private theorem replaceTerm_value {R : Type*} [CommRing R] (i : Fin s) (a : Expr s) (t : Term s)
    (x : Fin s → R) :
    (replaceTerm i a t).value x = value (Function.update x i (a.value x)) [t] := by
  by_cases h : t.powers i = 0
  · have he : stripPower i t = t := by
      cases t with
      | mk c p =>
        simp only [stripPower, Term.mk.injEq, true_and]
        funext j
        by_cases hj : j = i
        · subst j
          simpa [Function.update] using h.symm
        · rw [Function.update_of_ne hj]
    simp [replaceTerm, h, Expr.value, update_term_value, he]
  · simp [replaceTerm, h, Expr.value, update_term_value]

private def replaceTable (i : Fin s) (a : Expr s) : List (Term s) → Expr s
  | [] => constant 0
  | t :: l => .add (replaceTerm i a t) (replaceTable i a l)

private theorem replaceTable_value {R : Type*} [CommRing R] (i : Fin s) (a : Expr s) (l : List (Term s))
    (x : Fin s → R) :
    (replaceTable i a l).value x = value (Function.update x i (a.value x)) l := by
  induction l with
  | nil => simp [replaceTable, value]
  | cons t l ih => simp [replaceTable, Expr.value, replaceTerm_value, ih, value]

def replace (i : Fin s) (a : Expr s) : Expr s → Expr s
  | .table l => replaceTable i a l
  | .add b c => .add (replace i a b) (replace i a c)
  | .mul b c => .mul (replace i a b) (replace i a c)
  | .neg b => .neg (replace i a b)

theorem replace_value {R : Type*} [CommRing R] (i : Fin s) (a p : Expr s) (x : Fin s → R) :
    (replace i a p).value x = p.value (Function.update x i (a.value x)) := by
  induction p with
  | table l => exact replaceTable_value i a l x
  | add b c h₁ h₂ => simp [replace, Expr.value, h₁, h₂]
  | mul b c h₁ h₂ => simp [replace, Expr.value, h₁, h₂]
  | neg b hb => simp [replace, Expr.value, hb]

end OMA.MDO4.FiveChamberCoordinates

namespace OMA.MDO4.SixChamberProjection

open scoped BigOperators

open SectionExpression (Expr)

open SectionPolynomial (Term value)

open FiveChamberCertificate (constant)

open FiveChamberCoordinates (power)

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open BudgetSymmetry (stabilizerUnitary ordinaryCost_stabilizer exceptional_stabilizer)

variable {s : ℕ}

private theorem swap_zero : ContactOrbitData.axis 2 0 = 1 := by decide +kernel

private theorem swap_one : ContactOrbitData.axis 2 1 = 0 := by decide +kernel

private theorem compress_pair (U : Unitary4) (i j : Fin 13) {a b E : ℝ}
    (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hE : 0 ≤ E)
    (h : a*ordinaryCost (weight U) i+b*ordinaryCost (weight U) j+E <
      -expectation (weight U) exceptional) :
    0 < 1-a*b ∧ a*ordinaryCost (weight U) i+E/(1-a*b) < -expectation (weight U) exceptional := by
  rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact FiveSectionProjection.compress_principal_pair U ha hb hE h
  · let V := stabilizerUnitary 2 U
    have hV : a*ordinaryCost (weight V) 0+b*ordinaryCost (weight V) 1+E <
        -expectation (weight V) exceptional := by
      simpa only [V, ordinaryCost_stabilizer, exceptional_stabilizer, swap_zero, swap_one] using h
    have hp := FiveSectionProjection.compress_principal_pair V ha hb hE hV
    simpa only [V, ordinaryCost_stabilizer, exceptional_stabilizer, swap_zero, swap_one] using hp

noncomputable def projected (axes : Fin s ↪ Fin 13) (removed : Fin s) (x : Fin s → ℝ) (u : ℝ) (i : Fin s) : ℝ :=
  if i = removed then 0 else if 3 ≤ (axes i).val then x i/u else x i

private theorem sum_pair_split (i j : Fin s) (hne : i ≠ j) (f : Fin s → ℝ) :
    (∑ k, f k) = f i+f j+∑ k ∈ (Finset.univ.erase i).erase j, f k := by
  have hj : j ∈ (Finset.univ : Finset (Fin s)).erase i := by simp [hne.symm]
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase (Finset.univ.erase i) f hj]
  ring

theorem projected_budget (U : Unitary4) (axes : Fin s ↪ Fin 13) (i j : Fin s) (hne : i ≠ j)
    (hij : (axes i = 0 ∧ axes j = 1) ∨ (axes i = 1 ∧ axes j = 0))
    (x : Fin s → ℝ) (hx : ∀ k, 0 ≤ x k)
    (hc : (∑ k, x k*ordinaryCost (weight U) (axes k)) < -expectation (weight U) exceptional) :
    let u := 1-x i*x j
    0 < u ∧ (∀ k, 0 ≤ projected axes j x u k) ∧
    (∑ k, projected axes j x u k*ordinaryCost (weight U) (axes k)) <
      -expectation (weight U) exceptional := by
  let m := fun k => ordinaryCost (weight U) (axes k)
  let I := (Finset.univ.erase i).erase j
  let E := ∑ k ∈ I, x k*m k
  have hm (k : Fin s) : 0 ≤ m k := ordinaryCost_nonneg U _
  have hE : 0 ≤ E := Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (hm k)
  have hc' : x i*m i+x j*m j+E < -expectation (weight U) exceptional := by
    rw [sum_pair_split i j hne] at hc
    exact hc
  let u := 1-x i*x j
  let y := projected axes j x u
  obtain ⟨hu,hbound⟩ := compress_pair U (axes i) (axes j) hij (hx i) (hx j) hE hc'
  have hu' : 0 < u := hu
  have hu₁ : u ≤ 1 := sub_le_self _ (mul_nonneg (hx i) (hx j))
  have hy (k : Fin s) : 0 ≤ y k := by
    unfold y projected
    split
    · exact le_rfl
    · split
      · exact div_nonneg (hx k) hu'.le
      · exact hx k
  have hi : ¬3 ≤ (axes i).val := by
    rcases hij with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] <;> decide
  have hkeep : y i = x i := by simp [y, projected, hne, hi]
  have hremove : y j = 0 := by simp [y, projected]
  have hle (k : Fin s) : y k ≤ x k/u := by
    unfold y projected
    split
    · exact div_nonneg (hx k) hu'.le
    · split
      · exact le_rfl
      · exact (le_div_iff₀ hu').2 (mul_le_of_le_one_right (hx k) hu₁)
  have hsum : (∑ k ∈ I, y k*m k) ≤ E/u := by
    calc
      _ ≤ ∑ k ∈ I, (x k/u)*m k := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (hle k) (hm k)
      _ = E/u := by
        rw [show E/u = ∑ k ∈ I, (x k*m k)/u by simp [E, Finset.sum_div]]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
  refine ⟨hu',hy,?_⟩
  change (∑ k, y k*m k) < -expectation (weight U) exceptional
  rw [sum_pair_split i j hne, hkeep, hremove, zero_mul, add_zero]
  exact (add_le_add le_rfl hsum).trans_lt hbound

end OMA.MDO4.SixChamberProjection

namespace OMA.MDO4.FiveChamberUnitInterval

open scoped BigOperators

open SectionExpression (Expr)

open SectionPolynomial (Term value)

open FiveChamberCertificate (coordinate constant)

open FiveChamberCoordinates (replace replace_value power)

open SectionFactorization (exponentBound)

variable {s n : ℕ}

def translated (i : Fin s) (p : Expr s) : Expr s :=
  replace i (.add (constant 1) (coordinate i)) p

theorem translated_value (i : Fin s) (p : Expr s) (x : Fin s → ℝ) :
    (translated i p).value (Function.update x i (x i-1)) = p.value x := by
  rw [translated, replace_value]
  simp only [Expr.value, FiveChamberCertificate.constant_value,
    FiveChamberCertificate.coordinate_value, Int.cast_one, Function.update_self]
  have h : 1+(x i-1) = x i := by ring
  rw [h]
  congr
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [Function.update_of_ne hj]

private def boundedAt (i : Fin s) (D : ℕ) : List (Term s) → Expr s
  | [] => constant 0
  | t :: l =>
    .add (.mul (.table [t]) (power (.add (constant 1) (coordinate i)) (D-t.powers i)))
      (boundedAt i D l)

def bounded (i : Fin s) (l : List (Term s)) : Expr s :=
  boundedAt i (exponentBound i l) l

private theorem term_logistic (i : Fin s) (D : ℕ) (t : Term s) (hdeg : t.powers i ≤ D)
    (z : Fin s → ℝ) (hz : 0 < 1+z i) :
    value z [t] * (1+z i)^(D-t.powers i) =
      (1+z i)^D * value (Function.update z i (z i/(1+z i))) [t] := by
  let J := (Finset.univ : Finset (Fin s)).erase i
  let F := (t.coefficient : ℝ)*(∏ j ∈ J, z j^t.powers j)
  have hleft : value z [t] = F*z i^t.powers i := by
    simp only [value, add_zero,F,J]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    ring
  have hright : value (Function.update z i (z i/(1+z i))) [t] = F*(z i/(1+z i))^t.powers i := by
    simp only [value,add_zero,F]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    have he : (∏ j ∈ J, Function.update z i (z i/(1+z i)) j^t.powers j) =
        ∏ j ∈ J, z j^t.powers j := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [he]
    ring
  have hpow : (1+z i)^D = (1+z i)^t.powers i*(1+z i)^(D-t.powers i) := by
    rw [← pow_add, Nat.add_sub_of_le hdeg]
  rw [hleft, hright, div_pow, hpow]
  field_simp [hz.ne']

private theorem boundedAt_value (i : Fin s) (D : ℕ) (l : List (Term s))
    (hdeg : ∀ t ∈ l, t.powers i ≤ D) (z : Fin s → ℝ) (hz : 0 < 1+z i) :
    (boundedAt i D l).value z =
      (1+z i)^D * value (Function.update z i (z i/(1+z i))) l := by
  induction l with
  | nil => simp [boundedAt, value]
  | cons t l ih =>
    have hu := term_logistic i D t (hdeg t List.mem_cons_self) z hz
    have hL := ih (fun a ha => hdeg a (List.mem_cons_of_mem _ ha))
    simp only [boundedAt, Expr.value, FiveChamberCoordinates.power_value,
      FiveChamberCertificate.constant_value, FiveChamberCertificate.coordinate_value, Int.cast_one]
    rw [hu,hL]
    simp only [value]
    ring

private theorem exponents_le (i : Fin s) (l : List (Term s)) (t : Term s) (ht : t ∈ l) :
    t.powers i ≤ exponentBound i l := by
  induction l with
  | nil => simp at ht
  | cons a l ih =>
    rcases List.mem_cons.mp ht with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem bounded_value (i : Fin s) (l : List (Term s)) (z : Fin s → ℝ) (hz : 0 < 1+z i) :
    (bounded i l).value z =
      (1+z i)^(exponentBound i l) * value (Function.update z i (z i/(1+z i))) l :=
  boundedAt_value i _ l (exponents_le i l) z hz

end OMA.MDO4.FiveChamberUnitInterval

namespace OMA.MDO4.LaurentSection

open scoped BigOperators

open SectionExpression (Expr)

open SectionPolynomial (Term value value_nonneg)

open FiveChamberCertificate (constant constant_value)

open FiveChamberCoordinates (power power_value)

variable {s n m : ℕ}

structure Chart (s n m : ℕ) where
  factor : Fin m → Expr n
  numerator : Fin s → Fin m → ℕ
  denominator : Fin s → Fin m → ℕ

def scalarProduct (c : Chart s n m) (z : Fin n → ℝ) (e : Fin m → ℕ) : ℝ :=
  ∏ j, (c.factor j).value z^e j

structure Represents (c : Chart s n m) (x : Fin s → ℝ) (z : Fin n → ℝ) : Prop where
  positive : ∀ i, 0 < scalarProduct c z (c.denominator i)
  coordinate : ∀ i, x i * scalarProduct c z (c.denominator i) = scalarProduct c z (c.numerator i)

private def productExpr : List (Expr n) → Expr n
  | [] => constant 1
  | e :: l => .mul e (productExpr l)

private theorem productExpr_value (z : Fin n → ℝ) (l : List (Expr n)) :
    (productExpr l).value z = (l.map (fun e => e.value z)).prod := by
  induction l with
  | nil => simp [productExpr]
  | cons e l ih => simp only [productExpr,Expr.value,List.map_cons,List.prod_cons,ih]

def factors (c : Chart s n m) (e : Fin m → ℕ) : Expr n :=
  productExpr (List.ofFn fun j => power (c.factor j) (e j))

@[simp] theorem factors_value (c : Chart s n m) (e : Fin m → ℕ) (z : Fin n → ℝ) :
    (factors c e).value z = scalarProduct c z e := by
  simp only [factors,productExpr_value,List.map_ofFn,Function.comp_def,power_value,List.prod_ofFn,scalarProduct]

private def exponent (w : Fin s → Fin m → ℕ) (t : Term s) (j : Fin m) : ℕ :=
  ∑ i, w i j * t.powers i

private theorem scalarProduct_add (c : Chart s n m) (z : Fin n → ℝ) (e f : Fin m → ℕ) :
    scalarProduct c z (fun j => e j+f j) = scalarProduct c z e * scalarProduct c z f := by
  simp only [scalarProduct,pow_add,Finset.prod_mul_distrib]

private theorem scalarProduct_exponent (c : Chart s n m) (z : Fin n → ℝ)
    (w : Fin s → Fin m → ℕ) (t : Term s) :
    (∏ i, scalarProduct c z (w i)^t.powers i) = scalarProduct c z (exponent w t) := by
  unfold scalarProduct exponent
  simp_rw [← Finset.prod_pow, ← pow_mul]
  rw [Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum]

def termBound (c : Chart s n m) (D : Fin m → ℕ) (t : Term s) : Prop :=
  ∀ j, exponent c.denominator t j ≤ D j+exponent c.numerator t j

instance (c : Chart s n m) (D : Fin m → ℕ) (t : Term s) : Decidable (termBound c D t) :=
  inferInstanceAs (Decidable (∀ j : Fin m, exponent c.denominator t j ≤ D j+exponent c.numerator t j))

private def termExpr (c : Chart s n m) (D : Fin m → ℕ) (t : Term s) : Expr n :=
  .mul (constant t.coefficient) (factors c (fun j => D j+exponent c.numerator t j-exponent c.denominator t j))

def cleared (c : Chart s n m) (D : Fin m → ℕ) : List (Term s) → Expr n
  | [] => constant 0
  | t :: l => .add (termExpr c D t) (cleared c D l)

private theorem term_identity (c : Chart s n m) (D : Fin m → ℕ)
    (x : Fin s → ℝ) (z : Fin n → ℝ) (h : Represents c x z) (t : Term s) (ht : termBound c D t) :
    (termExpr c D t).value z = scalarProduct c z D * ((t.coefficient : ℝ)*∏ i, x i^t.powers i) := by
  let down := exponent c.denominator t
  let up := exponent c.numerator t
  have hd : 0 < scalarProduct c z down := by
    rw [← scalarProduct_exponent]
    exact Finset.prod_pos (fun i _ => pow_pos (h.positive i) _)
  have hx : (∏ i, x i^t.powers i) * scalarProduct c z down = scalarProduct c z up := by
    rw [← scalarProduct_exponent, ← scalarProduct_exponent, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← mul_pow, h.coordinate i]
  simp only [termExpr,Expr.value,factors_value,constant_value]
  change (t.coefficient : ℝ)*scalarProduct c z (fun j => D j+up j-down j) = _
  apply mul_right_cancel₀ hd.ne'
  calc
    _ = (t.coefficient : ℝ)*scalarProduct c z (fun j => D j+up j) := by
      rw [mul_assoc, ← scalarProduct_add]
      exact congrArg ((t.coefficient : ℝ) * ·) (congrArg (scalarProduct c z)
        (funext fun j => Nat.sub_add_cancel (ht j)))
    _ = _ := by rw [scalarProduct_add, ← hx]; ring

theorem cleared_value (c : Chart s n m) (D : Fin m → ℕ) (l : List (Term s))
    (x : Fin s → ℝ) (z : Fin n → ℝ) (h : Represents c x z) (hl : ∀ t ∈ l, termBound c D t) :
    (cleared c D l).value z = scalarProduct c z D * value x l := by
  induction l with
  | nil => simp [cleared,value]
  | cons t l ih =>
    simp only [cleared,Expr.value,term_identity c D x z h t (hl _ List.mem_cons_self),
      ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)), value, mul_add]

end OMA.MDO4.LaurentSection

namespace OMA.MDO4.PrincipalNumerator

open scoped BigOperators Matrix

open SectionExpression (Expr)

open SectionPolynomial (Term value value_nonneg)

open FiveChamberCertificate (constant coordinate constant_value coordinate_value)

open FiveChamberCoordinates (power power_value)

def denominator : Expr 5 := .add (constant 1) (.mul (coordinate 0) (coordinate 1))

@[simp] theorem denominator_value (z : Fin 5 → ℝ) : denominator.value z = 1+z 0*z 1 := by
  simp only [denominator,Expr.value,constant_value,coordinate_value,Int.cast_one]

structure Coordinates (x z : Fin 5 → ℝ) (u : ℝ) : Prop where
  slack_pos : 0 < u
  first : x 0 = z 0
  scaled : ∀ i : Fin 5, i ≠ 0 → x i = u*z i
  inverse : u*(1+z 0*z 1) = 1

variable {k : ℕ}

end OMA.MDO4.PrincipalNumerator

namespace OMA.MDO4.DoubleDCFHighParameters

open scoped BigOperators Matrix

open SectionExpression (Expr)

open LaurentSection (Chart Represents scalarProduct)

open FiveChamberCertificate (constant coordinate constant_value coordinate_value)

open FiveChamberCosts (joint crossed)

open FiveFractionalBudget (spectralDff)

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost expectation exceptional)

private def delta (z : Fin 6 → ℝ) : ℝ := 1+z 0*z 1

private def omega (z : Fin 6 → ℝ) : ℝ := 1+z 5

private def top (z : Fin 6 → ℝ) : ℝ := delta z+z 2

private def bottom (z : Fin 6 → ℝ) : ℝ := z 1*z 2*omega z

private def factors : Fin 8 → Expr 6 :=
  let δ := Expr.add (constant 1) (.mul (coordinate 0) (coordinate 1))
  ![coordinate 0,coordinate 1,coordinate 2,coordinate 3,coordinate 4,
    .add (constant 1) (coordinate 5),δ,.add δ (coordinate 2)]

def original : Chart 6 6 8 := ⟨factors,
  ![![1,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,1],
    ![0,0,0,1,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,1]],
  ![![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0],![0,1,0,0,0,0,1,0],
    ![0,0,0,0,0,0,1,0],![0,0,0,0,0,0,1,0],![0,1,1,0,0,1,0,0]]⟩

def enlarged : Chart 6 6 8 := ⟨factors,
  ![![1,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,1],
    ![0,0,0,1,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,0,0,1,1]],
  ![![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,1,1,0,0,1,0,0]]⟩

private noncomputable def originals (z : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![z 0,z 1/delta z,top z/(z 1*delta z),z 3/delta z,z 4/delta z,top z/bottom z]

private noncomputable def enlargeds (z : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![z 0,z 1,top z/z 1,z 3,z 4,delta z*top z/bottom z]


private theorem original_nums (z : Fin 6 → ℝ) (i : Fin 6) :
    scalarProduct original z (original.numerator i) = (![z 0,z 1,top z,z 3,z 4,top z] : Fin 6 → ℝ) i := by
  fin_cases i <;> dsimp [top,delta,omega] <;> simp [LaurentSection.scalarProduct, original, enlarged, factors, Expr.value, constant_value, coordinate_value, Fin.prod_univ_succ, mul_assoc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

private theorem original_dens (z : Fin 6 → ℝ) (i : Fin 6) :
    scalarProduct original z (original.denominator i) = (![1,delta z,z 1*delta z,delta z,delta z,bottom z] : Fin 6 → ℝ) i := by
  fin_cases i <;> dsimp [bottom,delta,omega] <;> simp [LaurentSection.scalarProduct, original, enlarged, factors, Expr.value, constant_value, coordinate_value, Fin.prod_univ_succ, mul_assoc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

private theorem enlarged_nums (z : Fin 6 → ℝ) (i : Fin 6) :
    scalarProduct enlarged z (enlarged.numerator i) = (![z 0,z 1,top z,z 3,z 4,delta z*top z] : Fin 6 → ℝ) i := by
  fin_cases i <;> dsimp [top,delta,omega] <;> simp [LaurentSection.scalarProduct, original, enlarged, factors, Expr.value, constant_value, coordinate_value, Fin.prod_univ_succ, mul_assoc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

private theorem enlarged_dens (z : Fin 6 → ℝ) (i : Fin 6) :
    scalarProduct enlarged z (enlarged.denominator i) = (![1,1,z 1,1,1,bottom z] : Fin 6 → ℝ) i := by
  fin_cases i <;> dsimp [bottom,delta,omega] <;> simp [LaurentSection.scalarProduct, original, enlarged, factors, Expr.value, constant_value, coordinate_value, Fin.prod_univ_succ, mul_assoc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

private theorem original_rep (z : Fin 6 → ℝ) (hd : 0 < delta z) (ht : 0 < z 1) (hb : 0 < bottom z) :
    Represents original (originals z) z := by
  have htd := mul_pos ht hd
  refine ⟨?_,?_⟩
  · intro i
    rw [original_dens]
    fin_cases i <;> first | exact zero_lt_one | exact hd | exact htd | exact hb
  · intro i
    rw [original_dens,original_nums]
    fin_cases i <;> first | exact mul_one _ | exact div_mul_cancel₀ _ hd.ne' |
      exact div_mul_cancel₀ _ htd.ne' | exact div_mul_cancel₀ _ hb.ne'

private theorem enlarged_rep (z : Fin 6 → ℝ) (ht : 0 < z 1) (hb : 0 < bottom z) :
    Represents enlarged (enlargeds z) z := by
  refine ⟨?_,?_⟩
  · intro i
    rw [enlarged_dens]
    fin_cases i <;> first | exact zero_lt_one | exact ht | exact hb
  · intro i
    rw [enlarged_dens,enlarged_nums]
    fin_cases i <;> first | exact mul_one _ | exact div_mul_cancel₀ _ ht.ne' | exact div_mul_cancel₀ _ hb.ne'

noncomputable def enlargedPoint (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let u := 1-x 0*x 1
  ![x 0,x 1/u,x 2/u,x 3/u,x 4/u,x 5/u]

structure HighChart (x p z : Fin 6 → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ z i
  firstPos : 0 < z 1
  excessPos : 0 < z 2
  projectedDeltaPos : 0 < 1+p 0*p 1
  second_eq : p 1/(1+p 0*p 1) = x 1
  original_rep : Represents original x z
  enlarged_rep : Represents enlarged p z

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
theorem exists_high_chart (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (hu : 0 < 1-x 0*x 1)
    (hH : 0 < x 5) (hcap : 1-x 0*x 1 < x 1*x 2)
    (hJ : 0 ≤ joint (x 1) (x 2/(1-x 0*x 1)) (x 5/(1-x 0*x 1))) :
    ∃ z, HighChart x (enlargedPoint x) z := by
  let u := 1-x 0*x 1
  let A := x 0
  let B := x 1
  let C := x 2/u
  let F := x 3/u
  let G := x 4/u
  let H := x 5/u
  let T := B/u
  let D := 1+A*T
  let L := T*C-D
  let p := enlargedPoint x
  have hu' : 0 < u := hu
  have hAA : 0 ≤ A := hx 0
  have hBB : 0 ≤ B := hx 1
  have hC : 0 ≤ C := div_nonneg (hx 2) hu'.le
  have hF : 0 ≤ F := div_nonneg (hx 3) hu'.le
  have hG : 0 ≤ G := div_nonneg (hx 4) hu'.le
  have hH' : 0 < H := div_pos hH hu'
  have hD : 0 < D := by dsimp [D,T]; positivity
  have hdu : u*D=1 := by dsimp only [D,T,A,B]; field_simp [hu'.ne']; dsimp [u]; ring
  have hL : 0 < L := by
    apply (mul_pos_iff_of_pos_left (sq_pos_of_pos hu')).mp
    have h : u^2*L = B*x 2-u := by
      calc
        _ = (u*T)*(u*C)-u*(u*D) := by dsimp only [L]; ring
        _ = _ := by
          rw [hdu]
          dsimp only [T,C]
          field_simp [hu'.ne']
    rw [h]
    exact sub_pos.mpr hcap
  have hT : 0 < T := by
    by_contra! ht
    nlinarith only [hL,hD,mul_nonpos_of_nonpos_of_nonneg ht hC]
  change 0 ≤ joint B C H at hJ
  have hbTd : D*B=T := by
    dsimp only [T] at hdu ⊢
    apply (mul_left_cancel₀ hu'.ne')
    rw [← mul_assoc,hdu,one_mul]
    field_simp [hu'.ne']
  have hBc : L*H ≤ D*C := by
    unfold joint at hJ
    nlinarith only [mul_nonneg hD.le hJ,congrArg (fun t => t*C*H) hbTd]
  let R := D*C/(L*H)-1
  have hR : 0 ≤ R := sub_nonneg.mpr ((le_div_iff₀ (mul_pos hL hH')).2 (by simpa using hBc))
  let z : Fin 6 → ℝ := ![A,T,L,F,G,R]
  have hδ : delta z=D := rfl
  have hω : omega z = D*C/(L*H) := by change 1+R=_; dsimp only [R]; ring
  have htC : top z=T*C := by change D+L=T*C; dsimp only [L]; ring
  have hbz : bottom z=T*L*omega z := rfl
  have hb' : 0 < bottom z := by rw [hbz]; exact mul_pos (mul_pos hT hL) (by change 0 < 1+R; positivity)
  have hbH : bottom z*H=T*D*C := by rw [hbz,hω]; field_simp [(mul_pos hL hH').ne',hL.ne',hH'.ne']
  have he : enlargeds z=p := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · change top z/T = C
      rw [htC, mul_comm, mul_div_cancel_right₀ _ hT.ne']
    · rfl
    · rfl
    · change delta z*top z/bottom z = H
      apply (div_eq_iff hb'.ne').2
      rw [hδ,htC]
      nlinarith only [hbH]
  have ho : originals z=x := by
    ext i
    fin_cases i
    · rfl
    · change T/D=B
      exact (div_eq_iff hD.ne').2 (by simpa only [mul_comm] using hbTd.symm)
    · change top z/(T*D)=x 2
      apply (div_eq_iff (mul_pos hT hD).ne').2
      rw [htC]
      dsimp only [C]
      apply mul_left_cancel₀ hu'.ne'
      rw [show u*(T*(x 2/u))=T*x 2 by field_simp [hu'.ne']]
      nlinarith only [congrArg (fun p => T*x 2*p) hdu]
    · change F/D=x 3
      dsimp only [F]
      rw [div_div, hdu, div_one]
    · change G/D=x 4
      dsimp only [G]
      rw [div_div, hdu, div_one]
    · change top z/bottom z=x 5
      apply (div_eq_iff hb'.ne').2
      have heq : x 5=u*H := by dsimp only [H]; field_simp [hu'.ne']
      rw [htC,heq]
      nlinarith only [congrArg (u*·) hbH,congrArg (fun p => T*C*p) hdu]
  have hratio : p 1/(1+p 0*p 1)=x 1 := by
    change T/D=B
    exact (div_eq_iff hD.ne').2 (by simpa only [mul_comm] using hbTd.symm)
  have hp : Represents enlarged (enlargedPoint x) z := by
    change Represents enlarged p z
    rw [← he]
    exact enlarged_rep z hT hb'
  refine ⟨z,⟨?_,hT,hL,hD,hratio,ho ▸ original_rep z hD hT hb',hp⟩⟩
  intro i
  fin_cases i <;> first | exact hAA | exact hT.le | exact hL.le | exact hF | exact hG | exact hR

theorem scale_pos_of_coordinates (z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i) (ht : 0 < z 1) (hl : 0 < z 2)
    (t l w d : ℕ) :
    0 < scalarProduct original z ![0,t,l,0,0,w,d,0] := by
  have hw : 0 < 1+z 5 := add_pos_of_pos_of_nonneg zero_lt_one (hz 5)
  have hd : 0 < 1+z 0*z 1 := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hz 0) ht.le)
  have hs : scalarProduct original z ![0,t,l,0,0,w,d,0] = z 1^t*(z 2^l*((1+z 5)^w*(1+z 0*z 1)^d)) := by
    simp [LaurentSection.scalarProduct, original, enlarged, factors, Expr.value, constant_value, coordinate_value, Fin.prod_univ_succ, mul_assoc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  rw [hs]
  exact mul_pos (pow_pos ht _) (mul_pos (pow_pos hl _) (mul_pos (pow_pos hw _) (pow_pos hd _)))

end OMA.MDO4.DoubleDCFHighParameters

namespace OMA.MDO4.ProjectiveSection

open scoped BigOperators

open SectionExpression (Expr)

open SectionPolynomial (Term value)

open FiveChamberCertificate (constant)

open FiveChamberCoordinates (power)

variable {n : ℕ}

def natTable (radix : ℕ) (codes : List ℕ) : List (Term n) :=
  codes.map fun z => ⟨((z/radix^n : ℕ) : ℤ),fun i => z/radix^i.val%radix⟩

theorem natTable_nonneg (radix : ℕ) (codes : List ℕ) : ∀ t ∈ natTable (n := n) radix codes, 0 ≤ t.coefficient := by
  intro t ht
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
  exact Int.natCast_nonneg _

end OMA.MDO4.ProjectiveSection

namespace OMA.MDO4.DoubleDCFCapLow

open SectionExpression (Expr)

open FiveChamberCertificate (coordinate sub coordinate_value sub_value)

def cap : Expr 5 := sub PrincipalNumerator.denominator (.mul (coordinate 1) (coordinate 2))

theorem cap_nonneg {x z : Fin 5 → ℝ} {u : ℝ} (h : PrincipalNumerator.Coordinates x z u)
    (hx : x 1*x 2 ≤ 1-x 0*x 1) : 0 ≤ cap.value z := by
  have hu : u = 1-x 0*x 1 := by
    have hi := h.inverse
    rw [← h.first] at hi
    have h1 := h.scaled 1 (by decide)
    nlinarith only [hi,congrArg (x 0 * ·) h1]
  have he : u^2*(cap.value z) = u-x 1*x 2 := by
    simp only [cap,sub_value,Expr.value,coordinate_value,PrincipalNumerator.denominator_value]
    calc
      _ = u*(u*(1+z 0*z 1))-(u*z 1)*(u*z 2) := by ring
      _ = _ := by rw [h.inverse,← h.scaled 1 (by decide),← h.scaled 2 (by decide),mul_one]
  apply (mul_nonneg_iff_of_pos_left (sq_pos_of_pos h.slack_pos)).1
  rw [he,hu]
  exact sub_nonneg.mpr hx

end OMA.MDO4.DoubleDCFCapLow

namespace OMA.MDO4.CanonicalContactNormalization

open scoped BigOperators Matrix

open BlockGapCoordinates (blockSets blockIndicatorInt exceptional exceptionalInt ordinary ordinaryCost expectation)

open BlockGapRelabel (Mat permutationEquiv relabelUnitary)

open RelaxedOrders (permutation)

open SpectralOrbit (Perm Unitary4)

def indicator (I J : Finset (Fin 4)) (s : Perm) : ℝ :=
  if I.image s = J then 1 else 0

noncomputable def ray (s : Perm) : ℝ :=
  ((∑ i, indicator {i} {i} s) + indicator {0,1} {0,2} s + indicator {0,1} {1,3} s
    - indicator {0,2} {0,1} s - indicator {0,2} {2,3} s) / 2

private theorem indicator_at (q : Fin 24) (I J : Finset (Fin 4)) :
    (blockIndicatorInt I J q : ℝ) = indicator I J (permutation q) := by
  unfold blockIndicatorInt indicator
  split <;> norm_num

theorem exceptional_at (q : Fin 24) : exceptional q = ray (permutation q) := by
  have h := congrArg (fun a : ℤ => (a : ℝ)) (BlockGapCoordinates.exceptionalInt_eq_blocks q)
  push_cast at h
  simp only [indicator_at] at h
  unfold exceptional ray
  linarith only [h]

theorem mean_ray (V : Unitary4) :
    expectation (weight V) exceptional = ∑ s, ray s * weight V s := by
  change (∑ q, exceptional q * weight V (permutation q)) = _
  simp_rw [exceptional_at]
  exact Equiv.sum_comp permutationEquiv (fun s => ray s * weight V s)

end OMA.MDO4.CanonicalContactNormalization

namespace OMA.MDO4.SectionExpression

open MvPolynomial PolynomialBounds SectionPolynomial

variable {s : ℕ}

namespace Expr

end Expr

def checkNonnegativeAtWith (d : Fin s → ℕ) (w : ℕ) (e : Expr s) (f : (Fin s → ℤ) → ℤ) : Bool :=
  decide (e.bound < 2^w) && (decide (∀ i, e.deg i ≤ d i) && PackedSignCertificate.checkBox d w f)

end OMA.MDO4.SectionExpression

namespace OMA.MDO4.LaurentFastValue

open scoped BigOperators

open LaurentSection (Chart cleared factors)

open SectionPolynomial (Term)

open SectionExpression (Expr)

open FiveChamberCertificate (constant constant_value)

variable {s n m : ℕ}

private def forceInteger {α : Type*} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | .ofNat a => k (.ofNat a)
  | .negSucc a => k (.negSucc a)

@[simp] private theorem forceInteger_eq {α : Type*} (x : ℤ) (k : ℤ → α) :
    forceInteger x k = k x := by cases x <;> rfl

private def forceList {α β : Type*} (f : List α) (k : List α → β) : β :=
  match f with
  | [] => k []
  | a :: l => k (a :: l)

@[simp] private theorem forceList_eq {α β : Type*} (f : List α) (k : List α → β) :
    forceList f k = k f := by cases f <;> rfl

private def powers (x : ℤ) : ℕ → ℤ → List ℤ → List ℤ
  | 0, _, acc => acc.reverse
  | n+1, t, acc => forceInteger t (fun u => powers x n (u*x) (u::acc))

private theorem powers_eq (x : ℤ) (n : ℕ) (t : ℤ) (acc : List ℤ) :
    powers x n t acc = acc.reverse ++ List.ofFn (fun i : Fin n => t*x^i.val) := by
  induction n generalizing t acc with
  | zero => simp [powers]
  | succ n ih =>
    rw [powers,forceInteger_eq,ih,List.ofFn_succ,List.reverse_cons]
    simp only [Fin.val_zero,pow_zero,mul_one,List.append_assoc,List.singleton_append,Fin.val_succ]
    congr 2
    apply congrArg List.ofFn
    funext i
    simp only [pow_succ]
    ring

private def rows : List (ℤ × ℕ) → List (List ℤ) → List (List ℤ)
  | [], acc => acc.reverse
  | (x,d)::l, acc => forceList (powers x (d+1) 1 []) (fun r => rows l (r::acc))

private theorem rows_eq (l : List (ℤ × ℕ)) (acc : List (List ℤ)) :
    rows l acc = acc.reverse ++ l.map (fun r => List.ofFn (fun i : Fin (r.2+1) => r.1^i.val)) := by
  induction l generalizing acc with
  | nil => simp [rows]
  | cons r l ih =>
    obtain ⟨x,d⟩ := r
    rw [rows,forceList_eq,ih,List.reverse_cons,powers_eq]
    simp only [List.reverse_nil,List.nil_append,one_mul,List.append_assoc,List.singleton_append,List.map_cons]

private def exponent (c : Chart s n m) (D : Fin m → ℕ) (t : Term s) (j : Fin m) : ℕ :=
  D j+(∑ i, c.numerator i j*t.powers i)-(∑ i, c.denominator i j*t.powers i)

private def cache (x : Fin m → ℤ) (d : Fin m → ℕ) : List (List ℤ) :=
  rows (List.ofFn fun j => (x j,d j)) []

private theorem cache_eq (x : Fin m → ℤ) (d : Fin m → ℕ) :
    cache x d = List.ofFn (fun j : Fin m => List.ofFn (fun i : Fin (d j+1) => (x j)^i.val)) := by
  rw [cache,rows_eq]
  simp only [List.reverse_nil,List.nil_append,List.map_ofFn]
  rfl

private def lookup (table : List (List ℤ)) (x : Fin m → ℤ) (j : Fin m) (i : ℕ) : ℤ :=
  if i = 0 then 1 else ((table.getD j.val []).getD i ((x j)^i))

private theorem lookup_cache (x : Fin m → ℤ) (d : Fin m → ℕ) (j : Fin m) (i : ℕ) :
    lookup (cache x d) x j i = (x j)^i := by
  by_cases hi : i = 0
  · simp [lookup,hi]
  · simp only [lookup,if_neg hi,cache_eq,List.getD_eq_getElem?_getD,List.getElem?_ofFn,
      dif_pos j.isLt,Option.getD_some]
    split <;> rfl

private def termValue (c : Chart s n m) (D : Fin m → ℕ) (t : Term s)
    (x : Fin m → ℤ) (table : List (List ℤ)) : ℤ :=
  (List.finRange m).foldl (fun a j => a*lookup table x j (exponent c D t j)) t.coefficient

private theorem fold_mul (f : Fin m → ℤ) (l : List (Fin m)) (a : ℤ) :
    l.foldl (fun v j => v*f j) a = a*(l.map f).prod := by
  induction l generalizing a with
  | nil => simp
  | cons j l ih => simp [ih,mul_assoc]

private theorem termValue_eq (c : Chart s n m) (D : Fin m → ℕ) (t : Term s)
    (x : Fin m → ℤ) (d : Fin m → ℕ) :
    termValue c D t x (cache x d) = t.coefficient*(∏ j, (x j)^exponent c D t j) := by
  rw [termValue,fold_mul,← List.ofFn_id,List.map_ofFn,List.prod_ofFn]
  simp only [Function.comp_apply,id_eq,lookup_cache]

private def accumulate (c : Chart s n m) (D : Fin m → ℕ) (x : Fin m → ℤ) (table : List (List ℤ)) :
    List (Term s) → ℤ → ℤ
  | [], a => a
  | t :: l, a => forceInteger (a+termValue c D t x table) (accumulate c D x table l)

def evaluateWithCaps (c : Chart s n m) (D : Fin m → ℕ) (l : List (Term s))
    (d : Fin m → ℕ) (z : Fin n → ℤ) : ℤ :=
  let x := fun j => (c.factor j).value z
  forceList (cache x d) (fun table => accumulate c D x table l 0)

theorem factors_value_at {R : Type*} [CommRing R] (c : Chart s n m) (e : Fin m → ℕ) (z : Fin n → R) :
    (factors c e).value z = ∏ j, (c.factor j).value z^e j := by
  have h : (∏ j, (c.factor j).value z^e j) =
      ((List.ofFn fun j : Fin m => FiveChamberCoordinates.power (c.factor j) (e j)).map
        (fun a => a.value z)).prod := by
    simp only [List.map_ofFn,Function.comp_def,FiveChamberCoordinates.power_value,List.prod_ofFn]
  rw [h]
  clear h
  unfold factors
  generalize (List.ofFn fun j : Fin m => FiveChamberCoordinates.power (c.factor j) (e j)) = l
  induction l with
  | nil => change (constant 1 : Expr n).value z = _; simp
  | cons a l ih =>
    change a.value z * _ = _
    rw [ih]
    rfl

private theorem accumulate_eq (c : Chart s n m) (D : Fin m → ℕ) (l : List (Term s))
    (d : Fin m → ℕ) (z : Fin n → ℤ) (a : ℤ) :
    let x := fun j => (c.factor j).value z
    accumulate c D x (cache x d) l a = a+(cleared c D l).value z := by
  dsimp only
  induction l generalizing a with
  | nil => simp [accumulate, cleared]
  | cons t l ih =>
    rw [accumulate,forceInteger_eq,ih,termValue_eq]
    change a+t.coefficient*(∏ j, (c.factor j).value z^exponent c D t j)+(cleared c D l).value z =
      a+((constant t.coefficient : Expr n).value z*(factors c (exponent c D t)).value z+(cleared c D l).value z)
    rw [constant_value,factors_value_at]
    simp [add_assoc]

theorem evaluateWithCaps_eq (c : Chart s n m) (D : Fin m → ℕ) (l : List (Term s))
    (d : Fin m → ℕ) (z : Fin n → ℤ) : evaluateWithCaps c D l d z = (cleared c D l).value z := by
  simp only [evaluateWithCaps,forceList_eq,accumulate_eq,zero_add]

end OMA.MDO4.LaurentFastValue

namespace OMA.MDO4.MixedCapCosts

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost expectation exceptional)

open SectionPolynomial (Term value)

open SectionEmbedding (liftTable)

open FiveChamberCosts (crossed joint)

open FiveFractionalBudget (spectralDff)

def first : Fin 5 ↪ Fin 13 := ⟨![0,3,4,9,11],by decide +kernel⟩

def second : Fin 5 ↪ Fin 13 := ⟨![1,3,4,9,11],by decide +kernel⟩

abbrev Budget {n : ℕ} (U : Unitary4) (axes : Fin n ↪ Fin 13) (x : Fin n → ℝ) : Prop :=
  (∑ i, x i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional

private def ace : Fin 3 ↪ Fin 5 := ⟨![0,1,3],by decide +kernel⟩

private def ade : Fin 3 ↪ Fin 5 := ⟨![0,2,3],by decide +kernel⟩

private def ecd : Fin 3 ↪ Fin 5 := ⟨![3,1,2],by decide +kernel⟩

private def cef : Fin 3 ↪ Fin 5 := ⟨![1,3,4],by decide +kernel⟩

private def acde : Fin 4 ↪ Fin 5 := ⟨![0,1,2,3],by decide +kernel⟩

private def acef : Fin 4 ↪ Fin 5 := ⟨![0,1,3,4],by decide +kernel⟩

private def acfe : Fin 4 ↪ Fin 5 := ⟨![0,1,4,3],by decide +kernel⟩

private def acf : Fin 3 ↪ Fin 5 := ⟨![0,1,4],by decide +kernel⟩

private def cde : Fin 3 ↪ Fin 5 := ⟨![1,2,3],by decide +kernel⟩

def faceDCF := liftTable ace (TripleSectionData.terms 8)

def faceCCF := liftTable cde (TripleSectionData.terms 15)

def faceMerged := liftTable acde (FourSectionData.terms 14)

structure FirstSigns (x : Fin 5 → ℝ) : Prop where
  dcfC : 0 ≤ joint (x 0) (x 1) (x 3)
  dcfD : 0 ≤ joint (x 0) (x 2) (x 3)
  merged : 0 ≤ joint (x 0) (x 1+x 2) (x 3)
  ccf : 0 < crossed (x 3) (x 1) (x 2)
  cff : 0 < crossed (x 1) (x 3) (x 4)
  ccfCD : 0 < crossed (x 3) (x 1) (x 2+x 0)
  ccfDC : 0 < crossed (x 3) (x 2) (x 1+x 0)
  cffA : 0 < crossed (x 1) (x 3) (x 4+x 0)
  faceDcf : 0 < value x faceDCF
  faceCcf : 0 < value x faceCCF
  faceFull : 0 < value x faceMerged

structure SecondSigns (x : Fin 5 → ℝ) : Prop where
  dcf : 0 ≤ joint (x 0) (x 1) (x 4)
  cff : 0 < crossed (x 1) (x 4) (x 3+x 0)

theorem first_signs (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : Budget U first x) : FirstSigns x := by
  constructor
  · simpa [FiveChamberGenerators.dcf_value,ace,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four] using
      FiveChamberGenerators.dcf_nonneg U first 0 ace (by decide +kernel) x hx hc
  · simpa [FiveChamberGenerators.dcf_value,ade,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four] using
      FiveChamberGenerators.dcf_nonneg U first 6 ade (by decide +kernel) x hx hc
  · simpa [SixChamberMergedCosts.merged,SectionExpression.Expr.value,joint,acde,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four] using
      SixChamberMergedCosts.merged_nonneg U first 0 acde (by decide +kernel) x hx hc
  · simpa [FiveChamberGenerators.crossed_value,ecd,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four] using
      FiveChamberGenerators.ccf_pos U first 0 ecd (by decide +kernel) x hx hc
  · exact SixCrossedCosts.cff_pos U false first 0 cef (by decide +kernel) x hx hc
  · simpa [SixChamberMergedCosts.shifted,SectionExpression.Expr.value,crossed,acde,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four] using
      SixChamberMergedCosts.shifted_pos U false first 0 acde (by decide +kernel) x hx hc
  · simpa [SixChamberMergedCosts.shifted,SectionExpression.Expr.value,crossed,acde,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four] using
      SixChamberMergedCosts.shifted_pos U true first 0 acde (by decide +kernel) x hx hc
  · exact SixCrossedCosts.shifted_pos U false first 0 acef (by decide +kernel) x hx hc
  · exact FiveChamberGenerators.lift_pos U 0 (TripleSectionData.axes 8) first ace ace.injective
      (by decide +kernel) _ (fun V => SparseSpecialFour.triple8 V) x hx hc
  · exact FiveChamberGenerators.lift_pos U 0 (TripleSectionData.axes 15) first cde cde.injective
      (by decide +kernel) _ (fun V => SparseSpecialFour.triple15 V) x hx hc
  · exact FiveChamberGenerators.lift_pos U 0 (FourSectionData.axes 14) first acde acde.injective
      (by decide +kernel) _ (fun V => SparseSpecialFour.row14 V) x hx hc

theorem second_signs (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : Budget U second x) : SecondSigns x := by
  constructor
  · simpa [FiveChamberGenerators.dcf_value,acf,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four] using
      FiveChamberGenerators.dcf_nonneg U second 2 acf (by decide +kernel) x hx hc
  · exact SixCrossedCosts.shifted_pos U false second 2 acfe (by decide +kernel) x hx hc

theorem spectral_nonneg {a f g : ℝ} (ha : 0 ≤ a) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : 0 < crossed a f g) : 0 ≤ spectralDff a f g :=
  (SixDisjointCosts.spectral_pos_of_crossed ha hf hg h).le

theorem weighted_spectral_nonneg {a f g : ℝ} (ha : 0 ≤ a) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : 0 < crossed a f g) : 0 ≤ (1+f)*(1+g)*spectralDff a f g :=
  mul_nonneg (mul_nonneg (add_nonneg zero_le_one hf) (add_nonneg zero_le_one hg))
    (spectral_nonneg ha hf hg h)

end OMA.MDO4.MixedCapCosts

namespace OMA.MDO4.PrincipalNumerator

open scoped BigOperators Matrix

open SectionExpression (Expr)

open SectionPolynomial (Term value value_nonneg)

open FiveChamberCertificate (constant coordinate constant_value coordinate_value)

open FiveChamberCoordinates (power power_value)

def freeDegree (t : Term 5) : ℕ := t.powers 1+t.powers 2+t.powers 3+t.powers 4

private def cleared (D : ℕ) : List (Term 5) → Expr 5
  | [] => constant 0
  | t :: l => .add (.mul (.table [t]) (power denominator (D-freeDegree t))) (cleared D l)

private theorem term_identity (x z : Fin 5 → ℝ) (u : ℝ) (h : Coordinates x z u)
    (D : ℕ) (t : Term 5) (ht : freeDegree t ≤ D) :
    value x [t] = u^D*(value z [t]*(denominator.value z)^(D-freeDegree t)) := by
  have hscale : value x [t] = u^(freeDegree t)*value z [t] := by
    simp only [freeDegree,value,add_zero,Fin.prod_univ_five,h.first,h.scaled 1 (by decide),
      h.scaled 2 (by decide),h.scaled 3 (by decide),h.scaled 4 (by decide),pow_add,mul_pow]
    ring
  have hden : u*denominator.value z = 1 := by simpa only [denominator_value] using h.inverse
  let e := D-freeDegree t
  have hD : u^D = u^(freeDegree t)*u^e := by
    rw [← pow_add,show freeDegree t+e = D from Nat.add_sub_of_le ht]
  calc
    _ = u^(freeDegree t)*value z [t] := hscale
    _ = u^(freeDegree t)*value z [t]*(u^e*(denominator.value z)^e) := by
      rw [← mul_pow,hden,one_pow,mul_one]
    _ = _ := by rw [hD]; ring

private theorem cleared_value (x z : Fin 5 → ℝ) (u : ℝ) (h : Coordinates x z u)
    (D : ℕ) (l : List (Term 5)) (hD : ∀ t ∈ l, freeDegree t ≤ D) :
    value x l = u^D*(cleared D l).value z := by
  induction l with
  | nil => simp [cleared,value]
  | cons t l ih =>
    have h₁ := term_identity x z u h D t (hD _ List.mem_cons_self)
    have h₂ := ih (fun t ht => hD t (List.mem_cons_of_mem _ ht))
    simp only [value,add_zero] at h₁
    simp only [cleared,Expr.value,power_value,value,add_zero, ← h₂, mul_add]
    rw [← h₁]

variable {k : ℕ}

private def weighted (g : Fin k → Expr 5) : List (Term 5 × Fin k) → Expr 5
  | [] => constant 0
  | (t,i) :: l => .add (.mul (.table [t]) (g i)) (weighted g l)

private theorem weighted_nonneg (g : Fin k → Expr 5) (z : Fin 5 → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hg : ∀ i, 0 ≤ (g i).value z) (l : List (Term 5 × Fin k))
    (hl : ∀ t ∈ l, 0 ≤ t.1.coefficient) : 0 ≤ (weighted g l).value z := by
  induction l with
  | nil => simp [weighted]
  | cons t l ih =>
    obtain ⟨t,i⟩ := t
    have ht : 0 ≤ value z [t] := value_nonneg z hz [t] (fun p hp =>
      (List.mem_singleton.mp hp).symm ▸ hl _ List.mem_cons_self)
    exact add_nonneg (mul_nonneg ht (hg i)) (ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)))

def check (d D q : ℕ) (p r : List (Term 5)) (g : Fin k → Expr 5) (l : List (Term 5 × Fin k)) : Bool :=
  decide (0 < q) && p.all (fun t => decide (freeDegree t ≤ D)) &&
    r.all (fun t => decide (0 ≤ t.coefficient)) && l.all (fun t => decide (0 ≤ t.1.coefficient)) &&
    SectionExpression.check d (.mul (constant (q : ℤ)) (cleared D p)) (.add (.table r) (weighted g l))

theorem nonneg_of_check (d D q : ℕ) (p r : List (Term 5)) (g : Fin k → Expr 5) (l : List (Term 5 × Fin k))
    (hc : check d D q p r g l = true) (x z : Fin 5 → ℝ) (u : ℝ) (h : Coordinates x z u)
    (hz : ∀ i, 0 ≤ z i) (hg : ∀ i, 0 ≤ (g i).value z) : 0 ≤ value x p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨hq,hD⟩,hr⟩,hl⟩,he⟩ := hc
  have hid := SectionExpression.value_eq_of_check d _ _ he z
  simp only [Expr.value,constant_value,Int.cast_natCast] at hid
  have hR : 0 ≤ (q:ℝ)*(cleared D p).value z := hid ▸ add_nonneg (value_nonneg z hz r hr)
    (weighted_nonneg g z hz hg l hl)
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  rw [cleared_value x z u h D p hD]
  exact mul_nonneg (pow_nonneg h.slack_pos.le _) ((mul_nonneg_iff_of_pos_left hq').mp hR)

end OMA.MDO4.PrincipalNumerator

namespace OMA.MDO4.MixedCapParameters

open MixedCapCosts (Budget first second FirstSigns SecondSigns)

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open BudgetSymmetry (stabilizerUnitary)

open SixChamberProjection (projected projected_budget)

def axes := SixSectionData.axes 22

def keep : Fin 5 ↪ Fin 6 := ⟨![0,1,2,3,4],by decide +kernel⟩

def keepFirst : Fin 5 ↪ Fin 6 := ⟨![0,2,3,4,5],by decide +kernel⟩

def keepSecond : Fin 5 ↪ Fin 6 := ⟨![1,2,3,4,5],by decide +kernel⟩

noncomputable def slack (x : Fin 6 → ℝ) := 1-x 0*x 1

noncomputable def normalized (x : Fin 6 → ℝ) (i : Fin 6) :=
  if i = 0 then x 0 else x i/slack x

def firstPoint (z : Fin 6 → ℝ) : Fin 5 → ℝ := ![z 0,z 2,z 3,z 4,z 5]

def secondPoint (b : ℝ) (z : Fin 6 → ℝ) : Fin 5 → ℝ := ![b,z 2,z 3,z 4,z 5]

abbrev reducedUnitary (U : Unitary4) := stabilizerUnitary 0 U

structure Projection (U : Unitary4) (x : Fin 6 → ℝ) : Prop where
  coordinates : PrincipalNumerator.Coordinates (x ∘ keep) (normalized x ∘ keep) (slack x)
  nonneg : ∀ i, 0 ≤ normalized x i
  first_budget : Budget (reducedUnitary U) first (firstPoint (normalized x))
  second_budget : Budget (reducedUnitary U) second (secondPoint (x 1) (normalized x))

theorem projection (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : Budget U axes x) : Projection U x := by
  obtain ⟨hu,hA,hcostA⟩ := projected_budget U axes 0 1 (by decide) (by decide +kernel) x hx hc
  obtain ⟨_,hB,hcostB⟩ := projected_budget U axes 1 0 (by decide) (by decide +kernel) x hx hc
  rw [mul_comm (x 1) (x 0)] at hB hcostB
  have H : 0 < slack x := hu
  have hpos (i : Fin 6) : 0 ≤ normalized x i := by
    unfold normalized
    split
    · exact hx 0
    · exact div_nonneg (hx i) H.le
  have hd : slack x*(1+normalized x 0*normalized x 1) = 1 := by
    change slack x*(1+x 0*(x 1/slack x))=1
    field_simp [H.ne']
    dsimp only [slack]
    ring
  have heA : projected axes 1 x (slack x) ∘ keepFirst = firstPoint (normalized x) := by
    funext i
    fin_cases i <;> rfl
  have heB : projected axes 0 x (slack x) ∘ keepSecond = secondPoint (x 1) (normalized x) := by
    funext i
    fin_cases i <;> rfl
  refine ⟨⟨H,rfl,?_,hd⟩,hpos,?_,?_⟩
  · intro i hi
    have hkeep : keep i ≠ 0 := by
      intro h
      exact hi (keep.injective (show keep i=keep 0 from h))
    change x (keep i) = slack x*normalized x (keep i)
    rw [normalized,if_neg hkeep]
    field_simp [H.ne']
  · rw [← heA]
    exact SectionEmbedding.restrict_budget U 0 first axes keepFirst (by decide +kernel) _ hA hcostA
  · rw [← heB]
    exact SectionEmbedding.restrict_budget U 0 second axes keepSecond (by decide +kernel) _ hB hcostB

theorem first_nonneg {x : Fin 6 → ℝ} (hx : ∀ i, 0 ≤ x i) (i : Fin 5) : 0 ≤ firstPoint x i := by
  fin_cases i <;> exact hx _

theorem second_nonneg {x : Fin 6 → ℝ} {b : ℝ} (hb : 0 ≤ b) (hx : ∀ i, 0 ≤ x i)
    (i : Fin 5) : 0 ≤ secondPoint b x i := by
  fin_cases i <;> first | exact hb | exact hx _

theorem budget_after_zero (U : Unitary4) (a : Fin 5 ↪ Fin 13) (z : Fin 5 → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hc : Budget U a z) : Budget U a (Function.update z 4 0) := by
  apply lt_of_le_of_lt _ hc
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (ordinaryCost_nonneg U _)
  by_cases hi : i=4
  · subst i
    simpa only [Function.update_self] using hz 4
  · rw [Function.update_of_ne hi]

theorem first_low_signs (U : Unitary4) (x : Fin 6 → ℝ) (p : Projection U x) :
    let z := normalized x ∘ keep
    FirstSigns ![z 0,z 2,z 3,z 4,0] := by
  let y := firstPoint (normalized x)
  have hy : ∀ i, 0 ≤ y i := first_nonneg p.nonneg
  have hy' (i : Fin 5) : 0 ≤ Function.update y 4 0 i := by
    by_cases h : i=4
    · subst i
      simp
    · simpa only [Function.update_of_ne h] using hy i
  have hs := MixedCapCosts.first_signs (reducedUnitary U) (Function.update y 4 0) hy'
    (budget_after_zero _ _ y hy p.first_budget)
  have he : Function.update y 4 0 = (![(normalized x) 0,(normalized x) 2,(normalized x) 3,(normalized x) 4,0] : Fin 5 → ℝ) := by
    funext i
    fin_cases i <;> rfl
  rw [he] at hs
  exact hs

end OMA.MDO4.MixedCapParameters

namespace OMA.MDO4.CompactMixedCapGenerators

open SectionExpression (Expr)

open SectionPolynomial (Term value)

open MixedCapCosts (FirstSigns SecondSigns spectral_nonneg weighted_spectral_nonneg)

open MixedCapParameters (firstPoint secondPoint keepFirst)

open FiveChamberCertificate (constant coordinate sub constant_value coordinate_value sub_value)

open FiveChamberCoordinates (power power_value)

open FiveChamberCosts (crossed joint)

open FiveFractionalBudget (spectralDff)

variable {s : ℕ}

private def jointExpr (a f g : Expr s) := sub (.add f g) (.mul (.mul a f) g)

private def crossedExpr (a f g : Expr s) : Expr s :=
  .add (.mul (.add (constant 1) f) (.add (constant 1) g)) (.mul a (sub (constant 1) (.mul f g)))

private def spectralExpr (a f g : Expr s) : Expr s :=
  .add (.add (.mul (.add (.add (.mul a a) a) (constant 1)) (.add f g)) (.add a (constant 1)))
    (.mul (.mul (sub (.add (constant 1) a) (.mul (.mul (constant 2) a) a)) f) g)

private def weightedSpectral (a f g : Expr s) : Expr s :=
  .mul (.mul (.add (constant 1) f) (.add (constant 1) g)) (spectralExpr a f g)

private def liftedCrossed (a f g u t : Expr s) : Expr s :=
  .add (.mul (.add (constant 1) f) (.add (.mul u (.add (constant 1) g)) t))
    (.mul a (sub (.mul u (sub (constant 1) (.mul f g))) (.mul t f)))

private def liftedSpectral (a f g u t : Expr s) : Expr s :=
  .add (.add (.mul (.add (.add (.mul a a) a) (constant 1)) (.add (.mul u (.add f g)) t))
    (.mul (.add a (constant 1)) u))
    (.mul (.mul (sub (.add (constant 1) a) (.mul (.mul (constant 2) a) a)) f) (.add (.mul u g) t))

private theorem joint_value (p : Fin s → ℝ) (a f g : Expr s) :
    (jointExpr a f g).value p = joint (a.value p) (f.value p) (g.value p) := by
  simp [jointExpr, joint, Expr.value]

private theorem crossed_value (p : Fin s → ℝ) (a f g : Expr s) :
    (crossedExpr a f g).value p = crossed (a.value p) (f.value p) (g.value p) := by
  simp [crossedExpr, crossed, sub_value, Expr.value]

private theorem spectral_value (p : Fin s → ℝ) (a f g : Expr s) :
    (spectralExpr a f g).value p = spectralDff (a.value p) (f.value p) (g.value p) := by
  simp [spectralExpr, spectralDff, sub_value, Expr.value]
  ring

private theorem weighted_value (p : Fin s → ℝ) (a f g : Expr s) :
    (weightedSpectral a f g).value p =
      (1+f.value p)*(1+g.value p)*spectralDff (a.value p) (f.value p) (g.value p) := by
  simp [weightedSpectral, spectral_value, Expr.value]

private theorem lifted_crossed_value (p : Fin s → ℝ) (a f g u t : Expr s) (b : ℝ)
    (h : u.value p*b=t.value p) :
    (liftedCrossed a f g u t).value p = u.value p * crossed (a.value p) (f.value p) (g.value p+b) := by
  simp [liftedCrossed, crossed, Expr.value, sub_value, ← h]
  ring

private theorem lifted_spectral_value (p : Fin s → ℝ) (a f g u t : Expr s) (b : ℝ)
    (h : u.value p*b=t.value p) :
    (liftedSpectral a f g u t).value p = u.value p * spectralDff (a.value p) (f.value p) (g.value p+b) := by
  simp [liftedSpectral, spectralDff, Expr.value, sub_value, ← h]
  ring

private def lowExpr : Fin 19 → Expr 5 :=
  ![(crossedExpr (coordinate 4) (coordinate 2) (Expr.add (coordinate 3) (coordinate 0))),
    (spectralExpr (coordinate 4) (coordinate 2) (Expr.add (coordinate 3) (coordinate 0))),
    (crossedExpr (coordinate 4) (coordinate 3) (Expr.add (coordinate 2) (coordinate 0))),
    (spectralExpr (coordinate 4) (coordinate 3) (Expr.add (coordinate 2) (coordinate 0))),
    (crossedExpr (coordinate 4) (coordinate 2) (coordinate 3)),
    (spectralExpr (coordinate 2) (coordinate 4) (Expr.add (constant 0) (coordinate 0))),
    (weightedSpectral (coordinate 2) (coordinate 4) (Expr.add (constant 0) (coordinate 0))),
    (jointExpr (coordinate 0) (coordinate 2) (coordinate 4)),
    (jointExpr (coordinate 0) (coordinate 3) (coordinate 4)),
    (jointExpr (coordinate 0) (Expr.add (coordinate 2) (coordinate 3)) (coordinate 4)),
    (sub (Expr.add (constant 1) (Expr.mul (coordinate 0) (coordinate 1))) (Expr.mul (coordinate 1) (coordinate 2))),
    (power (sub (coordinate 0) (coordinate 2)) 2),
    (power (sub (coordinate 0) (constant 1)) 2),
    (power (sub (coordinate 2) (coordinate 4)) 2),
    (power (sub (coordinate 2) (constant 1)) 2),
    (power (sub (coordinate 3) (coordinate 4)) 2),
    (power (sub (coordinate 1) (Expr.mul (Expr.add (constant 1) (Expr.mul (coordinate 0) (coordinate 1))) (coordinate 2))) 2),
    (power (sub (coordinate 1) (Expr.mul (Expr.add (constant 1) (Expr.mul (coordinate 0) (coordinate 1))) (coordinate 4))) 2),
    (power (sub (coordinate 1) (Expr.mul (Expr.add (constant 1) (Expr.mul (coordinate 0) (coordinate 1))) (constant 1))) 2)]

def low (j : Fin 19) : List (Term 5) := CompactCoefficientExpressions.terms (lowExpr j)

theorem low_nonneg (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : FirstSigns ![x 0,x 2,x 3,x 4,0]) (hcap : 0 ≤ 1+x 0*x 1-x 1*x 2)
    (j : Fin 19) : 0 ≤ value x (low j) := by
  rw [low,CompactCoefficientExpressions.value_terms]
  fin_cases j <;> simp only [lowExpr,Matrix.cons_val_zero',Matrix.cons_val_succ',
    joint_value,crossed_value,spectral_value,weighted_value,Expr.value,
    power_value,coordinate_value,sub_value,constant_value,Int.cast_one,Int.cast_zero]
  · exact h.ccfCD.le
  · exact spectral_nonneg (hx 4) (hx 2) (add_nonneg (hx 3) (hx 0)) h.ccfCD
  · exact h.ccfDC.le
  · exact spectral_nonneg (hx 4) (hx 3) (add_nonneg (hx 2) (hx 0)) h.ccfDC
  · exact h.ccf.le
  · exact spectral_nonneg (hx 2) (hx 4) (add_nonneg (le_refl 0) (hx 0)) h.cffA
  · exact weighted_spectral_nonneg (hx 2) (hx 4) (add_nonneg (le_refl 0) (hx 0)) h.cffA
  · exact h.dcfC
  · exact h.dcfD
  · exact h.merged
  · exact hcap
  · exact sq_nonneg ((x 0)-(x 2))
  · exact sq_nonneg ((x 0)-1)
  · exact sq_nonneg ((x 2)-(x 4))
  · exact sq_nonneg ((x 2)-1)
  · exact sq_nonneg ((x 3)-(x 4))
  · exact sq_nonneg ((x 1)-(1+(x 0)*(x 1))*(x 2))
  · exact sq_nonneg ((x 1)-(1+(x 0)*(x 1))*(x 4))
  · exact sq_nonneg ((x 1)-(1+(x 0)*(x 1))*1)

private def highExpr : Fin 19 → Expr 6 :=
  ![(crossedExpr (coordinate 4) (coordinate 2) (Expr.add (coordinate 3) (coordinate 0))),
    (spectralExpr (coordinate 4) (coordinate 2) (Expr.add (coordinate 3) (coordinate 0))),
    (weightedSpectral (coordinate 4) (coordinate 2) (Expr.add (coordinate 3) (coordinate 0))),
    (crossedExpr (coordinate 4) (coordinate 3) (Expr.add (coordinate 2) (coordinate 0))),
    (spectralExpr (coordinate 4) (coordinate 3) (Expr.add (coordinate 2) (coordinate 0))),
    (weightedSpectral (coordinate 4) (coordinate 3) (Expr.add (coordinate 2) (coordinate 0))),
    (crossedExpr (coordinate 4) (coordinate 2) (coordinate 3)),
    (spectralExpr (coordinate 4) (coordinate 2) (coordinate 3)),
    (weightedSpectral (coordinate 4) (coordinate 2) (coordinate 3)),
    (crossedExpr (coordinate 2) (coordinate 4) (Expr.add (coordinate 5) (coordinate 0))),
    (spectralExpr (coordinate 2) (coordinate 4) (Expr.add (coordinate 5) (coordinate 0))),
    (liftedCrossed (coordinate 2) (coordinate 5) (coordinate 4) (Expr.add (constant 1) (Expr.mul (coordinate 0) (coordinate 1))) (coordinate 1)),
    (liftedSpectral (coordinate 2) (coordinate 5) (coordinate 4) (Expr.add (constant 1) (Expr.mul (coordinate 0) (coordinate 1))) (coordinate 1)),
    (crossedExpr (coordinate 2) (coordinate 4) (coordinate 5)),
    (spectralExpr (coordinate 2) (coordinate 4) (coordinate 5)),
    (weightedSpectral (coordinate 2) (coordinate 4) (coordinate 5)),
    (Expr.table (SectionEmbedding.liftTable keepFirst MixedCapCosts.faceMerged)),
    (Expr.table (SectionEmbedding.liftTable keepFirst MixedCapCosts.faceDCF)),
    (Expr.table (SectionEmbedding.liftTable keepFirst MixedCapCosts.faceCCF))]

def high (j : Fin 19) : List (Term 6) := CompactCoefficientExpressions.terms (highExpr j)

theorem high_nonneg (p : Fin 6 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : FirstSigns (firstPoint p))
    (hs2 : SecondSigns (secondPoint (p 1/(1+p 0*p 1)) p))
    (j : Fin 19) : 0 ≤ value p (high j) := by
  have hd : 0 < 1+p 0*p 1 := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hp 0) (hp 1))
  have hb : (1+p 0*p 1)*(p 1/(1+p 0*p 1)) = p 1 := by
    rw [mul_comm,div_mul_cancel₀ _ hd.ne']
  have he : p ∘ keepFirst = firstPoint p := by
    funext i
    fin_cases i <;> rfl
  rw [high,CompactCoefficientExpressions.value_terms]
  fin_cases j <;> simp only [highExpr,Matrix.cons_val_zero',Matrix.cons_val_succ',
    crossed_value,spectral_value,weighted_value,Expr.value,coordinate_value]
  · exact hs.ccfCD.le
  · exact spectral_nonneg (hp 4) (hp 2) (add_nonneg (hp 3) (hp 0)) hs.ccfCD
  · exact weighted_spectral_nonneg (hp 4) (hp 2) (add_nonneg (hp 3) (hp 0)) hs.ccfCD
  · exact hs.ccfDC.le
  · exact spectral_nonneg (hp 4) (hp 3) (add_nonneg (hp 2) (hp 0)) hs.ccfDC
  · exact weighted_spectral_nonneg (hp 4) (hp 3) (add_nonneg (hp 2) (hp 0)) hs.ccfDC
  · exact hs.ccf.le
  · exact spectral_nonneg (hp 4) (hp 2) (hp 3) hs.ccf
  · exact weighted_spectral_nonneg (hp 4) (hp 2) (hp 3) hs.ccf
  · exact hs.cffA.le
  · exact spectral_nonneg (hp 2) (hp 4) (add_nonneg (hp 5) (hp 0)) hs.cffA
  · rw [lifted_crossed_value _ _ _ _ _ _ (p 1/(1+p 0*p 1))
      (by simpa only [coordinate_value,Expr.value,constant_value,Int.cast_one] using hb)]
    simpa only [coordinate_value,Expr.value,constant_value,Int.cast_one] using! mul_nonneg hd.le (hs2.cff.le)
  · rw [lifted_spectral_value _ _ _ _ _ _ (p 1/(1+p 0*p 1))
      (by simpa only [coordinate_value,Expr.value,constant_value,Int.cast_one] using hb)]
    simpa only [coordinate_value,Expr.value,constant_value,Int.cast_one] using! mul_nonneg hd.le (spectral_nonneg (hp 2) (hp 5) (add_nonneg (hp 4) (div_nonneg (hp 1) hd.le)) hs2.cff)
  · exact hs.cff.le
  · exact spectral_nonneg (hp 2) (hp 4) (hp 5) hs.cff
  · exact weighted_spectral_nonneg (hp 2) (hp 4) (hp 5) hs.cff
  · rw [SectionEmbedding.value_lift keepFirst keepFirst.injective,he]
    exact hs.faceFull.le
  · rw [SectionEmbedding.value_lift keepFirst keepFirst.injective,he]
    exact hs.faceDcf.le
  · rw [SectionEmbedding.value_lift keepFirst keepFirst.injective,he]
    exact hs.faceCcf.le

end OMA.MDO4.CompactMixedCapGenerators

namespace OMA.MDO4.HighCapCone

open SectionExpression (Expr)

open SectionPolynomial (Term value)

open FiveChamberCertificate (constant coordinate sub)

open DoubleDCFHighParameters (HighChart original enlarged)

open LaurentSection (scalarProduct)

variable {k : ℕ}

set_option maxRecDepth 28000 in
set_option maxHeartbeats 8000000 in
def powers (d : Fin 4 → ℕ) : Fin 8 → ℕ := ![0,d 0,d 1,0,0,d 2,d 3,0]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 8000000 in
structure Certificate (k : ℕ) where
  targetPowers : Fin 4 → ℕ
  costPowers : Fin k → Fin 4 → ℕ
  multiplier : ℕ
  radix : ℕ
  weights : List (Fin k × List ℕ)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 8000000 in
def costExpr (c : Certificate k) (g : Fin k → List (Term 6)) (j : Fin k) : Expr 6 :=
  LaurentSection.cleared enlarged (powers (c.costPowers j)) (g j)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 8000000 in
private def weighted (c : Certificate k) (g : Fin k → List (Term 6)) :
    List (Fin k × List ℕ) → Expr 6
  | [] => constant 0
  | (i,ws) :: rest =>
    .add (.mul (.table (ProjectiveSection.natTable c.radix ws)) (costExpr c g i)) (weighted c g rest)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 8000000 in
def residual (c : Certificate k) (q : List (Term 6)) (g : Fin k → List (Term 6)) : Expr 6 :=
  sub (.mul (constant c.multiplier) (LaurentSection.cleared original (powers c.targetPowers) q))
    (.add (.mul (constant c.multiplier) (.mul (coordinate 1) (coordinate 1))) (weighted c g c.weights))

set_option maxRecDepth 28000 in
set_option maxHeartbeats 8000000 in
private theorem scale_pos {x p z : Fin 6 → ℝ} (h : HighChart x p z) (d : Fin 4 → ℕ) :
    0 < scalarProduct original z (powers d) :=
  DoubleDCFHighParameters.scale_pos_of_coordinates z h.nonneg h.firstPos h.excessPos _ _ _ _

set_option maxRecDepth 28000 in
set_option maxHeartbeats 8000000 in
private theorem cost_nonneg (c : Certificate k) (g : Fin k → List (Term 6))
    (hb : ∀ j t, t ∈ g j → LaurentSection.termBound enlarged (powers (c.costPowers j)) t)
    {x p z : Fin 6 → ℝ} (h : HighChart x p z)
    (hg : ∀ i, 0 ≤ value p (g i)) (j : Fin k) : 0 ≤ (costExpr c g j).value z := by
  rw [costExpr,LaurentSection.cleared_value enlarged _ _ p z h.enlarged_rep (hb j)]
  have same : enlarged.factor = original.factor := rfl
  have he : scalarProduct enlarged z (powers (c.costPowers j)) = scalarProduct original z (powers (c.costPowers j)) := by
    unfold scalarProduct
    rw [same]
  rw [he]
  have hs := scale_pos h (c.costPowers j)
  exact mul_nonneg hs.le (hg j)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 8000000 in
private theorem weighted_nonneg (c : Certificate k) (g : Fin k → List (Term 6))
    {z : Fin 6 → ℝ} (hz : ∀ i, 0 ≤ z i) (hg : ∀ j, 0 ≤ (costExpr c g j).value z)
    (l : List (Fin k × List ℕ)) : 0 ≤ (weighted c g l).value z := by
  induction l with
  | nil => simp [weighted]
  | cons pair rest ih =>
    obtain ⟨i,ws⟩ := pair
    exact add_nonneg (mul_nonneg (SectionPolynomial.value_nonneg z hz _
      (ProjectiveSection.natTable_nonneg c.radix ws)) (hg i)) ih

set_option maxRecDepth 28000 in
set_option maxHeartbeats 8000000 in
theorem positive (c : Certificate k) (q : List (Term 6)) (g : Fin k → List (Term 6))
    (hq : ∀ t ∈ q, LaurentSection.termBound original (powers c.targetPowers) t)
    (hb : ∀ j t, t ∈ g j → LaurentSection.termBound enlarged (powers (c.costPowers j)) t)
    (hm : 0 < c.multiplier) (box : Fin 6 → ℕ) (width : ℕ)
    (hs : SectionExpression.checkNonnegativeAt box width (residual c q g) = true)
    {x p z : Fin 6 → ℝ} (h : HighChart x p z) (hg : ∀ j, 0 ≤ value p (g j)) :
    0 < value x q := by
  have hr := SectionExpression.nonneg_of_checkNonnegativeAt box width _ hs z h.nonneg
  have he := LaurentSection.cleared_value original _ q x z h.original_rep hq
  have hw := weighted_nonneg c g h.nonneg (cost_nonneg c g hb h hg) c.weights
  have hm' : (0:ℝ) < c.multiplier := by exact_mod_cast hm
  have ha := mul_pos hm' (mul_pos h.firstPos h.firstPos)
  simp only [residual,FiveChamberCertificate.sub_value,Expr.value,FiveChamberCertificate.coordinate_value,
    FiveChamberCertificate.constant_value,Int.cast_natCast,he] at hr
  exact (mul_pos_iff_of_pos_left (scale_pos h c.targetPowers)).1
    ((mul_pos_iff_of_pos_left hm').1 (by linarith only [hw,ha,hr]))

end OMA.MDO4.HighCapCone

namespace OMA.MDO4.CompactMixedCapHigh

open CompactMixedCapGenerators (high)

open MixedCapParameters (axes normalized firstPoint secondPoint)

open SixSectionData (terms)

open DoubleDCFHighParameters (original enlarged)

set_option maxRecDepth 52000 in
set_option maxHeartbeats 0 in
private def cert : HighCapCone.Certificate 19 := ⟨![4, 2, 2, 7],
  ![![1, 0, 0, 0], ![1, 0, 0, 0], ![2, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![2, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![2, 0, 0, 0], ![2, 1, 1, 0], ![3, 1, 1, 0], ![2, 1, 1, 0], ![3, 1, 1, 0], ![2, 1, 1, 0], ![3, 1, 1, 0], ![4, 2, 2, 0], ![3, 0, 0, 0], ![3, 0, 0, 0], ![3, 0, 0, 0]], 16, 7,
  [(0,[120400, 489860, 254611, 708743, 607901, 2473436, 826105, 2841230, 1767598, 1447923, 622421, 1884962, 1195875, 3799204]),
   (1,[252553, 706391, 1294202, 706300, 134862, 824047, 118111, 269374, 958063, 151432, 151783, 470774, 252283]),
   (2,[941312, 605172, 151383]),
   (3,[706587, 943992, 1078448, 3294914, 607901, 2589069, 120064, 1179248, 1412488, 5059656, 841099, 154119, 11295102, 4841214, 254667,
      706398, 3530317, 2708741, 607866, 941893, 4473428, 5412562, 977677, 353656, 6002873, 7294954, 387375, 2473508, 5196242, 3683612,
      2353801, 4723588, 3328607, 3061656, 4236088, 944079, 1902078, 977693, 942021, 1900020, 975635, 473386, 941924]),
   (4,[588595, 2118081, 487802, 2118130, 487809, 1764847, 1429050, 252609, 370216, 1647444, 1664307, 840820, 151733, 2118048, 3176945,
      3193752, 1882758, 2353410, 1429025, 1294521, 471034, 353337]),
   (5,[3882481, 1311010, 605172, 117812, 134619, 588317, 117771, 235427, 958128, 621988, 117737]),
   (6,[2824332, 370510]),
   (7,[2588733]),
   (8,[504340]),
   (9,[591339, 1059877, 826693, 1078798, 120505, 1549100, 1549443, 237854, 1412293, 1193802, 353110, 2369950, 943714, 3784097, 235469,
      1428766, 943722, 1431125]),
   (10,[120099, 605451, 1412530, 958447, 1883175, 1899591, 134562, 118098, 2017289, 353739, 135248, 487810, 941949, 2017597, 355413,
      487811, 355756, 960808, 941649, 1664350, 237772, 254579, 473413, 725518]),
   (11,[118685, 591437, 608244, 355705, 255255, 135548, 1431053, 2254645, 3885519, 3765812, 355713, 136922, 1411951, 1546407, 473706,
      1883436]),
   (12,[588938, 118734, 1412489, 471305]),
   (13,[1431787, 707028, 943999, 2353729, 591395, 1414644, 941990, 356146, 135597, 1765779]),
   (14,[1412873, 959084, 941640, 1899982, 942326, 959133, 706643, 725167]),
   (15,[353297]),
   (16,[1428651, 1899296, 1916103, 1176602, 3075793, 1563163, 2470693, 3311043, 941305, 2840496, 1916111, 2705999, 5664031]),
   (17,[4151442, 2605548, 2622355, 3916152, 504339]),
   (18,[487459, 353059, 5647216, 1899255, 2117754, 1882464, 3781655])]⟩

set_option maxRecDepth 52000 in
set_option maxHeartbeats 0 in
private def box : Fin 6 → ℕ := ![10, 11, 5, 3, 2, 2]

set_option maxRecDepth 52000 in
set_option maxHeartbeats 0 in
private def width := 23

set_option maxRecDepth 52000 in
set_option maxHeartbeats 0 in
private theorem bounded : (terms 22).all (fun t => decide
    (LaurentSection.termBound original (HighCapCone.powers cert.targetPowers) t)) = true := by
  decide +kernel

set_option maxRecDepth 52000 in
set_option maxHeartbeats 0 in
private theorem costBounded (j : Fin 19) : (high j).all (fun t => decide
    (LaurentSection.termBound enlarged (HighCapCone.powers (cert.costPowers j)) t)) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 52000 in
set_option maxHeartbeats 0 in
private def forceInt {α : Type*} (x : ℤ) (f : ℤ → α) : α :=
  match x with
  | .ofNat n => f (.ofNat n)
  | .negSucc n => f (.negSucc n)

set_option maxRecDepth 52000 in
set_option maxHeartbeats 0 in
private theorem forceInt_eq {α : Type*} (x : ℤ) (f : ℤ → α) : forceInt x f = f x := by
  cases x <;> rfl

set_option maxRecDepth 52000 in
set_option maxHeartbeats 0 in
private def conic {k : ℕ} (c : HighCapCone.Certificate k) (g : Fin k → List (SectionPolynomial.Term 6)) :
    List (Fin k × List ℕ) → SectionExpression.Expr 6
  | [] => FiveChamberCertificate.constant 0
  | (j,l) :: rest => .add (.mul (.table (ProjectiveSection.natTable c.radix l)) (HighCapCone.costExpr c g j))
      (conic c g rest)

set_option maxRecDepth 52000 in
set_option maxHeartbeats 0 in
private def cached (C : LaurentSection.Chart 6 6 8) (d : Fin 4 → ℕ) :=
  fun (q : List (SectionPolynomial.Term 6)) (z : Fin 6 → ℤ) =>
    LaurentFastValue.evaluateWithCaps C (HighCapCone.powers d) q ![2,4,2,3,2,2,7,5] z

set_option maxRecDepth 52000 in
set_option maxHeartbeats 0 in
private def conicFast {k : ℕ} (c : HighCapCone.Certificate k) (g : Fin k → List (SectionPolynomial.Term 6))
    (z : Fin 6 → ℤ) : List (Fin k × List ℕ) → ℤ → ℤ
  | [], a => a
  | (j,l) :: rest, a => forceInt
      (a + SectionPolynomial.value z (ProjectiveSection.natTable c.radix l) *
        cached enlarged (c.costPowers j) (g j) z) (conicFast c g z rest)

set_option maxRecDepth 52000 in
set_option maxHeartbeats 0 in
private theorem conicFast_eq {k : ℕ} (c : HighCapCone.Certificate k) (g : Fin k → List (SectionPolynomial.Term 6))
    (z : Fin 6 → ℤ) (l : List (Fin k × List ℕ)) (a : ℤ) :
    conicFast c g z l a = a+(conic c g l).value z := by
  induction l generalizing a with
  | nil => simp [conicFast,conic]
  | cons t l ih =>
    rcases t with ⟨j,l'⟩
    simp only [conicFast,forceInt_eq,ih,conic,SectionExpression.Expr.value,cached,
      LaurentFastValue.evaluateWithCaps_eq, HighCapCone.costExpr, add_assoc]

set_option maxRecDepth 52000 in
set_option maxHeartbeats 0 in
private def fast (z : Fin 6 → ℤ) : ℤ :=
  (cert.multiplier : ℤ) * cached original cert.targetPowers (terms 22) z -
    ((cert.multiplier : ℤ) * (z 1 * z 1) + conicFast cert high z cert.weights 0)

set_option maxRecDepth 52000 in
set_option maxHeartbeats 0 in
private theorem fast_eq (z : Fin 6 → ℤ) :
    fast z = (HighCapCone.residual cert (terms 22) high).value z := by
  unfold fast HighCapCone.residual
  rw [conicFast_eq,zero_add]
  simp only [FiveChamberCertificate.sub_value,SectionExpression.Expr.value,
    FiveChamberCertificate.coordinate_value,FiveChamberCertificate.constant_value,cached,
    LaurentFastValue.evaluateWithCaps_eq,Int.cast_natCast]
  rfl

set_option maxRecDepth 52000 in
set_option maxHeartbeats 0 in
private theorem checkedFast : SectionExpression.checkNonnegativeAtWith box width
    (HighCapCone.residual cert (terms 22) high) fast = true := by
  simp only [SectionExpression.checkNonnegativeAtWith,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 52000 in
set_option maxHeartbeats 0 in
private theorem checked : SectionExpression.checkNonnegativeAt box width
    (HighCapCone.residual cert (terms 22) high) = true := by
  simpa only [SectionExpression.checkNonnegativeAtWith,SectionExpression.checkNonnegativeAt,
    funext fast_eq] using checkedFast

set_option maxRecDepth 52000 in
set_option maxHeartbeats 0 in
theorem evaluate_pos_of_high (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : MixedCapCosts.Budget U axes x) (hF : 0 < x 5) (hcap : 1-x 0*x 1 < x 1*x 2) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (terms 22)) := by
  have P := MixedCapParameters.projection U x hx hc
  have hA := MixedCapCosts.first_signs _ _ (MixedCapParameters.first_nonneg P.nonneg) P.first_budget
  have hB := MixedCapCosts.second_signs _ _ (MixedCapParameters.second_nonneg (hx 1) P.nonneg) P.second_budget
  obtain ⟨z,h⟩ := DoubleDCFHighParameters.exists_high_chart x hx P.coordinates.slack_pos hF hcap hB.dcf
  have he : DoubleDCFHighParameters.enlargedPoint x = normalized x := by
    funext i
    fin_cases i <;> rfl
  rw [he] at h
  have hs2 : MixedCapCosts.SecondSigns (secondPoint ((normalized x) 1/(1+(normalized x) 0*(normalized x) 1)) (normalized x)) := by
    rw [h.second_eq]
    exact hB
  have hg := CompactMixedCapGenerators.high_nonneg _ P.nonneg hA hs2
  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial]
  exact HighCapCone.positive cert (terms 22) high
    (fun t ht => of_decide_eq_true ((List.all_eq_true.mp bounded) t ht))
    (fun j t ht => of_decide_eq_true ((List.all_eq_true.mp (costBounded j)) t ht))
    (by decide +kernel) box width checked h hg

end OMA.MDO4.CompactMixedCapHigh

namespace OMA.MDO4.UnitIntervalCone

open SectionExpression (Expr)

open SectionPolynomial (Term value)

open FiveChamberCertificate (constant)

open FiveChamberUnitInterval (translated bounded translated_value bounded_value)

open ProjectiveSection (natTable)

variable {s k : ℕ}

def transform (high : Bool) (i : Fin s) (l : List (Term s)) : Expr s :=
  if high then translated i (.table l) else bounded i l

theorem cover (i : Fin s) (x : Fin s → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∃ (high : Bool) (y : Fin s → ℝ), (∀ j, 0 ≤ y j) ∧
      ∀ p : List (Term s), (0 ≤ (transform high i p).value y ↔ 0 ≤ value x p) := by
  by_cases h : 1 ≤ x i
  · let y := Function.update x i (x i-1)
    refine ⟨true,y,?_,?_⟩
    · intro j
      by_cases hj : j = i
      · subst j; simpa only [y,Function.update_self] using sub_nonneg.mpr h
      · simpa only [y,Function.update_of_ne hj] using hx j
    · intro p
      simp only [transform,if_true,y,translated_value,Expr.value]
  · have hd : 0 < 1-x i := sub_pos.mpr (lt_of_not_ge h)
    let y := Function.update x i (x i/(1-x i))
    have hy (j : Fin s) : 0 ≤ y j := by
      by_cases hj : j = i
      · subst j; simpa only [y,Function.update_self] using div_nonneg (hx i) hd.le
      · simpa only [y,Function.update_of_ne hj] using hx j
    have hp : 0 < 1+y i := by linarith only [hy i]
    have back : Function.update y i (y i/(1+y i)) = x := by
      funext j
      by_cases hj : j = i
      · subst j
        simp only [y,Function.update_self]
        field_simp [hd.ne']
        ring
      · simp [y,Function.update_of_ne hj]
    refine ⟨false,y,hy,?_⟩
    intro p
    simp only [transform,Bool.false_eq_true,if_false,bounded_value i p y hp,back]
    exact mul_nonneg_iff_of_pos_left (pow_pos hp _)

end OMA.MDO4.UnitIntervalCone

namespace OMA.MDO4.CompactMixedCapLowCore

open SectionPolynomial (Term value)

open SectionExpression (Expr)

open FiveChamberCertificate (constant sub constant_value sub_value)

open ProjectiveSection (natTable)

variable {s k : ℕ}

def slice (d : ℕ) (p : List (Term (s+1))) : List (Term s) :=
  p.filterMap (fun t => if t.powers (Fin.last s) = d then some ⟨t.coefficient, t.powers ∘ Fin.castSucc⟩ else none)

theorem value_split {R : Type*} [CommRing R] (p : List (Term (s+1))) (x : Fin (s+1) → R)
    (h : ∀ t ∈ p, t.powers (Fin.last s) ≤ 2) :
    value x p = value (x ∘ Fin.castSucc) (slice 0 p) +
      x (Fin.last s) * value (x ∘ Fin.castSucc) (slice 1 p) +
      x (Fin.last s)^2 * value (x ∘ Fin.castSucc) (slice 2 p) := by
  induction p with
  | nil => simp [slice, value]
  | cons t p ih =>
    have ht := h t List.mem_cons_self
    have hp := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have he : t.powers (Fin.last s) = 0 ∨ t.powers (Fin.last s) = 1 ∨ t.powers (Fin.last s) = 2 := by omega
    rcases he with d | d | d <;> simp [slice, value, Fin.prod_univ_castSucc, d] at hp ⊢ <;>
      rw [hp] <;> ring

def numerator (D : ℕ) (p : List (Term 5)) : List (Term 5) :=
  p.flatMap fun t => (List.range (D-PrincipalNumerator.freeDegree t+1)).map fun i =>
    ⟨t.coefficient * ((D-PrincipalNumerator.freeDegree t).choose i : ℤ),
      fun j => t.powers j + if j < 2 then i else 0⟩

structure Certificate (k : ℕ) where
  scale : ℕ
  radix : ℕ
  weights : List (Fin k × List ℕ)

private def combination (c : Certificate k) (g : Fin k → Expr s) : List (Fin k × List ℕ) → Expr s
  | [] => constant 0
  | (j, w) :: rest => .add (.mul (.table (natTable c.radix w)) (g j)) (combination c g rest)

def residual (upper : Bool) (i : Fin s) (g : Fin k → List (Term s)) (p : List (Term s))
    (c : Certificate k) : Expr s :=
  let tr := UnitIntervalCone.transform upper i
  sub (.mul (constant c.scale) (tr p)) (combination c (fun j => tr (g j)) c.weights)

private theorem combination_nonneg (c : Certificate k) (g : Fin k → Expr s)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) (hg : ∀ j, 0 ≤ (g j).value x)
    (terms : List (Fin k × List ℕ)) : 0 ≤ (combination c g terms).value x := by
  induction terms with
  | nil => simp [combination]
  | cons t terms ih =>
    obtain ⟨j,w⟩ := t
    exact add_nonneg (mul_nonneg (SectionPolynomial.value_nonneg x hx _
      (ProjectiveSection.natTable_nonneg c.radix w)) (hg j)) ih

theorem nonneg (i : Fin s) (g : Fin k → List (Term s)) (p : List (Term s))
    (c : Bool → Certificate k) (box : Bool → Fin s → ℕ) (width : Bool → ℕ)
    (hm : ∀ upper, 0 < (c upper).scale)
    (h : ∀ upper, SectionExpression.checkNonnegativeAt (box upper) (width upper)
      (residual upper i g p (c upper)) = true)
    (x : Fin s → ℝ) (hx : ∀ j, 0 ≤ x j) (hg : ∀ j, 0 ≤ value x (g j)) : 0 ≤ value x p := by
  obtain ⟨upper,y,hy,hval⟩ := UnitIntervalCone.cover i x hx
  have hr := SectionExpression.nonneg_of_checkNonnegativeAt _ _ _ (h upper) y hy
  have hc := combination_nonneg (c upper)
    (fun j => UnitIntervalCone.transform upper i (g j)) y hy
    (fun j => (hval _).2 (hg j)) (c upper).weights
  have hscale : (0 : ℝ) < (c upper).scale := by exact_mod_cast hm upper
  simp only [residual,sub_value,Expr.value,constant_value,Int.cast_natCast] at hr
  exact (hval p).1 ((mul_nonneg_iff_of_pos_left hscale).mp (by linarith only [hr,hc]))

end OMA.MDO4.CompactMixedCapLowCore

namespace OMA.MDO4.CompactMixedCapLowData

open SectionPolynomial (Term value)

open SectionExpression (Expr)

open CompactMixedCapLowCore (Certificate slice numerator residual)

open CompactMixedCapGenerators (low)

def original (r : Fin 2) : List (Term 5) := slice (r.val+1) (SixSectionData.terms 22)

private def D (r : Fin 2) : ℕ := if r=0 then 6 else 5

private def p (r : Fin 2) := numerator (D r) (original r)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
private def c (r : Fin 2) (upper : Bool) : Certificate 19 :=
  if r = 0 then
    if upper then ⟨2, 4, [(0, [2304, 4176, 2072, 8277, 2077]),
      (1, [2053, 3093, 2058, 2074]),
      (2, [11328, 4416, 4224, 4240, 5189, 4421, 8325, 1173, 1158]),
      (3, [1046, 1110, 1051]),
      (4, [2384, 2370]),
      (5, [1024, 4101, 3082, 1039]),
      (6, [1098]),
      (8, [4234]),
      (9, [2320, 4421, 4426]),
      (10, [2080, 4192, 2208, 4133, 4197, 2090]),
      (11, [1296, 1477, 1306]),
      (12, [3461, 2581]),
      (14, [1424]),
      (16, [1040, 1296]),
      (18, [1376, 1554, 1559])]⟩
    else ⟨1, 3, [(7, [339]),
      (10, [333, 414, 261, 585, 423, 531, 1098, 693, 315, 639, 477, 508, 1075, 670, 535, 1102, 697, 269, 593, 431])]⟩
  else
    if upper then ⟨4, 3, [(1, [976, 494]),
      (2, [1971, 1080, 1026, 1056]),
      (3, [250]),
      (7, [573]),
      (8, [1084]),
      (9, [1030]),
      (10, [1134, 1953, 1305, 3438, 1089, 1035, 895, 2929, 1066, 1984, 989]),
      (11, [1053, 648, 571, 332]),
      (13, [516]),
      (14, [327]),
      (15, [1012]),
      (16, [810]),
      (17, [495]),
      (18, [981, 576, 1089, 580, 623])]⟩
    else ⟨1, 3, [(7, [573]),
      (10, [324, 648, 432, 252, 819, 657, 522, 1332, 927, 306, 630, 468, 499, 1309, 904, 526, 1093, 688, 260, 584, 422])]⟩

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
private def box : Fin 5 → ℕ := ![7,6,3,3,2]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
private theorem checked (r : Fin 2) (upper : Bool) : SectionExpression.checkNonnegativeAt
    box 18 (residual upper 4 low (p r) (c r upper)) = true := by
  fin_cases r <;> cases upper <;> decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
private def donor (r : Fin 2) (_ : Fin 1) : Expr 5 := .table (p r)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
private def one : List (Term 5 × Fin 1) := [(⟨1,fun _ => 0⟩,0)]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
private theorem compressed (r : Fin 2) :
    PrincipalNumerator.check 7 (D r) 1 (original r) [] (donor r) one = true := by
  fin_cases r <;> decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem nonneg (r : Fin 2) (x z : Fin 5 → ℝ) (u : ℝ)
    (h : PrincipalNumerator.Coordinates x z u) (hz : ∀ j, 0 ≤ z j)
    (hg : ∀ j, 0 ≤ value z (low j)) : 0 ≤ value x (original r) := by
  have hm (upper : Bool) : 0 < (c r upper).scale := by
    fin_cases r <;> cases upper <;> decide
  have hp := CompactMixedCapLowCore.nonneg 4 low (p r) (c r) (fun _ => box) (fun _ => 18)
    hm (checked r) z hz hg
  exact PrincipalNumerator.nonneg_of_check 7 (D r) 1 _ _ _ _ (compressed r) x z u h hz (fun _ => hp)

end OMA.MDO4.CompactMixedCapLowData

namespace OMA.MDO4.CompactMixedCap

open SectionPolynomial (Term value)

open CompactMixedCapLowCore (slice value_split)

open MixedCapParameters (axes keep normalized slack)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 16000000 in
private theorem anchor (x : Fin 5 → ℝ) :
    value x (slice 0 (SixSectionData.terms 22)) = value x (FiveSectionData.terms 7) :=
  SectionExpression.value_eq_of_check 3 (.table (slice 0 (SixSectionData.terms 22)))
    (.table (FiveSectionData.terms 7)) (by decide +kernel) x

set_option maxRecDepth 28000 in
set_option maxHeartbeats 16000000 in
private theorem split_value (x : Fin 6 → ℝ) :
    value x (SixSectionData.terms 22) = value (x ∘ keep) (FiveSectionData.terms 7) +
      x 5 * value (x ∘ keep) (CompactMixedCapLowData.original 0) +
      x 5^2 * value (x ∘ keep) (CompactMixedCapLowData.original 1) := by
  have he : (Fin.castSucc : Fin 5 → Fin 6) = keep := by
    funext j
    fin_cases j <;> rfl
  have hb : (SixSectionData.terms 22).all (fun t => decide (t.powers 5 ≤ 2)) = true := by decide +kernel
  have h := value_split (SixSectionData.terms 22) x
    (fun t ht => of_decide_eq_true ((List.all_eq_true.mp hb) t ht))
  rw [he,anchor] at h
  exact h

set_option maxRecDepth 28000 in
set_option maxHeartbeats 16000000 in
theorem evaluate_pos_of_face (face : SectionFactorBudget.PositiveOnBudget (FiveSectionData.axes 7)
    (FiveSectionData.terms 7)) : SectionFactorBudget.PositiveOnBudget axes (SixSectionData.terms 22) := by
  intro U x hx hc
  by_cases hz : x 5 = 0
  · rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial,split_value,hz]
    simp only [zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0)]
    have hb := SectionEmbedding.restrict_budget U 0 (FiveSectionData.axes 7) axes keep (by decide +kernel) x hx hc
    simpa only [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial] using
      face (BudgetSymmetry.stabilizerUnitary 0 U) (x ∘ keep) (fun i => hx (keep i)) hb
  by_cases hcap : x 1*x 2 ≤ 1-x 0*x 1
  · let y := x ∘ keep
    let z := normalized x ∘ keep
    have P := MixedCapParameters.projection U x hx hc
    have hnon (i : Fin 5) : 0 ≤ z i := P.nonneg (keep i)
    have hc' := DoubleDCFCapLow.cap_nonneg P.coordinates hcap
    simp only [DoubleDCFCapLow.cap,FiveChamberCertificate.sub_value,SectionExpression.Expr.value,
      FiveChamberCertificate.coordinate_value,PrincipalNumerator.denominator_value] at hc'
    have hg := CompactMixedCapGenerators.low_nonneg z hnon (MixedCapParameters.first_low_signs U x P) hc'
    have hb := SectionEmbedding.restrict_budget U 0 (FiveSectionData.axes 7) axes keep (by decide +kernel) x hx hc
    have ha := face (BudgetSymmetry.stabilizerUnitary 0 U) y (fun i => hx (keep i)) hb
    rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial,split_value]
    rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial] at ha
    have hQ (r : Fin 2) := CompactMixedCapLowData.nonneg r y z (slack x) P.coordinates hnon hg
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ha (mul_nonneg (hx 5) (hQ 0)))
      (mul_nonneg (sq_nonneg _) (hQ 1))
  · exact CompactMixedCapHigh.evaluate_pos_of_high U x hx hc (lt_of_le_of_ne (hx 5) (Ne.symm hz)) (lt_of_not_ge hcap)

end OMA.MDO4.CompactMixedCap

namespace OMA.MDO4.SparseTermEncoding

open SectionPolynomial (Term)

def same {s : ℕ} : List (Term s) → List (Term s) → Bool
  | [], [] => true
  | a::l,b::r => decide (a.coefficient=b.coefficient) &&
      (decide (∀ i, a.powers i=b.powers i) && same l r)
  | _, _ => false

theorem eq_of_same {s : ℕ} (l r : List (Term s)) (h : same l r = true) : l=r := by
  induction l generalizing r with
  | nil => cases r <;> simp_all [same]
  | cons a l ih =>
    cases r with
    | nil => simp [same] at h
    | cons b r =>
      simp only [same,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨hc,he,ht⟩ := h
      have hab : a=b := by
        cases a
        cases b
        congr 1
        exact funext he
      rw [hab,ih r ht]

end OMA.MDO4.SparseTermEncoding

namespace OMA.MDO4.SparseSectionSplitCommon

open scoped BigOperators Matrix

open BlockGapRelabel (Mat)

open SpectralOrbit (Perm)

open SectionPolynomial (Term value)

open CanonicalContactNormalization (ray)

theorem value_eq_sum (y : Fin 6 → ℝ) (l : List (Term 6)) :
    value y l = (l.map (fun t => (t.coefficient : ℝ)*(∏ i, y i^t.powers i))).sum := by
  induction l with
  | nil => rfl
  | cons t l ih => simp only [List.map_cons, List.sum_cons, value, ih]

end OMA.MDO4.SparseSectionSplitCommon

namespace OMA.MDO4.SparseSectionSplit22

open scoped BigOperators

open SectionPolynomial (Term value)

private def addresses : List ℕ := (0x402010000c160b0000c361b0000000000002412090006cb64b0007ddef70000000000012090080036030d8000e3f1f80000000000000c06030001c1e0f000147afd0000402010084c360b018ec760b0387f5fb000024120904b6c36d30de7c3f9f1ff1c7fff000000000000080402000186c36000186db60080c06030183c7e3d0387eff7b038ffffff0486432110dbeef7bb1ff7c7fff038ffffff : ℕ).bitIndices

private def digits (i : Fin 431) : ℕ := (0x21221210221222211222252614256114570044114421244241014422212242542255774455454454575454454425142441155014414242151224214245441471458445551148811577444454445752224454222224152424442158127a22256115544224ba775db22664762124542126966966964545754544544545574545445555445544426162456527c22715c22526476775ec242ab4dc24267664545756964547b769645457545424416526441156224219c425759c4446556212476212556fc6da6fc4545974764545756964547b7696454575454 >>> (4*i.val))%16

private def indexed (ks : List ℕ) (i : Fin 431) : Term 6 :=
  let k := ks[i.val]!
  let c := digits i
  ⟨if c=0 then -4 else (c : ℤ)-3, ![k/432%3,k/144%3,k/36%4,k/9%4,k/3%3,k%3]⟩

noncomputable def packedValue (y : Fin 6 → ℝ) :=
  ∑ i : Fin 431, let k := addresses[i.val]!; let c := digits i
    (if c=0 then -4 else (c : ℤ)-3) • y 0^(k/432%3)*y 1^(k/144%3)*y 2^(k/36%4)*y 3^(k/9%4)*y 4^(k/3%3)*y 5^(k%3)

private theorem indexed_value (y : Fin 6 → ℝ) (i : Fin 431) :
    ((indexed addresses i).coefficient : ℝ)*(∏ a, y a^(indexed addresses i).powers a) =
      (let k := addresses[i.val]!; let c := digits i
        (if c=0 then -4 else (c : ℤ)-3) • y 0^(k/432%3)*y 1^(k/144%3)*y 2^(k/36%4)*y 3^(k/9%4)*y 4^(k/3%3)*y 5^(k%3)) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_five]
  simp only [indexed, zsmul_eq_mul]
  generalize addresses[i.val]! = k
  let c : ℝ := (if digits i = 0 then -4 else (digits i : ℤ)-3 : ℤ)
  change c*(y 0^(k/432%3)*(y 1^(k/144%3)*y 2^(k/36%4)*y 3^(k/9%4)*y 4^(k/3%3)*y 5^(k%3))) = _
  ring

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
private theorem decoded : List.ofFn (indexed addresses) = SixSectionData.terms 22 := by
  have h : addresses = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,27,28,29,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,54,55,56,57,58,60,61,62,63,64,65,66,67,68,72,73,75,76,77,79,80,81,82,84,85,86,87,89,90,91,93,94,95,96,97,99,100,102,103,108,112,117,120,121,126,129,130,135,138,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,171,172,173,180,181,183,184,185,186,188,189,190,191,192,193,194,195,197,198,199,200,201,202,207,208,209,216,218,219,220,221,225,226,227,228,229,230,234,235,236,237,243,244,252,253,261,262,270,271,279,289,290,292,293,295,296,298,299,301,302,307,308,325,326,328,329,334,335,337,338,343,344,361,370,379,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,450,451,452,456,457,458,459,460,461,462,463,464,468,469,470,471,472,475,476,477,478,479,480,481,486,487,488,489,490,493,494,495,496,498,499,504,505,508,510,511,513,514,516,517,522,523,525,526,528,529,531,534,540,543,549,552,558,561,580,581,583,584,585,586,587,588,590,592,593,594,595,596,597,598,603,604,605,612,613,615,621,622,624,625,626,630,631,633,634,635,639,640,648,649,651,657,658,660,661,666,667,670,675,684,693,702,720,722,723,724,725,726,727,729,731,732,733,734,738,740,756,757,758,759,765,766,767,768,774,775,776,792,793,801,802,810,811,867,868,869,870,871,872,876,877,878,879,880,881,885,886,887,903,904,906,907,912,913,921,922,924,925,939,948,951,957,960,1008,1009,1010,1012,1013,1014,1015,1017,1018,1019,1020,1022,1023,1024,1026,1027,1028,1029,1030,1044,1045,1047,1050,1053,1054,1056,1057,1059,1062,1063,1065,1066,1080,1083,1089,1092,1098,1101,1152,1153,1155,1156,1161,1162,1164,1165,1170,1171,1188,1189,1191,1197,1198,1200,1206,1207,1224,1233,1242] := by decide +kernel
  rw [h]
  exact SparseTermEncoding.eq_of_same _ _ (by decide +kernel)

theorem value_eq (y : Fin 6 → ℝ) : packedValue y = value y (SixSectionData.terms 22) := by
  rw [← decoded, SparseSectionSplitCommon.value_eq_sum, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl (fun j _ => (indexed_value y j).symm)

end OMA.MDO4.SparseSectionSplit22

namespace OMA.MDO4.SparseSectionSplitClaims

open scoped BigOperators Matrix

open BlockGapRelabel (Mat)

open BlockGapCoordinates (expectation exceptional ordinaryCost)

open SpectralOrbit (Unitary4 Perm)

open SectionPolynomial (value)

open SixSectionData (axes terms)

open CanonicalContactNormalization (ray mean_ray)

theorem sign22 (V : Unitary4) (y : Fin 6 → ℝ) (hy : ∀ i, 0 < y i)
    (hcost : (∑ i, y i*ordinaryCost (weight V) (axes 22 i)) < -(∑ s, ray s * weight V s)) :
    0 < SparseSectionSplit22.packedValue y := by
  have hcost' : (∑ i, y i*ordinaryCost (weight V) (axes 22 i)) < -expectation (weight V) exceptional :=
    (mean_ray V).symm ▸ hcost
  rw [SparseSectionSplit22.value_eq]
  simpa only [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] using
    (CompactMixedCap.evaluate_pos_of_face FiveSectionProjection.evaluate_pos_two_principals_ccf
    V y (fun i => (hy i).le) hcost')

end OMA.MDO4.SparseSectionSplitClaims


theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := OMA.MDO4.SparseSectionSplitClaims.sign22
