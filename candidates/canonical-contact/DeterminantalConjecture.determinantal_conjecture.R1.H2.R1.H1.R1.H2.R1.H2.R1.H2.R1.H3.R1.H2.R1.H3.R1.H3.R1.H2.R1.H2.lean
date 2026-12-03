import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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

private abbrev cost (U : Unitary4) := ordinaryCost (weight U)

private abbrev threshold (U : Unitary4) := -expectation (weight U) exceptional

private theorem triple_principal_budget (U : Unitary4) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (h : a*cost U 0+b*cost U 1+c*cost U 2 < threshold U) :
    a*(b+c) < 1 ∧ b*(a+c) < 1 ∧ c*(a+b) < 1 := by
  let τ := canonicalObstruction (weight U)
  have hcost : a*cost U 0+b*cost U 1+c*cost U 2 < 2*τ := by
    dsimp only [τ, canonicalObstruction]
    linarith only [h]
  have hm (i : Fin 13) : 0 ≤ cost U i := ordinaryCost_nonneg U i
  have hτ : 0 < τ := by
    linarith only [hcost, mul_nonneg ha (hm 0), mul_nonneg hb (hm 1), mul_nonneg hc (hm 2)]
  have h01 : τ^2 ≤ cost U 0*cost U 1 := unitary_principal_product U 1 2 (by decide) (by decide) (by decide) hτ.le
  have h02 : τ^2 ≤ cost U 0*cost U 2 := unitary_principal_product U 1 3 (by decide) (by decide) (by decide) hτ.le
  have h12 : τ^2 ≤ cost U 1*cost U 2 := unitary_principal_product U 2 3 (by decide) (by decide) (by decide) hτ.le
  refine ⟨principal_star_budget hτ (hm 0) ha hb hc h01 h02 hcost, ?_, ?_⟩
  · exact principal_star_budget hτ (hm 1) hb ha hc (by simpa only [mul_comm] using h01) h12 (by linarith only [hcost])
  · exact principal_star_budget hτ (hm 2) hc ha hb (by simpa only [mul_comm] using h02)
      (by simpa only [mul_comm] using h12) (by linarith only [hcost])

private theorem pair_principal_budget (U : Unitary4) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a*cost U 0+b*cost U 1 < threshold U) : a*b < 1 := by
  have h' : a*cost U 0+b*cost U 1+0*cost U 2 < threshold U := by simpa using h
  simpa using (triple_principal_budget U ha hb (le_refl (0 : ℝ)) h').1

private theorem principalTriple_pos (U : Unitary4) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a*cost U 0+b*cost U 1+c*cost U 2 < threshold U) : 0 < principalTriple a b c := by
  have hp : 0 < mixedFactor 0 a b c := mixedFactor_pos U 0 a b c ha hb hc h
  change 0 < 2*a*b*c-a*b-a*c-b*c+1 at hp
  unfold principalTriple
  linarith only [hp]

private theorem principalSingletonPair_pos (U : Unitary4) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a*cost U 0+b*cost U 3+c*cost U 9 < threshold U) : 0 < principalSingletonPair a b c := by
  have hp : 0 < mixedFactor 5 a b c := mixedFactor_pos U 5 a b c ha hb hc h
  change 0 < a*a*c-a*b*c+a*b+a*c+a+b+c+1 at hp
  unfold principalSingletonPair
  nlinarith only [hp]

private theorem principalTwoPairs_pos (U : Unitary4) {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a*cost U 0+c*cost U 9+d*cost U 10 < threshold U) : 0 < principalTwoPairs a c d := by
  have hp : 0 < mixedFactor 6 a c d := mixedFactor_pos U 6 a c d ha hc hd h
  change 0 < (a*a+a+1)*(c+d)+a+1-(2*a*a-a-1)*c*d at hp
  unfold principalTwoPairs
  nlinarith only [hp]

private theorem twoSingletonsPair_pos (U : Unitary4) (r : Fin 24) {b c d : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : b*cost U (ContactOrbitData.axis r 3)+c*cost U (ContactOrbitData.axis r 4)+
      d*cost U (ContactOrbitData.axis r 9) < threshold U) : 0 < twoSingletonsPair b c d := by
  let V := BudgetSymmetry.stabilizerUnitary r U
  have hV : b*cost V 3+c*cost V 4+d*cost V 9 < threshold V := by
    simpa only [V, cost, threshold, BudgetSymmetry.ordinaryCost_stabilizer,
      BudgetSymmetry.exceptional_stabilizer] using h
  have hp : 0 < mixedFactor 4 b c d := mixedFactor_pos V 4 b c d hb hc hd hV
  change 0 < b*c+b+c+d+1-b*c*d at hp
  unfold twoSingletonsPair
  nlinarith only [hp]

private theorem threePrincipalsSingleton_pos {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hA : 0 < principalTriple a b c)
    (hstar₁ : a*(b+c) < 1) (hstar₂ : b*(a+c) < 1) (hstar₃ : c*(a+b) < 1) :
    0 < threePrincipalsSingleton a b c d := by
  let s := a+b+c
  let t := a*b+a*c+b*c
  let u := a*b*c
  have ht : t < 3/2 := by dsimp only [t]; nlinarith only [hstar₁, hstar₂, hstar₃]
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have ht₀ : 0 ≤ t := by dsimp only [t]; positivity
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have h₁ : 0 < 3-2*t+3*u := by linarith only [ht, hu]
  have h₂ : 0 ≤ s*(3-t+u)+3+2*t-t^2+3*u := by
    have h₀ : 0 ≤ 3-t := by linarith only [ht]
    nlinarith only [mul_nonneg hs (add_nonneg h₀ hu), mul_nonneg h₀ (show 0 ≤ 1+t by positivity), hu]
  change 0 < (1+a)*(1+b)*(1+c)*(principalTriple a b c+d*(3-2*t+3*u)) +
    d^2*(s*(3-t+u)+3+2*t-t^2+3*u)+d^3*(1+s+t)
  positivity

private theorem twoPrincipalsTwoPairs_pos {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hab : a*b < 1) (hC : 0 < principalTwoPairs a c d) :
    0 < twoPrincipalsTwoPairs a b c d := by
  let s := c+d
  let L := (1+a)*s-2*(a-1)*c*d
  have hs : 0 ≤ s := add_nonneg hc hd
  have hL : 0 ≤ L := by
    by_cases h₁ : a ≤ 1
    · dsimp only [L]
      have h₂ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) (mul_nonneg hc hd)
      nlinarith only [mul_nonneg (show 0 ≤ 1+a by positivity) hs, h₂]
    · have h₁' : 0 < a-1 := sub_pos.mpr (lt_of_not_ge h₁)
      by_contra! hneg
      have hsmall : 2*(1+a)-(a-1)*s < 0 := by
        by_contra! hnonneg
        dsimp only [s, L] at hnonneg hneg
        nlinarith only [hneg, mul_nonneg (add_nonneg hc hd) hnonneg, mul_nonneg h₁'.le (sq_nonneg (c-d))]
      have hprod := mul_neg_of_pos_of_neg (show 0 < 2*a+1 by positivity) hneg
      dsimp only [s, L] at hprod hsmall
      unfold principalTwoPairs at hC
      nlinarith only [hprod, hsmall, hC]
  have hab' := sub_pos.mpr hab
  change 0 < (1-a*b)*principalTwoPairs a c d + a*b*a*L
  positivity

private theorem singletonTwoPairs_pos {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hB : 0 < principalSingletonPair a b c)
    (hC : 0 < principalTwoPairs a c d) : 0 < singletonTwoPairs a b c d := by
  let T := (a^2+a+1)*c+a+1
  have hT : 0 < T := by dsimp only [T]; positivity
  have h : T*singletonTwoPairs a b c d =
      principalSingletonPair a b c*((1+c)*principalTwoPairs a c d+b*T*(1+d)) +
        b*a^2*c*d*(a*c-a-c-1)^2 := by
    simp only [T, singletonTwoPairs, principalSingletonPair, principalTwoPairs]
    ring
  have hp : 0 < T*singletonTwoPairs a b c d := by rw [h]; positivity
  exact (mul_pos_iff_of_pos_left hT).1 hp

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

theorem signedFactor_pos (U : Unitary4) (t : Fin 14) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i*cost U (axes t i)) < threshold U) :
    0 < signedFactor t (x 0) (x 1) (x 2) (x 3) := by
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
  change a*cost U (axes t 0)+b*cost U (axes t 1)+c*cost U (axes t 2)+d*cost U (axes t 3) < threshold U at hcost
  change 0 < signedFactor t a b c d
  fin_cases t
  · change a*cost U 0+b*cost U 1+c*cost U 2+d*cost U 3 < threshold U at hcost
    have h : a*cost U 0+b*cost U 1+c*cost U 2 < threshold U := by linarith only [hcost, mul_nonneg hd (hm 3)]
    obtain ⟨h₁, h₂, h₃⟩ := triple_principal_budget U ha hb hc h
    exact threePrincipalsSingleton_pos ha hb hc hd (principalTriple_pos U ha hb hc h) h₁ h₂ h₃
  · change a*cost U 0+b*cost U 1+c*cost U 2+d*cost U 7 < threshold U at hcost
    have h : a*cost U 0+b*cost U 1+c*cost U 2 < threshold U := by linarith only [hcost, mul_nonneg hd (hm 7)]
    have hA := principalTriple_pos U ha hb hc h
    have hab : 0 < 1-a*b := sub_pos.mpr (pair_principal_budget U ha hb (by linarith only [h, mul_nonneg hc (hm 2)]))
    change 0 < (1+c+d)*principalTriple a b c + c*d*(1+c)*(1-a*b)
    positivity
  · change a*cost U 0+b*cost U 1+c*cost U 3+d*cost U 9 < threshold U at hcost
    have hab : 0 < 1-a*b := sub_pos.mpr (pair_principal_budget U ha hb
      (by linarith only [hcost, mul_nonneg hc (hm 3), mul_nonneg hd (hm 9)]))
    have hB := principalSingletonPair_pos U ha hc hd (by linarith only [hcost, mul_nonneg hb (hm 1)])
    have hv : 0 < 1+c-a*b := by linarith only [hab, hc]
    change 0 < b*(a^2*d+a*d+(1+a+d)*(1-a*b)) +
      (1+c-a*b)*(principalSingletonPair a c d+b*c*(1+a)) + b*(a^2*d*(1+a)+a*c+c*(1+d))
    positivity
  · change a*cost U 0+b*cost U 1+c*cost U 9+d*cost U 10 < threshold U at hcost
    exact twoPrincipalsTwoPairs_pos ha hb hc hd
      (pair_principal_budget U ha hb (by linarith only [hcost, mul_nonneg hc (hm 9), mul_nonneg hd (hm 10)]))
      (principalTwoPairs_pos U ha hc hd (by linarith only [hcost, mul_nonneg hb (hm 1)]))
  · exact shiftedSingletons_pos U ha hb hc hd hcost
  · change a*cost U 0+b*cost U 3+c*cost U 5+d*cost U 9 < threshold U at hcost
    have hp := principalSingletonPair_pos U ha hb hd (by linarith only [hcost, mul_nonneg hc (hm 5)])
    change 0 < principalSingletonPair a b d+c*(1+a)*(1+b+d)
    positivity
  · change a*cost U 0+b*cost U 3+c*cost U 5+d*cost U 11 < threshold U at hcost
    have h : b*cost U 3+c*cost U 5+d*cost U 11 < threshold U := by linarith only [hcost, mul_nonneg ha (hm 0)]
    have hp := twoSingletonsPair_pos U 2 hb hc hd h
    change 0 < twoSingletonsPair b c d+a*((1+b)*(1+c)+d)
    positivity
  · change a*cost U 0+b*cost U 3+c*cost U 7+d*cost U 9 < threshold U at hcost
    have hp := principalSingletonPair_pos U ha hb hd (by linarith only [hcost, mul_nonneg hc (hm 7)])
    change 0 < (1+b)*principalSingletonPair a b d+c*((1+a+b)*(1+d)+a*b+d*((a-b)^2+a*b))
    positivity
  · change a*cost U 0+b*cost U 3+c*cost U 8+d*cost U 9 < threshold U at hcost
    exact principalSingletonPair_pos U ha hb hd (by linarith only [hcost, mul_nonneg hc (hm 8)])
  · change a*cost U 0+b*cost U 3+c*cost U 9+d*cost U 10 < threshold U at hcost
    exact singletonTwoPairs_pos ha hb hc hd
      (principalSingletonPair_pos U ha hb hc (by linarith only [hcost, mul_nonneg hd (hm 10)]))
      (principalTwoPairs_pos U ha hc hd (by linarith only [hcost, mul_nonneg hb (hm 3)]))
  · change a*cost U 0+b*cost U 7+c*cost U 9+d*cost U 10 < threshold U at hcost
    have hp := principalTwoPairs_pos U ha hc hd (by linarith only [hcost, mul_nonneg hb (hm 7)])
    let p := (1+c)*(1+d)
    have hP : 0 < p := by dsimp only [p]; positivity
    change 0 < p*((1+2*b)*principalTwoPairs a c d+b*a*c*d*(a+2)) +
      b^2*(p*((1+a)*p+2*a*c*d)+a^2*(c^2+c*d+d^2+c+d))
    positivity
  · change a*cost U 3+b*cost U 4+c*cost U 5+d*cost U 8 < threshold U at hcost
    have h : b*cost U 4+c*cost U 5+d*cost U 8 < threshold U := by linarith only [hcost, mul_nonneg ha (hm 3)]
    have hp := twoSingletonsPair_pos U 8 hb hc hd h
    change 0 < twoSingletonsPair b c d+a*((1+b)*(1+c)+d)
    positivity
  · change a*cost U 3+b*cost U 4+c*cost U 7+d*cost U 9 < threshold U at hcost
    have h : a*cost U 3+b*cost U 4+d*cost U 9 < threshold U := by linarith only [hcost, mul_nonneg hc (hm 7)]
    have hp := twoSingletonsPair_pos U 0 ha hb hd h
    change 0 < (1+a+c)*twoSingletonsPair a b d+a*(1+a)*c*d
    positivity
  · change a*cost U 3+b*cost U 4+c*cost U 9+d*cost U 10 < threshold U at hcost
    have h : a*cost U 3+b*cost U 4+c*cost U 9 < threshold U := by linarith only [hcost, mul_nonneg hd (hm 10)]
    exact twoSingletonsPair_pos U 0 ha hb hc h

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

theorem value_pos_of_constant (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) (t : Term s)
    (l : List (Term s)) (ht : 0 < t.coefficient) (hz : ∀ i, t.powers i = 0)
    (hl : ∀ u ∈ l, 0 ≤ u.coefficient) : 0 < value x (t :: l) := by
  have h : (0 : ℝ) < t.coefficient := by exact_mod_cast ht
  simpa [value, hz] using add_pos_of_pos_of_nonneg h (value_nonneg x hx l hl)

end OMA.MDO4.SectionPolynomial

namespace OMA.MDO4.FourSectionData

def axes (j : Fin 40) : Fin 4 ↪ Fin 13 :=
  if j = 14 then ⟨![0, 3, 4, 9], by decide +kernel⟩ else
  if j = 28 then ⟨![0, 3, 9, 10], by decide +kernel⟩ else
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

private def row28 : List (SectionPolynomial.Term 4) := [
  ⟨1, ![0, 0, 0, 0]⟩,
  ⟨2, ![0, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 0, 2]⟩,
  ⟨2, ![0, 0, 1, 0]⟩,
  ⟨4, ![0, 0, 1, 1]⟩,
  ⟨2, ![0, 0, 1, 2]⟩,
  ⟨1, ![0, 0, 2, 0]⟩,
  ⟨2, ![0, 0, 2, 1]⟩,
  ⟨1, ![0, 0, 2, 2]⟩,
  ⟨3, ![0, 1, 0, 0]⟩,
  ⟨6, ![0, 1, 0, 1]⟩,
  ⟨3, ![0, 1, 0, 2]⟩,
  ⟨4, ![0, 1, 1, 0]⟩,
  ⟨8, ![0, 1, 1, 1]⟩,
  ⟨4, ![0, 1, 1, 2]⟩,
  ⟨1, ![0, 1, 2, 0]⟩,
  ⟨2, ![0, 1, 2, 1]⟩,
  ⟨1, ![0, 1, 2, 2]⟩,
  ⟨3, ![0, 2, 0, 0]⟩,
  ⟨6, ![0, 2, 0, 1]⟩,
  ⟨3, ![0, 2, 0, 2]⟩,
  ⟨2, ![0, 2, 1, 0]⟩,
  ⟨4, ![0, 2, 1, 1]⟩,
  ⟨2, ![0, 2, 1, 2]⟩,
  ⟨1, ![0, 3, 0, 0]⟩,
  ⟨2, ![0, 3, 0, 1]⟩,
  ⟨1, ![0, 3, 0, 2]⟩,
  ⟨1, ![1, 0, 0, 0]⟩,
  ⟨2, ![1, 0, 0, 1]⟩,
  ⟨1, ![1, 0, 0, 2]⟩,
  ⟨2, ![1, 0, 1, 0]⟩,
  ⟨4, ![1, 0, 1, 1]⟩,
  ⟨2, ![1, 0, 1, 2]⟩,
  ⟨1, ![1, 0, 2, 0]⟩,
  ⟨2, ![1, 0, 2, 1]⟩,
  ⟨1, ![1, 0, 2, 2]⟩,
  ⟨3, ![1, 1, 0, 0]⟩,
  ⟨6, ![1, 1, 0, 1]⟩,
  ⟨3, ![1, 1, 0, 2]⟩,
  ⟨3, ![1, 1, 1, 0]⟩,
  ⟨6, ![1, 1, 1, 1]⟩,
  ⟨3, ![1, 1, 1, 2]⟩,
  ⟨3, ![1, 2, 0, 0]⟩,
  ⟨6, ![1, 2, 0, 1]⟩,
  ⟨3, ![1, 2, 0, 2]⟩,
  ⟨-1, ![1, 2, 2, 0]⟩,
  ⟨-2, ![1, 2, 2, 1]⟩,
  ⟨-1, ![1, 2, 2, 2]⟩,
  ⟨1, ![1, 3, 0, 0]⟩,
  ⟨2, ![1, 3, 0, 1]⟩,
  ⟨1, ![1, 3, 0, 2]⟩,
  ⟨-1, ![1, 3, 1, 0]⟩,
  ⟨-2, ![1, 3, 1, 1]⟩,
  ⟨-1, ![1, 3, 1, 2]⟩,
  ⟨1, ![2, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 2]⟩,
  ⟨1, ![2, 0, 1, 0]⟩,
  ⟨-1, ![2, 0, 1, 2]⟩,
  ⟨1, ![2, 0, 2, 0]⟩,
  ⟨-1, ![2, 0, 2, 1]⟩,
  ⟨-2, ![2, 0, 2, 2]⟩,
  ⟨2, ![2, 1, 0, 1]⟩,
  ⟨2, ![2, 1, 0, 2]⟩,
  ⟨2, ![2, 1, 1, 0]⟩,
  ⟨-2, ![2, 1, 1, 2]⟩,
  ⟨1, ![2, 1, 2, 0]⟩,
  ⟨-1, ![2, 1, 2, 2]⟩,
  ⟨1, ![2, 2, 0, 1]⟩,
  ⟨1, ![2, 2, 0, 2]⟩,
  ⟨1, ![2, 2, 1, 0]⟩,
  ⟨-1, ![2, 2, 1, 2]⟩,
  ⟨1, ![2, 2, 2, 1]⟩,
  ⟨1, ![2, 2, 2, 2]⟩]

def terms (j : Fin 40) : List (SectionPolynomial.Term 4) :=
  if j = 14 then row14 else
  if j = 28 then row28 else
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

theorem dff_pos (U : Unitary4) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcost : a*ordinaryCost (weight U) 0+b*ordinaryCost (weight U) 9+c*ordinaryCost (weight U) 10 <
      -expectation (weight U) exceptional) : 0 < crossed a b c := by
  unfold crossed
  apply SpectralOrbit.crossed_pair_cost_pos (A := Real.sqrt (ordinaryCost (weight U) 0))
    (F := Real.sqrt (ordinaryCost (weight U) 9)) (G := Real.sqrt (ordinaryCost (weight U) 10)) ha hb hc
  · simpa only [Real.sq_sqrt (ordinaryCost_nonneg U 0)] using CanonicalCrossedBudget.unitary_dff U
  · simp only [Real.sq_sqrt (ordinaryCost_nonneg U 0), Real.sq_sqrt (ordinaryCost_nonneg U 9),
      Real.sq_sqrt (ordinaryCost_nonneg U 10)]
    unfold canonicalObstruction
    linarith only [hcost]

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

private noncomputable def productPolynomial (fs : List (List (Term s))) :=
  (fs.map polynomial).prod

private def combinedMass (fs : List (List (Term s))) : ℕ := (fs.map mass).prod

private def combinedDegree (i : Fin s) (fs : List (List (Term s))) : ℕ :=
  (fs.map (exponentBound i)).sum

private def testBase (l : List (Term s)) (fs : List (List (Term s))) : ℤ :=
  ((mass l + combinedMass fs + 1 : ℕ) : ℤ)

private theorem product_bound (fs : List (List (Term s))) :
    Majorized (productPolynomial fs) (combinedMass fs) := by
  induction fs with
  | nil => exact PolynomialBounds.one
  | cons a fs ih => exact PolynomialBounds.mul (majorized_polynomial a) ih

private theorem product_degree (i : Fin s) (fs : List (List (Term s))) :
    (productPolynomial fs).degreeOf i ≤ combinedDegree i fs := by
  induction fs with
  | nil => simp [productPolynomial, combinedDegree]
  | cons a fs ih =>
    exact (degreeOf_mul_le i _ _).trans (Nat.add_le_add
      (degreeOf_polynomial_le a i _ (powers_le i a)) ih)

private theorem eval_product (x : Fin s → ℤ) (fs : List (List (Term s))) :
    MvPolynomial.eval x (productPolynomial fs) = (fs.map (value x)).prod := by
  simp [productPolynomial, map_list_prod, Function.comp_def, eval_polynomial]

def check (d : ℕ) (l : List (Term s)) (fs : List (List (Term s))) : Bool :=
  let x := fun i : Fin s => (testBase l fs)^((d+1)^i.val)
  decide (∀ i, exponentBound i l ≤ d ∧ combinedDegree i fs ≤ d) &&
    decide (value x l = (fs.map (value x)).prod)

theorem polynomial_product_of_check (d : ℕ) (l : List (Term s)) (fs : List (List (Term s)))
    (hc : check d l fs = true) : polynomial l = (fs.map polynomial).prod := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨bounds, he⟩ := hc
  change polynomial l = productPolynomial fs
  apply KroneckerCertificate.eq_of_kronecker_eval_eq d _ _ (b := testBase l fs)
  · dsimp only [testBase]
    positivity
  · exact fun i => (degreeOf_polynomial_le l i _ (powers_le i l)).trans (bounds i).1
  · exact fun i => (product_degree i fs).trans (bounds i).2
  · intro m
    have h := (abs_sub _ _).trans (add_le_add (abs_coeff_le (majorized_polynomial l) m)
      (abs_coeff_le (product_bound fs) m))
    exact h.trans_lt (by simp [testBase])
  · rw [eval_polynomial, eval_product]
    exact he

private theorem eval₂_product {R : Type*} [CommRing R] (x : Fin s → R) (fs : List (List (Term s))) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) x (fs.map polynomial).prod = (fs.map (value x)).prod := by
  induction fs with
  | nil => simp
  | cons g fs ih => simp only [List.map_cons, List.prod_cons, map_mul, eval₂_polynomial, ih]

theorem value_product_of_check {R : Type*} [CommRing R] (d : ℕ) (l : List (Term s))
    (fs : List (List (Term s))) (hc : check d l fs = true) (x : Fin s → R) :
    value x l = (fs.map (value x)).prod := by
  rw [← eval₂_polynomial, polynomial_product_of_check d l fs hc, eval₂_product]

theorem map_value {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Fin s → R)
    (l : List (Term s)) : f (value x l) = value (f ∘ x) l := by
  induction l with
  | nil => exact map_zero f
  | cons t l ih => simp only [value, map_add, map_mul, map_intCast, map_prod, map_pow, ih, Function.comp_apply]

private theorem continuous_scaled_value (l : List (Term s)) (y : Fin s → ℝ) :
    Continuous (fun t : ℝ => value (fun i => t*y i) l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    change Continuous (fun t : ℝ => (a.coefficient : ℝ)*(∏ i, (t*y i)^a.powers i) + value (fun i => t*y i) l)
    exact (continuous_const.mul (continuous_finsetProd _ fun i _ =>
      (continuous_id.mul continuous_const).pow _)).add ih

theorem factor_pos_on_ray (d : ℕ) (l : List (Term s)) (fs : List (List (Term s)))
    (hcheck : check d l fs = true) (f : List (Term s)) (hf : f ∈ fs)
    (h₀ : 0 < value (fun _ : Fin s => (0:ℝ)) f)
    (y : Fin s → ℝ) (hprod : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < value (fun i => t*y i) l) :
    0 < value y f := by
  let F := fun t : ℝ => value (fun i => t*y i) f
  have hstart : 0 < F 0 := by simpa [F] using h₀
  have hroot (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : F t ≠ 0 := by
    intro hz
    have hpos := hprod t ht
    rw [value_product_of_check d l fs hcheck] at hpos
    have hm : (0:ℝ) ∈ fs.map (value (fun i => t*y i)) := List.mem_map.mpr ⟨f,hf,hz⟩
    exact hpos.ne' (List.prod_eq_zero hm)
  have hend : 0 < F 1 := by
    by_contra! hn
    obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1)
      (continuous_scaled_value f y).continuousOn (show 0 ∈ Set.Icc (F 1) (F 0) from ⟨hn, hstart.le⟩)
    exact hroot t ht hz
  simpa [F] using hend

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

theorem positive_factor (axes : Fin s ↪ Fin 13) (q f cofactor : List (Term s))
    (hq : PositiveOnBudget axes q) (ident : SectionFactorization.check 3 q [f,cofactor] = true)
    (hconstant : 0 < value (fun _ : Fin s => (0:ℤ)) f) : PositiveOnBudget axes f := by
  intro U x hx hcost
  rw [SectionBudget.evaluate, eval₂_polynomial]
  refine SectionFactorization.factor_pos_on_ray 3 q [f,cofactor] ident f List.mem_cons_self ?_ x ?_
  · have hmap := SectionFactorization.map_value (Int.castRingHom ℝ) (fun _ : Fin s => (0:ℤ)) f
    have hval : ((value (fun _ : Fin s => (0:ℤ)) f : ℤ) : ℝ) =
        value (fun _ : Fin s => (0:ℝ)) f := by
      simpa only [Int.coe_castRingHom, Function.comp_def, Int.cast_zero] using hmap
    rw [← hval]
    exact_mod_cast hconstant
  · intro t ht
    have hsum : 0 ≤ ∑ i, x i * ordinaryCost (weight U) (axes i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (ordinaryCost_nonneg U _)
    have hc : (∑ i, (t*x i) * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional := by
      calc
        _ = t * (∑ i, x i * ordinaryCost (weight U) (axes i)) := by simp [Finset.mul_sum, mul_assoc]
        _ ≤ _ := mul_le_of_le_one_left hsum ht.2
        _ < _ := hcost
    simpa only [SectionBudget.evaluate, eval₂_polynomial] using hq U (fun i => t*x i)
      (fun i => mul_nonneg ht.1 (hx i)) hc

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
  if j = 21 then ⟨![0, 1, 3, 4, 9, 10], by decide +kernel⟩ else
  ⟨![0, 1, 2, 3, 4, 5], by decide +kernel⟩

private def row21 : List (SectionPolynomial.Term 6) := [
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
  ⟨6, ![0, 0, 1, 0, 0, 1]⟩,
  ⟨3, ![0, 0, 1, 0, 0, 2]⟩,
  ⟨4, ![0, 0, 1, 0, 1, 0]⟩,
  ⟨8, ![0, 0, 1, 0, 1, 1]⟩,
  ⟨4, ![0, 0, 1, 0, 1, 2]⟩,
  ⟨1, ![0, 0, 1, 0, 2, 0]⟩,
  ⟨2, ![0, 0, 1, 0, 2, 1]⟩,
  ⟨1, ![0, 0, 1, 0, 2, 2]⟩,
  ⟨9, ![0, 0, 1, 1, 0, 0]⟩,
  ⟨18, ![0, 0, 1, 1, 0, 1]⟩,
  ⟨9, ![0, 0, 1, 1, 0, 2]⟩,
  ⟨7, ![0, 0, 1, 1, 1, 0]⟩,
  ⟨14, ![0, 0, 1, 1, 1, 1]⟩,
  ⟨7, ![0, 0, 1, 1, 1, 2]⟩,
  ⟨9, ![0, 0, 1, 2, 0, 0]⟩,
  ⟨18, ![0, 0, 1, 2, 0, 1]⟩,
  ⟨9, ![0, 0, 1, 2, 0, 2]⟩,
  ⟨2, ![0, 0, 1, 2, 1, 0]⟩,
  ⟨4, ![0, 0, 1, 2, 1, 1]⟩,
  ⟨2, ![0, 0, 1, 2, 1, 2]⟩,
  ⟨-1, ![0, 0, 1, 2, 2, 0]⟩,
  ⟨-2, ![0, 0, 1, 2, 2, 1]⟩,
  ⟨-1, ![0, 0, 1, 2, 2, 2]⟩,
  ⟨3, ![0, 0, 1, 3, 0, 0]⟩,
  ⟨6, ![0, 0, 1, 3, 0, 1]⟩,
  ⟨3, ![0, 0, 1, 3, 0, 2]⟩,
  ⟨-1, ![0, 0, 1, 3, 1, 0]⟩,
  ⟨-2, ![0, 0, 1, 3, 1, 1]⟩,
  ⟨-1, ![0, 0, 1, 3, 1, 2]⟩,
  ⟨3, ![0, 0, 2, 0, 0, 0]⟩,
  ⟨6, ![0, 0, 2, 0, 0, 1]⟩,
  ⟨3, ![0, 0, 2, 0, 0, 2]⟩,
  ⟨2, ![0, 0, 2, 0, 1, 0]⟩,
  ⟨4, ![0, 0, 2, 0, 1, 1]⟩,
  ⟨2, ![0, 0, 2, 0, 1, 2]⟩,
  ⟨9, ![0, 0, 2, 1, 0, 0]⟩,
  ⟨18, ![0, 0, 2, 1, 0, 1]⟩,
  ⟨9, ![0, 0, 2, 1, 0, 2]⟩,
  ⟨2, ![0, 0, 2, 1, 1, 0]⟩,
  ⟨4, ![0, 0, 2, 1, 1, 1]⟩,
  ⟨2, ![0, 0, 2, 1, 1, 2]⟩,
  ⟨-1, ![0, 0, 2, 1, 2, 0]⟩,
  ⟨-2, ![0, 0, 2, 1, 2, 1]⟩,
  ⟨-1, ![0, 0, 2, 1, 2, 2]⟩,
  ⟨9, ![0, 0, 2, 2, 0, 0]⟩,
  ⟨18, ![0, 0, 2, 2, 0, 1]⟩,
  ⟨9, ![0, 0, 2, 2, 0, 2]⟩,
  ⟨-2, ![0, 0, 2, 2, 1, 0]⟩,
  ⟨-4, ![0, 0, 2, 2, 1, 1]⟩,
  ⟨-2, ![0, 0, 2, 2, 1, 2]⟩,
  ⟨-1, ![0, 0, 2, 2, 2, 0]⟩,
  ⟨-2, ![0, 0, 2, 2, 2, 1]⟩,
  ⟨-1, ![0, 0, 2, 2, 2, 2]⟩,
  ⟨3, ![0, 0, 2, 3, 0, 0]⟩,
  ⟨6, ![0, 0, 2, 3, 0, 1]⟩,
  ⟨3, ![0, 0, 2, 3, 0, 2]⟩,
  ⟨-2, ![0, 0, 2, 3, 1, 0]⟩,
  ⟨-4, ![0, 0, 2, 3, 1, 1]⟩,
  ⟨-2, ![0, 0, 2, 3, 1, 2]⟩,
  ⟨1, ![0, 0, 3, 0, 0, 0]⟩,
  ⟨2, ![0, 0, 3, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 3, 0, 0, 2]⟩,
  ⟨3, ![0, 0, 3, 1, 0, 0]⟩,
  ⟨6, ![0, 0, 3, 1, 0, 1]⟩,
  ⟨3, ![0, 0, 3, 1, 0, 2]⟩,
  ⟨-1, ![0, 0, 3, 1, 1, 0]⟩,
  ⟨-2, ![0, 0, 3, 1, 1, 1]⟩,
  ⟨-1, ![0, 0, 3, 1, 1, 2]⟩,
  ⟨3, ![0, 0, 3, 2, 0, 0]⟩,
  ⟨6, ![0, 0, 3, 2, 0, 1]⟩,
  ⟨3, ![0, 0, 3, 2, 0, 2]⟩,
  ⟨-2, ![0, 0, 3, 2, 1, 0]⟩,
  ⟨-4, ![0, 0, 3, 2, 1, 1]⟩,
  ⟨-2, ![0, 0, 3, 2, 1, 2]⟩,
  ⟨1, ![0, 0, 3, 3, 0, 0]⟩,
  ⟨2, ![0, 0, 3, 3, 0, 1]⟩,
  ⟨1, ![0, 0, 3, 3, 0, 2]⟩,
  ⟨-1, ![0, 0, 3, 3, 1, 0]⟩,
  ⟨-2, ![0, 0, 3, 3, 1, 1]⟩,
  ⟨-1, ![0, 0, 3, 3, 1, 2]⟩,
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
  ⟨6, ![0, 1, 1, 0, 0, 1]⟩,
  ⟨3, ![0, 1, 1, 0, 0, 2]⟩,
  ⟨4, ![0, 1, 1, 0, 1, 0]⟩,
  ⟨8, ![0, 1, 1, 0, 1, 1]⟩,
  ⟨4, ![0, 1, 1, 0, 1, 2]⟩,
  ⟨1, ![0, 1, 1, 0, 2, 0]⟩,
  ⟨2, ![0, 1, 1, 0, 2, 1]⟩,
  ⟨1, ![0, 1, 1, 0, 2, 2]⟩,
  ⟨9, ![0, 1, 1, 1, 0, 0]⟩,
  ⟨18, ![0, 1, 1, 1, 0, 1]⟩,
  ⟨9, ![0, 1, 1, 1, 0, 2]⟩,
  ⟨8, ![0, 1, 1, 1, 1, 0]⟩,
  ⟨16, ![0, 1, 1, 1, 1, 1]⟩,
  ⟨8, ![0, 1, 1, 1, 1, 2]⟩,
  ⟨1, ![0, 1, 1, 1, 2, 0]⟩,
  ⟨2, ![0, 1, 1, 1, 2, 1]⟩,
  ⟨1, ![0, 1, 1, 1, 2, 2]⟩,
  ⟨9, ![0, 1, 1, 2, 0, 0]⟩,
  ⟨18, ![0, 1, 1, 2, 0, 1]⟩,
  ⟨9, ![0, 1, 1, 2, 0, 2]⟩,
  ⟨4, ![0, 1, 1, 2, 1, 0]⟩,
  ⟨8, ![0, 1, 1, 2, 1, 1]⟩,
  ⟨4, ![0, 1, 1, 2, 1, 2]⟩,
  ⟨3, ![0, 1, 1, 3, 0, 0]⟩,
  ⟨6, ![0, 1, 1, 3, 0, 1]⟩,
  ⟨3, ![0, 1, 1, 3, 0, 2]⟩,
  ⟨3, ![0, 1, 2, 0, 0, 0]⟩,
  ⟨6, ![0, 1, 2, 0, 0, 1]⟩,
  ⟨3, ![0, 1, 2, 0, 0, 2]⟩,
  ⟨2, ![0, 1, 2, 0, 1, 0]⟩,
  ⟨4, ![0, 1, 2, 0, 1, 1]⟩,
  ⟨2, ![0, 1, 2, 0, 1, 2]⟩,
  ⟨9, ![0, 1, 2, 1, 0, 0]⟩,
  ⟨18, ![0, 1, 2, 1, 0, 1]⟩,
  ⟨9, ![0, 1, 2, 1, 0, 2]⟩,
  ⟨4, ![0, 1, 2, 1, 1, 0]⟩,
  ⟨8, ![0, 1, 2, 1, 1, 1]⟩,
  ⟨4, ![0, 1, 2, 1, 1, 2]⟩,
  ⟨9, ![0, 1, 2, 2, 0, 0]⟩,
  ⟨18, ![0, 1, 2, 2, 0, 1]⟩,
  ⟨9, ![0, 1, 2, 2, 0, 2]⟩,
  ⟨2, ![0, 1, 2, 2, 1, 0]⟩,
  ⟨4, ![0, 1, 2, 2, 1, 1]⟩,
  ⟨2, ![0, 1, 2, 2, 1, 2]⟩,
  ⟨3, ![0, 1, 2, 3, 0, 0]⟩,
  ⟨6, ![0, 1, 2, 3, 0, 1]⟩,
  ⟨3, ![0, 1, 2, 3, 0, 2]⟩,
  ⟨1, ![0, 1, 3, 0, 0, 0]⟩,
  ⟨2, ![0, 1, 3, 0, 0, 1]⟩,
  ⟨1, ![0, 1, 3, 0, 0, 2]⟩,
  ⟨3, ![0, 1, 3, 1, 0, 0]⟩,
  ⟨6, ![0, 1, 3, 1, 0, 1]⟩,
  ⟨3, ![0, 1, 3, 1, 0, 2]⟩,
  ⟨3, ![0, 1, 3, 2, 0, 0]⟩,
  ⟨6, ![0, 1, 3, 2, 0, 1]⟩,
  ⟨3, ![0, 1, 3, 2, 0, 2]⟩,
  ⟨1, ![0, 1, 3, 3, 0, 0]⟩,
  ⟨2, ![0, 1, 3, 3, 0, 1]⟩,
  ⟨1, ![0, 1, 3, 3, 0, 2]⟩,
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
  ⟨6, ![1, 0, 1, 0, 0, 1]⟩,
  ⟨3, ![1, 0, 1, 0, 0, 2]⟩,
  ⟨3, ![1, 0, 1, 0, 1, 0]⟩,
  ⟨6, ![1, 0, 1, 0, 1, 1]⟩,
  ⟨3, ![1, 0, 1, 0, 1, 2]⟩,
  ⟨8, ![1, 0, 1, 1, 0, 0]⟩,
  ⟨16, ![1, 0, 1, 1, 0, 1]⟩,
  ⟨8, ![1, 0, 1, 1, 0, 2]⟩,
  ⟨4, ![1, 0, 1, 1, 1, 0]⟩,
  ⟨8, ![1, 0, 1, 1, 1, 1]⟩,
  ⟨4, ![1, 0, 1, 1, 1, 2]⟩,
  ⟨7, ![1, 0, 1, 2, 0, 0]⟩,
  ⟨14, ![1, 0, 1, 2, 0, 1]⟩,
  ⟨7, ![1, 0, 1, 2, 0, 2]⟩,
  ⟨-1, ![1, 0, 1, 2, 1, 0]⟩,
  ⟨-2, ![1, 0, 1, 2, 1, 1]⟩,
  ⟨-1, ![1, 0, 1, 2, 1, 2]⟩,
  ⟨2, ![1, 0, 1, 3, 0, 0]⟩,
  ⟨4, ![1, 0, 1, 3, 0, 1]⟩,
  ⟨2, ![1, 0, 1, 3, 0, 2]⟩,
  ⟨-2, ![1, 0, 1, 3, 1, 0]⟩,
  ⟨-4, ![1, 0, 1, 3, 1, 1]⟩,
  ⟨-2, ![1, 0, 1, 3, 1, 2]⟩,
  ⟨3, ![1, 0, 2, 0, 0, 0]⟩,
  ⟨6, ![1, 0, 2, 0, 0, 1]⟩,
  ⟨3, ![1, 0, 2, 0, 0, 2]⟩,
  ⟨-1, ![1, 0, 2, 0, 2, 0]⟩,
  ⟨-2, ![1, 0, 2, 0, 2, 1]⟩,
  ⟨-1, ![1, 0, 2, 0, 2, 2]⟩,
  ⟨7, ![1, 0, 2, 1, 0, 0]⟩,
  ⟨14, ![1, 0, 2, 1, 0, 1]⟩,
  ⟨7, ![1, 0, 2, 1, 0, 2]⟩,
  ⟨-1, ![1, 0, 2, 1, 1, 0]⟩,
  ⟨-2, ![1, 0, 2, 1, 1, 1]⟩,
  ⟨-1, ![1, 0, 2, 1, 1, 2]⟩,
  ⟨5, ![1, 0, 2, 2, 0, 0]⟩,
  ⟨10, ![1, 0, 2, 2, 0, 1]⟩,
  ⟨5, ![1, 0, 2, 2, 0, 2]⟩,
  ⟨-2, ![1, 0, 2, 2, 1, 0]⟩,
  ⟨-4, ![1, 0, 2, 2, 1, 1]⟩,
  ⟨-2, ![1, 0, 2, 2, 1, 2]⟩,
  ⟨1, ![1, 0, 2, 2, 2, 0]⟩,
  ⟨2, ![1, 0, 2, 2, 2, 1]⟩,
  ⟨1, ![1, 0, 2, 2, 2, 2]⟩,
  ⟨1, ![1, 0, 2, 3, 0, 0]⟩,
  ⟨2, ![1, 0, 2, 3, 0, 1]⟩,
  ⟨1, ![1, 0, 2, 3, 0, 2]⟩,
  ⟨-1, ![1, 0, 2, 3, 1, 0]⟩,
  ⟨-2, ![1, 0, 2, 3, 1, 1]⟩,
  ⟨-1, ![1, 0, 2, 3, 1, 2]⟩,
  ⟨1, ![1, 0, 3, 0, 0, 0]⟩,
  ⟨2, ![1, 0, 3, 0, 0, 1]⟩,
  ⟨1, ![1, 0, 3, 0, 0, 2]⟩,
  ⟨-1, ![1, 0, 3, 0, 1, 0]⟩,
  ⟨-2, ![1, 0, 3, 0, 1, 1]⟩,
  ⟨-1, ![1, 0, 3, 0, 1, 2]⟩,
  ⟨2, ![1, 0, 3, 1, 0, 0]⟩,
  ⟨4, ![1, 0, 3, 1, 0, 1]⟩,
  ⟨2, ![1, 0, 3, 1, 0, 2]⟩,
  ⟨-2, ![1, 0, 3, 1, 1, 0]⟩,
  ⟨-4, ![1, 0, 3, 1, 1, 1]⟩,
  ⟨-2, ![1, 0, 3, 1, 1, 2]⟩,
  ⟨1, ![1, 0, 3, 2, 0, 0]⟩,
  ⟨2, ![1, 0, 3, 2, 0, 1]⟩,
  ⟨1, ![1, 0, 3, 2, 0, 2]⟩,
  ⟨-1, ![1, 0, 3, 2, 1, 0]⟩,
  ⟨-2, ![1, 0, 3, 2, 1, 1]⟩,
  ⟨-1, ![1, 0, 3, 2, 1, 2]⟩,
  ⟨1, ![1, 1, 0, 1, 0, 0]⟩,
  ⟨2, ![1, 1, 0, 1, 0, 1]⟩,
  ⟨1, ![1, 1, 0, 1, 0, 2]⟩,
  ⟨1, ![1, 1, 0, 1, 1, 0]⟩,
  ⟨2, ![1, 1, 0, 1, 1, 1]⟩,
  ⟨1, ![1, 1, 0, 1, 1, 2]⟩,
  ⟨2, ![1, 1, 0, 2, 0, 0]⟩,
  ⟨4, ![1, 1, 0, 2, 0, 1]⟩,
  ⟨2, ![1, 1, 0, 2, 0, 2]⟩,
  ⟨1, ![1, 1, 0, 2, 1, 0]⟩,
  ⟨2, ![1, 1, 0, 2, 1, 1]⟩,
  ⟨1, ![1, 1, 0, 2, 1, 2]⟩,
  ⟨1, ![1, 1, 0, 3, 0, 0]⟩,
  ⟨2, ![1, 1, 0, 3, 0, 1]⟩,
  ⟨1, ![1, 1, 0, 3, 0, 2]⟩,
  ⟨1, ![1, 1, 1, 0, 0, 0]⟩,
  ⟨2, ![1, 1, 1, 0, 0, 1]⟩,
  ⟨1, ![1, 1, 1, 0, 0, 2]⟩,
  ⟨1, ![1, 1, 1, 0, 1, 0]⟩,
  ⟨2, ![1, 1, 1, 0, 1, 1]⟩,
  ⟨1, ![1, 1, 1, 0, 1, 2]⟩,
  ⟨4, ![1, 1, 1, 1, 0, 0]⟩,
  ⟨8, ![1, 1, 1, 1, 0, 1]⟩,
  ⟨4, ![1, 1, 1, 1, 0, 2]⟩,
  ⟨2, ![1, 1, 1, 1, 1, 0]⟩,
  ⟨4, ![1, 1, 1, 1, 1, 1]⟩,
  ⟨2, ![1, 1, 1, 1, 1, 2]⟩,
  ⟨5, ![1, 1, 1, 2, 0, 0]⟩,
  ⟨10, ![1, 1, 1, 2, 0, 1]⟩,
  ⟨5, ![1, 1, 1, 2, 0, 2]⟩,
  ⟨1, ![1, 1, 1, 2, 1, 0]⟩,
  ⟨2, ![1, 1, 1, 2, 1, 1]⟩,
  ⟨1, ![1, 1, 1, 2, 1, 2]⟩,
  ⟨2, ![1, 1, 1, 3, 0, 0]⟩,
  ⟨4, ![1, 1, 1, 3, 0, 1]⟩,
  ⟨2, ![1, 1, 1, 3, 0, 2]⟩,
  ⟨2, ![1, 1, 2, 0, 0, 0]⟩,
  ⟨4, ![1, 1, 2, 0, 0, 1]⟩,
  ⟨2, ![1, 1, 2, 0, 0, 2]⟩,
  ⟨1, ![1, 1, 2, 0, 1, 0]⟩,
  ⟨2, ![1, 1, 2, 0, 1, 1]⟩,
  ⟨1, ![1, 1, 2, 0, 1, 2]⟩,
  ⟨5, ![1, 1, 2, 1, 0, 0]⟩,
  ⟨10, ![1, 1, 2, 1, 0, 1]⟩,
  ⟨5, ![1, 1, 2, 1, 0, 2]⟩,
  ⟨1, ![1, 1, 2, 1, 1, 0]⟩,
  ⟨2, ![1, 1, 2, 1, 1, 1]⟩,
  ⟨1, ![1, 1, 2, 1, 1, 2]⟩,
  ⟨4, ![1, 1, 2, 2, 0, 0]⟩,
  ⟨8, ![1, 1, 2, 2, 0, 1]⟩,
  ⟨4, ![1, 1, 2, 2, 0, 2]⟩,
  ⟨1, ![1, 1, 2, 3, 0, 0]⟩,
  ⟨2, ![1, 1, 2, 3, 0, 1]⟩,
  ⟨1, ![1, 1, 2, 3, 0, 2]⟩,
  ⟨1, ![1, 1, 3, 0, 0, 0]⟩,
  ⟨2, ![1, 1, 3, 0, 0, 1]⟩,
  ⟨1, ![1, 1, 3, 0, 0, 2]⟩,
  ⟨2, ![1, 1, 3, 1, 0, 0]⟩,
  ⟨4, ![1, 1, 3, 1, 0, 1]⟩,
  ⟨2, ![1, 1, 3, 1, 0, 2]⟩,
  ⟨1, ![1, 1, 3, 2, 0, 0]⟩,
  ⟨2, ![1, 1, 3, 2, 0, 1]⟩,
  ⟨1, ![1, 1, 3, 2, 0, 2]⟩,
  ⟨-1, ![1, 2, 0, 0, 0, 0]⟩,
  ⟨-2, ![1, 2, 0, 0, 0, 1]⟩,
  ⟨-1, ![1, 2, 0, 0, 0, 2]⟩,
  ⟨-2, ![1, 2, 0, 0, 1, 0]⟩,
  ⟨-4, ![1, 2, 0, 0, 1, 1]⟩,
  ⟨-2, ![1, 2, 0, 0, 1, 2]⟩,
  ⟨-1, ![1, 2, 0, 0, 2, 0]⟩,
  ⟨-2, ![1, 2, 0, 0, 2, 1]⟩,
  ⟨-1, ![1, 2, 0, 0, 2, 2]⟩,
  ⟨-2, ![1, 2, 0, 1, 0, 0]⟩,
  ⟨-4, ![1, 2, 0, 1, 0, 1]⟩,
  ⟨-2, ![1, 2, 0, 1, 0, 2]⟩,
  ⟨-2, ![1, 2, 0, 1, 1, 0]⟩,
  ⟨-4, ![1, 2, 0, 1, 1, 1]⟩,
  ⟨-2, ![1, 2, 0, 1, 1, 2]⟩,
  ⟨-1, ![1, 2, 0, 2, 0, 0]⟩,
  ⟨-2, ![1, 2, 0, 2, 0, 1]⟩,
  ⟨-1, ![1, 2, 0, 2, 0, 2]⟩,
  ⟨-2, ![1, 2, 1, 0, 0, 0]⟩,
  ⟨-4, ![1, 2, 1, 0, 0, 1]⟩,
  ⟨-2, ![1, 2, 1, 0, 0, 2]⟩,
  ⟨-2, ![1, 2, 1, 0, 1, 0]⟩,
  ⟨-4, ![1, 2, 1, 0, 1, 1]⟩,
  ⟨-2, ![1, 2, 1, 0, 1, 2]⟩,
  ⟨-4, ![1, 2, 1, 1, 0, 0]⟩,
  ⟨-8, ![1, 2, 1, 1, 0, 1]⟩,
  ⟨-4, ![1, 2, 1, 1, 0, 2]⟩,
  ⟨-2, ![1, 2, 1, 1, 1, 0]⟩,
  ⟨-4, ![1, 2, 1, 1, 1, 1]⟩,
  ⟨-2, ![1, 2, 1, 1, 1, 2]⟩,
  ⟨-2, ![1, 2, 1, 2, 0, 0]⟩,
  ⟨-4, ![1, 2, 1, 2, 0, 1]⟩,
  ⟨-2, ![1, 2, 1, 2, 0, 2]⟩,
  ⟨-1, ![1, 2, 2, 0, 0, 0]⟩,
  ⟨-2, ![1, 2, 2, 0, 0, 1]⟩,
  ⟨-1, ![1, 2, 2, 0, 0, 2]⟩,
  ⟨-2, ![1, 2, 2, 1, 0, 0]⟩,
  ⟨-4, ![1, 2, 2, 1, 0, 1]⟩,
  ⟨-2, ![1, 2, 2, 1, 0, 2]⟩,
  ⟨-1, ![1, 2, 2, 2, 0, 0]⟩,
  ⟨-2, ![1, 2, 2, 2, 0, 1]⟩,
  ⟨-1, ![1, 2, 2, 2, 0, 2]⟩,
  ⟨1, ![2, 0, 0, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 0, 2]⟩,
  ⟨1, ![2, 0, 0, 0, 1, 0]⟩,
  ⟨-1, ![2, 0, 0, 0, 1, 2]⟩,
  ⟨1, ![2, 0, 0, 0, 2, 0]⟩,
  ⟨-1, ![2, 0, 0, 0, 2, 1]⟩,
  ⟨-2, ![2, 0, 0, 0, 2, 2]⟩,
  ⟨2, ![2, 0, 0, 1, 0, 1]⟩,
  ⟨2, ![2, 0, 0, 1, 0, 2]⟩,
  ⟨2, ![2, 0, 0, 1, 1, 0]⟩,
  ⟨-2, ![2, 0, 0, 1, 1, 2]⟩,
  ⟨1, ![2, 0, 0, 1, 2, 0]⟩,
  ⟨-1, ![2, 0, 0, 1, 2, 2]⟩,
  ⟨1, ![2, 0, 0, 2, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 2, 0, 2]⟩,
  ⟨1, ![2, 0, 0, 2, 1, 0]⟩,
  ⟨-1, ![2, 0, 0, 2, 1, 2]⟩,
  ⟨1, ![2, 0, 0, 2, 2, 1]⟩,
  ⟨1, ![2, 0, 0, 2, 2, 2]⟩,
  ⟨2, ![2, 0, 1, 0, 0, 1]⟩,
  ⟨2, ![2, 0, 1, 0, 0, 2]⟩,
  ⟨2, ![2, 0, 1, 0, 1, 0]⟩,
  ⟨-2, ![2, 0, 1, 0, 1, 2]⟩,
  ⟨1, ![2, 0, 1, 0, 2, 0]⟩,
  ⟨-1, ![2, 0, 1, 0, 2, 2]⟩,
  ⟨4, ![2, 0, 1, 1, 0, 1]⟩,
  ⟨4, ![2, 0, 1, 1, 0, 2]⟩,
  ⟨4, ![2, 0, 1, 1, 1, 0]⟩,
  ⟨-4, ![2, 0, 1, 1, 1, 2]⟩,
  ⟨2, ![2, 0, 1, 2, 0, 1]⟩,
  ⟨2, ![2, 0, 1, 2, 0, 2]⟩,
  ⟨2, ![2, 0, 1, 2, 1, 0]⟩,
  ⟨-2, ![2, 0, 1, 2, 1, 2]⟩,
  ⟨-1, ![2, 0, 1, 2, 2, 0]⟩,
  ⟨1, ![2, 0, 1, 2, 2, 2]⟩,
  ⟨1, ![2, 0, 2, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 2, 0, 0, 2]⟩,
  ⟨1, ![2, 0, 2, 0, 1, 0]⟩,
  ⟨-1, ![2, 0, 2, 0, 1, 2]⟩,
  ⟨1, ![2, 0, 2, 0, 2, 1]⟩,
  ⟨1, ![2, 0, 2, 0, 2, 2]⟩,
  ⟨2, ![2, 0, 2, 1, 0, 1]⟩,
  ⟨2, ![2, 0, 2, 1, 0, 2]⟩,
  ⟨2, ![2, 0, 2, 1, 1, 0]⟩,
  ⟨-2, ![2, 0, 2, 1, 1, 2]⟩,
  ⟨-1, ![2, 0, 2, 1, 2, 0]⟩,
  ⟨1, ![2, 0, 2, 1, 2, 2]⟩,
  ⟨1, ![2, 0, 2, 2, 0, 1]⟩,
  ⟨1, ![2, 0, 2, 2, 0, 2]⟩,
  ⟨1, ![2, 0, 2, 2, 1, 0]⟩,
  ⟨-1, ![2, 0, 2, 2, 1, 2]⟩,
  ⟨-1, ![2, 0, 2, 2, 2, 0]⟩,
  ⟨-1, ![2, 0, 2, 2, 2, 1]⟩,
  ⟨-1, ![2, 1, 0, 0, 0, 0]⟩,
  ⟨1, ![2, 1, 0, 0, 0, 2]⟩,
  ⟨1, ![2, 1, 0, 0, 2, 0]⟩,
  ⟨-1, ![2, 1, 0, 0, 2, 2]⟩,
  ⟨-2, ![2, 1, 0, 1, 0, 0]⟩,
  ⟨2, ![2, 1, 0, 1, 0, 2]⟩,
  ⟨1, ![2, 1, 0, 1, 1, 0]⟩,
  ⟨-1, ![2, 1, 0, 1, 1, 2]⟩,
  ⟨1, ![2, 1, 0, 1, 2, 0]⟩,
  ⟨-1, ![2, 1, 0, 1, 2, 2]⟩,
  ⟨-1, ![2, 1, 0, 2, 0, 0]⟩,
  ⟨1, ![2, 1, 0, 2, 0, 2]⟩,
  ⟨1, ![2, 1, 0, 2, 1, 0]⟩,
  ⟨-1, ![2, 1, 0, 2, 1, 2]⟩,
  ⟨-2, ![2, 1, 1, 0, 0, 0]⟩,
  ⟨2, ![2, 1, 1, 0, 0, 2]⟩,
  ⟨1, ![2, 1, 1, 0, 1, 0]⟩,
  ⟨-1, ![2, 1, 1, 0, 1, 2]⟩,
  ⟨1, ![2, 1, 1, 0, 2, 0]⟩,
  ⟨-1, ![2, 1, 1, 0, 2, 2]⟩,
  ⟨-4, ![2, 1, 1, 1, 0, 0]⟩,
  ⟨4, ![2, 1, 1, 1, 0, 2]⟩,
  ⟨4, ![2, 1, 1, 1, 1, 0]⟩,
  ⟨2, ![2, 1, 1, 1, 1, 1]⟩,
  ⟨-2, ![2, 1, 1, 1, 1, 2]⟩,
  ⟨1, ![2, 1, 1, 1, 2, 0]⟩,
  ⟨-1, ![2, 1, 1, 1, 2, 2]⟩,
  ⟨-2, ![2, 1, 1, 2, 0, 0]⟩,
  ⟨2, ![2, 1, 1, 2, 0, 2]⟩,
  ⟨3, ![2, 1, 1, 2, 1, 0]⟩,
  ⟨2, ![2, 1, 1, 2, 1, 1]⟩,
  ⟨-1, ![2, 1, 1, 2, 1, 2]⟩,
  ⟨-1, ![2, 1, 2, 0, 0, 0]⟩,
  ⟨1, ![2, 1, 2, 0, 0, 2]⟩,
  ⟨1, ![2, 1, 2, 0, 1, 0]⟩,
  ⟨-1, ![2, 1, 2, 0, 1, 2]⟩,
  ⟨-2, ![2, 1, 2, 1, 0, 0]⟩,
  ⟨2, ![2, 1, 2, 1, 0, 2]⟩,
  ⟨3, ![2, 1, 2, 1, 1, 0]⟩,
  ⟨2, ![2, 1, 2, 1, 1, 1]⟩,
  ⟨-1, ![2, 1, 2, 1, 1, 2]⟩,
  ⟨-1, ![2, 1, 2, 2, 0, 0]⟩,
  ⟨1, ![2, 1, 2, 2, 0, 2]⟩,
  ⟨2, ![2, 1, 2, 2, 1, 0]⟩,
  ⟨2, ![2, 1, 2, 2, 1, 1]⟩,
  ⟨-1, ![2, 2, 0, 0, 0, 0]⟩,
  ⟨-1, ![2, 2, 0, 0, 0, 1]⟩,
  ⟨-1, ![2, 2, 0, 0, 1, 0]⟩,
  ⟨1, ![2, 2, 0, 0, 1, 2]⟩,
  ⟨1, ![2, 2, 0, 0, 2, 1]⟩,
  ⟨1, ![2, 2, 0, 0, 2, 2]⟩,
  ⟨-2, ![2, 2, 0, 1, 0, 0]⟩,
  ⟨-2, ![2, 2, 0, 1, 0, 1]⟩,
  ⟨-1, ![2, 2, 0, 1, 1, 0]⟩,
  ⟨1, ![2, 2, 0, 1, 1, 2]⟩,
  ⟨-1, ![2, 2, 0, 2, 0, 0]⟩,
  ⟨-1, ![2, 2, 0, 2, 0, 1]⟩,
  ⟨-2, ![2, 2, 1, 0, 0, 0]⟩,
  ⟨-2, ![2, 2, 1, 0, 0, 1]⟩,
  ⟨-1, ![2, 2, 1, 0, 1, 0]⟩,
  ⟨1, ![2, 2, 1, 0, 1, 2]⟩,
  ⟨-4, ![2, 2, 1, 1, 0, 0]⟩,
  ⟨-4, ![2, 2, 1, 1, 0, 1]⟩,
  ⟨-1, ![2, 2, 1, 1, 1, 0]⟩,
  ⟨1, ![2, 2, 1, 1, 1, 2]⟩,
  ⟨-2, ![2, 2, 1, 2, 0, 0]⟩,
  ⟨-2, ![2, 2, 1, 2, 0, 1]⟩,
  ⟨-1, ![2, 2, 2, 0, 0, 0]⟩,
  ⟨-1, ![2, 2, 2, 0, 0, 1]⟩,
  ⟨-2, ![2, 2, 2, 1, 0, 0]⟩,
  ⟨-2, ![2, 2, 2, 1, 0, 1]⟩,
  ⟨-1, ![2, 2, 2, 2, 0, 0]⟩,
  ⟨-1, ![2, 2, 2, 2, 0, 1]⟩]

def terms (j : Fin 103) : List (SectionPolynomial.Term 6) :=
  if j = 21 then row21 else
  []

end OMA.MDO4.SixSectionData

namespace OMA.MDO4.FiveSectionData

def axes (j : Fin 73) : Fin 5 ↪ Fin 13 :=
  if j = 37 then ⟨![0, 3, 4, 9, 10], by decide +kernel⟩ else
  ⟨![0, 1, 2, 3, 4], by decide +kernel⟩

private def row37 : List (SectionPolynomial.Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨2, ![0, 0, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 0, 0, 2]⟩,
  ⟨2, ![0, 0, 0, 1, 0]⟩,
  ⟨4, ![0, 0, 0, 1, 1]⟩,
  ⟨2, ![0, 0, 0, 1, 2]⟩,
  ⟨1, ![0, 0, 0, 2, 0]⟩,
  ⟨2, ![0, 0, 0, 2, 1]⟩,
  ⟨1, ![0, 0, 0, 2, 2]⟩,
  ⟨3, ![0, 0, 1, 0, 0]⟩,
  ⟨6, ![0, 0, 1, 0, 1]⟩,
  ⟨3, ![0, 0, 1, 0, 2]⟩,
  ⟨4, ![0, 0, 1, 1, 0]⟩,
  ⟨8, ![0, 0, 1, 1, 1]⟩,
  ⟨4, ![0, 0, 1, 1, 2]⟩,
  ⟨1, ![0, 0, 1, 2, 0]⟩,
  ⟨2, ![0, 0, 1, 2, 1]⟩,
  ⟨1, ![0, 0, 1, 2, 2]⟩,
  ⟨3, ![0, 0, 2, 0, 0]⟩,
  ⟨6, ![0, 0, 2, 0, 1]⟩,
  ⟨3, ![0, 0, 2, 0, 2]⟩,
  ⟨2, ![0, 0, 2, 1, 0]⟩,
  ⟨4, ![0, 0, 2, 1, 1]⟩,
  ⟨2, ![0, 0, 2, 1, 2]⟩,
  ⟨1, ![0, 0, 3, 0, 0]⟩,
  ⟨2, ![0, 0, 3, 0, 1]⟩,
  ⟨1, ![0, 0, 3, 0, 2]⟩,
  ⟨3, ![0, 1, 0, 0, 0]⟩,
  ⟨6, ![0, 1, 0, 0, 1]⟩,
  ⟨3, ![0, 1, 0, 0, 2]⟩,
  ⟨4, ![0, 1, 0, 1, 0]⟩,
  ⟨8, ![0, 1, 0, 1, 1]⟩,
  ⟨4, ![0, 1, 0, 1, 2]⟩,
  ⟨1, ![0, 1, 0, 2, 0]⟩,
  ⟨2, ![0, 1, 0, 2, 1]⟩,
  ⟨1, ![0, 1, 0, 2, 2]⟩,
  ⟨9, ![0, 1, 1, 0, 0]⟩,
  ⟨18, ![0, 1, 1, 0, 1]⟩,
  ⟨9, ![0, 1, 1, 0, 2]⟩,
  ⟨7, ![0, 1, 1, 1, 0]⟩,
  ⟨14, ![0, 1, 1, 1, 1]⟩,
  ⟨7, ![0, 1, 1, 1, 2]⟩,
  ⟨9, ![0, 1, 2, 0, 0]⟩,
  ⟨18, ![0, 1, 2, 0, 1]⟩,
  ⟨9, ![0, 1, 2, 0, 2]⟩,
  ⟨2, ![0, 1, 2, 1, 0]⟩,
  ⟨4, ![0, 1, 2, 1, 1]⟩,
  ⟨2, ![0, 1, 2, 1, 2]⟩,
  ⟨-1, ![0, 1, 2, 2, 0]⟩,
  ⟨-2, ![0, 1, 2, 2, 1]⟩,
  ⟨-1, ![0, 1, 2, 2, 2]⟩,
  ⟨3, ![0, 1, 3, 0, 0]⟩,
  ⟨6, ![0, 1, 3, 0, 1]⟩,
  ⟨3, ![0, 1, 3, 0, 2]⟩,
  ⟨-1, ![0, 1, 3, 1, 0]⟩,
  ⟨-2, ![0, 1, 3, 1, 1]⟩,
  ⟨-1, ![0, 1, 3, 1, 2]⟩,
  ⟨3, ![0, 2, 0, 0, 0]⟩,
  ⟨6, ![0, 2, 0, 0, 1]⟩,
  ⟨3, ![0, 2, 0, 0, 2]⟩,
  ⟨2, ![0, 2, 0, 1, 0]⟩,
  ⟨4, ![0, 2, 0, 1, 1]⟩,
  ⟨2, ![0, 2, 0, 1, 2]⟩,
  ⟨9, ![0, 2, 1, 0, 0]⟩,
  ⟨18, ![0, 2, 1, 0, 1]⟩,
  ⟨9, ![0, 2, 1, 0, 2]⟩,
  ⟨2, ![0, 2, 1, 1, 0]⟩,
  ⟨4, ![0, 2, 1, 1, 1]⟩,
  ⟨2, ![0, 2, 1, 1, 2]⟩,
  ⟨-1, ![0, 2, 1, 2, 0]⟩,
  ⟨-2, ![0, 2, 1, 2, 1]⟩,
  ⟨-1, ![0, 2, 1, 2, 2]⟩,
  ⟨9, ![0, 2, 2, 0, 0]⟩,
  ⟨18, ![0, 2, 2, 0, 1]⟩,
  ⟨9, ![0, 2, 2, 0, 2]⟩,
  ⟨-2, ![0, 2, 2, 1, 0]⟩,
  ⟨-4, ![0, 2, 2, 1, 1]⟩,
  ⟨-2, ![0, 2, 2, 1, 2]⟩,
  ⟨-1, ![0, 2, 2, 2, 0]⟩,
  ⟨-2, ![0, 2, 2, 2, 1]⟩,
  ⟨-1, ![0, 2, 2, 2, 2]⟩,
  ⟨3, ![0, 2, 3, 0, 0]⟩,
  ⟨6, ![0, 2, 3, 0, 1]⟩,
  ⟨3, ![0, 2, 3, 0, 2]⟩,
  ⟨-2, ![0, 2, 3, 1, 0]⟩,
  ⟨-4, ![0, 2, 3, 1, 1]⟩,
  ⟨-2, ![0, 2, 3, 1, 2]⟩,
  ⟨1, ![0, 3, 0, 0, 0]⟩,
  ⟨2, ![0, 3, 0, 0, 1]⟩,
  ⟨1, ![0, 3, 0, 0, 2]⟩,
  ⟨3, ![0, 3, 1, 0, 0]⟩,
  ⟨6, ![0, 3, 1, 0, 1]⟩,
  ⟨3, ![0, 3, 1, 0, 2]⟩,
  ⟨-1, ![0, 3, 1, 1, 0]⟩,
  ⟨-2, ![0, 3, 1, 1, 1]⟩,
  ⟨-1, ![0, 3, 1, 1, 2]⟩,
  ⟨3, ![0, 3, 2, 0, 0]⟩,
  ⟨6, ![0, 3, 2, 0, 1]⟩,
  ⟨3, ![0, 3, 2, 0, 2]⟩,
  ⟨-2, ![0, 3, 2, 1, 0]⟩,
  ⟨-4, ![0, 3, 2, 1, 1]⟩,
  ⟨-2, ![0, 3, 2, 1, 2]⟩,
  ⟨1, ![0, 3, 3, 0, 0]⟩,
  ⟨2, ![0, 3, 3, 0, 1]⟩,
  ⟨1, ![0, 3, 3, 0, 2]⟩,
  ⟨-1, ![0, 3, 3, 1, 0]⟩,
  ⟨-2, ![0, 3, 3, 1, 1]⟩,
  ⟨-1, ![0, 3, 3, 1, 2]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨2, ![1, 0, 0, 0, 1]⟩,
  ⟨1, ![1, 0, 0, 0, 2]⟩,
  ⟨2, ![1, 0, 0, 1, 0]⟩,
  ⟨4, ![1, 0, 0, 1, 1]⟩,
  ⟨2, ![1, 0, 0, 1, 2]⟩,
  ⟨1, ![1, 0, 0, 2, 0]⟩,
  ⟨2, ![1, 0, 0, 2, 1]⟩,
  ⟨1, ![1, 0, 0, 2, 2]⟩,
  ⟨3, ![1, 0, 1, 0, 0]⟩,
  ⟨6, ![1, 0, 1, 0, 1]⟩,
  ⟨3, ![1, 0, 1, 0, 2]⟩,
  ⟨3, ![1, 0, 1, 1, 0]⟩,
  ⟨6, ![1, 0, 1, 1, 1]⟩,
  ⟨3, ![1, 0, 1, 1, 2]⟩,
  ⟨3, ![1, 0, 2, 0, 0]⟩,
  ⟨6, ![1, 0, 2, 0, 1]⟩,
  ⟨3, ![1, 0, 2, 0, 2]⟩,
  ⟨-1, ![1, 0, 2, 2, 0]⟩,
  ⟨-2, ![1, 0, 2, 2, 1]⟩,
  ⟨-1, ![1, 0, 2, 2, 2]⟩,
  ⟨1, ![1, 0, 3, 0, 0]⟩,
  ⟨2, ![1, 0, 3, 0, 1]⟩,
  ⟨1, ![1, 0, 3, 0, 2]⟩,
  ⟨-1, ![1, 0, 3, 1, 0]⟩,
  ⟨-2, ![1, 0, 3, 1, 1]⟩,
  ⟨-1, ![1, 0, 3, 1, 2]⟩,
  ⟨3, ![1, 1, 0, 0, 0]⟩,
  ⟨6, ![1, 1, 0, 0, 1]⟩,
  ⟨3, ![1, 1, 0, 0, 2]⟩,
  ⟨3, ![1, 1, 0, 1, 0]⟩,
  ⟨6, ![1, 1, 0, 1, 1]⟩,
  ⟨3, ![1, 1, 0, 1, 2]⟩,
  ⟨8, ![1, 1, 1, 0, 0]⟩,
  ⟨16, ![1, 1, 1, 0, 1]⟩,
  ⟨8, ![1, 1, 1, 0, 2]⟩,
  ⟨4, ![1, 1, 1, 1, 0]⟩,
  ⟨8, ![1, 1, 1, 1, 1]⟩,
  ⟨4, ![1, 1, 1, 1, 2]⟩,
  ⟨7, ![1, 1, 2, 0, 0]⟩,
  ⟨14, ![1, 1, 2, 0, 1]⟩,
  ⟨7, ![1, 1, 2, 0, 2]⟩,
  ⟨-1, ![1, 1, 2, 1, 0]⟩,
  ⟨-2, ![1, 1, 2, 1, 1]⟩,
  ⟨-1, ![1, 1, 2, 1, 2]⟩,
  ⟨2, ![1, 1, 3, 0, 0]⟩,
  ⟨4, ![1, 1, 3, 0, 1]⟩,
  ⟨2, ![1, 1, 3, 0, 2]⟩,
  ⟨-2, ![1, 1, 3, 1, 0]⟩,
  ⟨-4, ![1, 1, 3, 1, 1]⟩,
  ⟨-2, ![1, 1, 3, 1, 2]⟩,
  ⟨3, ![1, 2, 0, 0, 0]⟩,
  ⟨6, ![1, 2, 0, 0, 1]⟩,
  ⟨3, ![1, 2, 0, 0, 2]⟩,
  ⟨-1, ![1, 2, 0, 2, 0]⟩,
  ⟨-2, ![1, 2, 0, 2, 1]⟩,
  ⟨-1, ![1, 2, 0, 2, 2]⟩,
  ⟨7, ![1, 2, 1, 0, 0]⟩,
  ⟨14, ![1, 2, 1, 0, 1]⟩,
  ⟨7, ![1, 2, 1, 0, 2]⟩,
  ⟨-1, ![1, 2, 1, 1, 0]⟩,
  ⟨-2, ![1, 2, 1, 1, 1]⟩,
  ⟨-1, ![1, 2, 1, 1, 2]⟩,
  ⟨5, ![1, 2, 2, 0, 0]⟩,
  ⟨10, ![1, 2, 2, 0, 1]⟩,
  ⟨5, ![1, 2, 2, 0, 2]⟩,
  ⟨-2, ![1, 2, 2, 1, 0]⟩,
  ⟨-4, ![1, 2, 2, 1, 1]⟩,
  ⟨-2, ![1, 2, 2, 1, 2]⟩,
  ⟨1, ![1, 2, 2, 2, 0]⟩,
  ⟨2, ![1, 2, 2, 2, 1]⟩,
  ⟨1, ![1, 2, 2, 2, 2]⟩,
  ⟨1, ![1, 2, 3, 0, 0]⟩,
  ⟨2, ![1, 2, 3, 0, 1]⟩,
  ⟨1, ![1, 2, 3, 0, 2]⟩,
  ⟨-1, ![1, 2, 3, 1, 0]⟩,
  ⟨-2, ![1, 2, 3, 1, 1]⟩,
  ⟨-1, ![1, 2, 3, 1, 2]⟩,
  ⟨1, ![1, 3, 0, 0, 0]⟩,
  ⟨2, ![1, 3, 0, 0, 1]⟩,
  ⟨1, ![1, 3, 0, 0, 2]⟩,
  ⟨-1, ![1, 3, 0, 1, 0]⟩,
  ⟨-2, ![1, 3, 0, 1, 1]⟩,
  ⟨-1, ![1, 3, 0, 1, 2]⟩,
  ⟨2, ![1, 3, 1, 0, 0]⟩,
  ⟨4, ![1, 3, 1, 0, 1]⟩,
  ⟨2, ![1, 3, 1, 0, 2]⟩,
  ⟨-2, ![1, 3, 1, 1, 0]⟩,
  ⟨-4, ![1, 3, 1, 1, 1]⟩,
  ⟨-2, ![1, 3, 1, 1, 2]⟩,
  ⟨1, ![1, 3, 2, 0, 0]⟩,
  ⟨2, ![1, 3, 2, 0, 1]⟩,
  ⟨1, ![1, 3, 2, 0, 2]⟩,
  ⟨-1, ![1, 3, 2, 1, 0]⟩,
  ⟨-2, ![1, 3, 2, 1, 1]⟩,
  ⟨-1, ![1, 3, 2, 1, 2]⟩,
  ⟨1, ![2, 0, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 2]⟩,
  ⟨1, ![2, 0, 0, 1, 0]⟩,
  ⟨-1, ![2, 0, 0, 1, 2]⟩,
  ⟨1, ![2, 0, 0, 2, 0]⟩,
  ⟨-1, ![2, 0, 0, 2, 1]⟩,
  ⟨-2, ![2, 0, 0, 2, 2]⟩,
  ⟨2, ![2, 0, 1, 0, 1]⟩,
  ⟨2, ![2, 0, 1, 0, 2]⟩,
  ⟨2, ![2, 0, 1, 1, 0]⟩,
  ⟨-2, ![2, 0, 1, 1, 2]⟩,
  ⟨1, ![2, 0, 1, 2, 0]⟩,
  ⟨-1, ![2, 0, 1, 2, 2]⟩,
  ⟨1, ![2, 0, 2, 0, 1]⟩,
  ⟨1, ![2, 0, 2, 0, 2]⟩,
  ⟨1, ![2, 0, 2, 1, 0]⟩,
  ⟨-1, ![2, 0, 2, 1, 2]⟩,
  ⟨1, ![2, 0, 2, 2, 1]⟩,
  ⟨1, ![2, 0, 2, 2, 2]⟩,
  ⟨2, ![2, 1, 0, 0, 1]⟩,
  ⟨2, ![2, 1, 0, 0, 2]⟩,
  ⟨2, ![2, 1, 0, 1, 0]⟩,
  ⟨-2, ![2, 1, 0, 1, 2]⟩,
  ⟨1, ![2, 1, 0, 2, 0]⟩,
  ⟨-1, ![2, 1, 0, 2, 2]⟩,
  ⟨4, ![2, 1, 1, 0, 1]⟩,
  ⟨4, ![2, 1, 1, 0, 2]⟩,
  ⟨4, ![2, 1, 1, 1, 0]⟩,
  ⟨-4, ![2, 1, 1, 1, 2]⟩,
  ⟨2, ![2, 1, 2, 0, 1]⟩,
  ⟨2, ![2, 1, 2, 0, 2]⟩,
  ⟨2, ![2, 1, 2, 1, 0]⟩,
  ⟨-2, ![2, 1, 2, 1, 2]⟩,
  ⟨-1, ![2, 1, 2, 2, 0]⟩,
  ⟨1, ![2, 1, 2, 2, 2]⟩,
  ⟨1, ![2, 2, 0, 0, 1]⟩,
  ⟨1, ![2, 2, 0, 0, 2]⟩,
  ⟨1, ![2, 2, 0, 1, 0]⟩,
  ⟨-1, ![2, 2, 0, 1, 2]⟩,
  ⟨1, ![2, 2, 0, 2, 1]⟩,
  ⟨1, ![2, 2, 0, 2, 2]⟩,
  ⟨2, ![2, 2, 1, 0, 1]⟩,
  ⟨2, ![2, 2, 1, 0, 2]⟩,
  ⟨2, ![2, 2, 1, 1, 0]⟩,
  ⟨-2, ![2, 2, 1, 1, 2]⟩,
  ⟨-1, ![2, 2, 1, 2, 0]⟩,
  ⟨1, ![2, 2, 1, 2, 2]⟩,
  ⟨1, ![2, 2, 2, 0, 1]⟩,
  ⟨1, ![2, 2, 2, 0, 2]⟩,
  ⟨1, ![2, 2, 2, 1, 0]⟩,
  ⟨-1, ![2, 2, 2, 1, 2]⟩,
  ⟨-1, ![2, 2, 2, 2, 0]⟩,
  ⟨-1, ![2, 2, 2, 2, 1]⟩]

def terms (j : Fin 73) : List (SectionPolynomial.Term 5) :=
  if j = 37 then row37 else
  []

end OMA.MDO4.FiveSectionData

namespace OMA.MDO4.FiveSectionProjection

open scoped BigOperators

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open SectionPolynomial (value polynomial)

open FiveSectionData (axes terms)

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

theorem eq_zero_of_box_eval {s : ℕ} (d : Fin s → ℕ) (p : MvPolynomial (Fin s) ℤ)
    {b : ℤ} (hb : 0 < b) (hd : ∀ i, p.degreeOf i ≤ d i) (hc : ∀ m, |p.coeff m| < b)
    (he : MvPolynomial.eval (fun i => b^(place d i)) p = 0) : p = 0 := by
  have hzero : encode d p = 0 := KroneckerCertificate.polynomial_eq_zero_of_eval_zero _ hb
    (encoded_coeff_bound d p hd hb hc) ((eval_encode d p b).trans he)
  ext m
  by_cases hm : m ∈ p.support
  · rw [← coeff_encode d p hd hm,hzero,Polynomial.coeff_zero,MvPolynomial.coeff_zero]
  · rw [MvPolynomial.notMem_support_iff.mp hm,MvPolynomial.coeff_zero]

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

namespace OMA.MDO4.KroneckerMixed

open scoped BigOperators Polynomial

open Polynomial

theorem eq_of_slices {s : ℕ} (d : Fin (s+1) → ℕ) (p q : MvPolynomial (Fin (s+1)) ℤ)
    {b : ℤ} (hb : 0 < b) (hp : ∀ i, p.degreeOf i ≤ d i) (hq : ∀ i, q.degreeOf i ≤ d i)
    (hc : ∀ m, |p.coeff m-q.coeff m| < b) (f : Fin (d 0+1) → ℤ) (hf : Function.Injective f)
    (he : ∀ k, let x := Fin.cons (f k) (fun i : Fin s => b^(PackedSignCertificate.place (d ∘ Fin.succ) i))
      MvPolynomial.eval x p = MvPolynomial.eval x q) : p = q := by
  let P := p-q
  let x := fun i : Fin s => b^(PackedSignCertificate.place (d ∘ Fin.succ) i)
  let T := MvPolynomial.finSuccEquiv ℤ s P
  let Q := Polynomial.map (MvPolynomial.eval x) T
  have hdeg (i : Fin (s+1)) : P.degreeOf i ≤ d i :=
    (MvPolynomial.degreeOf_sub_le i p q).trans (max_le (hp i) (hq i))
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hf
    · intro k
      have h0 : MvPolynomial.eval (Fin.cons (f k) x) P = 0 := by
        dsimp only [P]
        rw [map_sub,sub_eq_zero]
        exact he k
      simpa only [MvPolynomial.eval_eq_eval_mv_eval'] using h0
    · have hn := (Polynomial.natDegree_map_le (f := MvPolynomial.eval x) (p := T)).trans
          (show T.natDegree ≤ d 0 by simpa only [T,MvPolynomial.natDegree_finSuccEquiv] using hdeg 0)
      simpa only [Fintype.card_fin] using Nat.lt_succ_of_le hn
  apply sub_eq_zero.mp
  apply (MvPolynomial.finSuccEquiv ℤ s).injective
  rw [map_zero]
  apply Polynomial.ext
  intro k
  rw [Polynomial.coeff_zero]
  apply PackedSignCertificate.eq_zero_of_box_eval (d ∘ Fin.succ) _ hb
  · exact fun j => (MvPolynomial.degreeOf_coeff_finSuccEquiv P j k).trans (hdeg j.succ)
  · intro m
    rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    simpa only [P,MvPolynomial.coeff_sub] using hc _
  · have h := congrArg (fun q : Polynomial ℤ => q.coeff k) hQ
    simpa only [Q,T,Polynomial.coeff_map,Polynomial.coeff_zero] using h

end OMA.MDO4.KroneckerMixed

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

def checkMixedSlices (d : Fin (s+1) → ℕ) (w : ℕ) (a b : Expr (s+1)) : Bool :=
  let tail := fun i : Fin s => (((1 : ℕ) <<< (w*PackedSignCertificate.place (d ∘ Fin.succ) i)) : ℤ)
  decide (a.bound+b.bound < 2^w) &&
  (decide (∀ i, a.deg i ≤ d i ∧ b.deg i ≤ d i) &&
    decide (∀ k : Fin (d 0+1), a.value (Fin.cons (k.val : ℤ) tail) = b.value (Fin.cons (k.val : ℤ) tail)))

theorem value_eq_of_checkMixedSlices {R : Type*} [CommRing R] (d : Fin (s+1) → ℕ) (w : ℕ)
    (a b : Expr (s+1)) (h : checkMixedSlices d w a b = true) (x : Fin (s+1) → R) :
    a.value x = b.value x := by
  simp only [checkMixedSlices,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hb,hd,hv⟩ := h
  have he : a.poly = b.poly := by
    apply KroneckerMixed.eq_of_slices d a.poly b.poly (b := (2:ℤ)^w) (f := fun k => (k.val : ℤ))
    · positivity
    · exact fun i => (a.degree i).trans (hd i).1
    · exact fun i => (b.degree i).trans (hd i).2
    · intro m
      have ht := (abs_sub _ _).trans (add_le_add (abs_coeff_le a.size m) (abs_coeff_le b.size m))
      exact ht.trans_lt (by exact_mod_cast hb)
    · exact fun _ _ h => Fin.ext (Int.ofNat_inj.mp h)
    · simpa only [Expr.eval_poly,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul] using hv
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

namespace OMA.MDO4.SectionSupportTable

open scoped BigOperators

open ContactOrbitData (axis)

open SectionPolynomial (Term)

def positiveCoefficients {s : ℕ} : List (Term s) → Bool
  | [] => false
  | t :: l => decide (0 < t.coefficient) &&
      (decide (∀ i : Fin s, t.powers i = 0) && l.all (fun u => decide (0 ≤ u.coefficient)))

theorem positive_of_coefficients {s : ℕ} (l : List (Term s)) (h : positiveCoefficients l = true)
    (u : Fin s → ℝ) (hu : ∀ i, 0 ≤ u i) : 0 < SectionBudget.evaluate u (SectionPolynomial.polynomial l) := by
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  cases l with
  | nil => simp [positiveCoefficients] at h
  | cons t l =>
    have hh : 0 < t.coefficient ∧ (∀ i, t.powers i = 0) ∧ ∀ w ∈ l, 0 ≤ w.coefficient := by
      simpa [positiveCoefficients, List.all_eq_true] using h
    exact SectionPolynomial.value_pos_of_constant u hu t l hh.1 hh.2.1 hh.2.2

end OMA.MDO4.SectionSupportTable

namespace OMA.MDO4.FiveChamberCertificate

open scoped BigOperators

open SectionExpression (Expr)

open SectionPolynomial (Term value value_nonneg)

open SectionSupportTable (positiveCoefficients positive_of_coefficients)

variable {s n : ℕ}

def constant (c : ℤ) : Expr s := .table [⟨c, fun _ => 0⟩]

def coordinate (i : Fin s) : Expr s := .table [⟨1, fun j => if j = i then 1 else 0⟩]

def sub (a b : Expr s) : Expr s := .add a (.neg b)

def scale (a : ℤ) (p : Expr s) : Expr s := .mul (constant a) p

@[simp] theorem constant_value {R : Type*} [CommRing R] (x : Fin s → R) (c : ℤ) :
    (constant c : Expr s).value x = (c : R) := by simp [constant, Expr.value, value]

@[simp] theorem coordinate_value {R : Type*} [CommRing R] (x : Fin s → R) (i : Fin s) :
    (coordinate i).value x = x i := by
  simp [coordinate, Expr.value, value]

@[simp] theorem sub_value {R : Type*} [CommRing R] (a b : Expr s) (x : Fin s → R) :
    (sub a b).value x = a.value x-b.value x := by simp [sub, Expr.value, sub_eq_add_neg]

@[simp] theorem scale_value {R : Type*} [CommRing R] (a : ℤ) (p : Expr s) (x : Fin s → R) :
    (scale a p).value x = (a : R)*p.value x := by simp [scale, Expr.value]

end OMA.MDO4.FiveChamberCertificate

namespace OMA.MDO4.CompactChamberCertificate

open scoped BigOperators

open SectionExpression (Expr)

open FiveChamberCertificate (constant constant_value sub sub_value)

variable {s n : ℕ}

private def sumExpr (l : List (Expr s)) : Expr s := l.foldr Expr.add (constant 0)

private theorem sumExpr_value {R : Type*} [CommRing R] (l : List (Expr s)) (x : Fin s → R) :
    (sumExpr l).value x = (l.map (fun f => f.value x)).sum := by
  induction l with
  | nil => simp [sumExpr]
  | cons f l ih =>
    change f.value x + (sumExpr l).value x = _
    simp only [ih, List.map_cons, List.sum_cons]

def weightedSum (coeff generator : Fin n → Expr s) : Expr s :=
  sumExpr (List.ofFn (fun i => Expr.mul (coeff i) (generator i)))

theorem weightedSum_value {R : Type*} [CommRing R] (coeff generator : Fin n → Expr s) (x : Fin s → R) :
    (weightedSum coeff generator).value x = ∑ i, (coeff i).value x * (generator i).value x := by
  simp only [weightedSum, sumExpr_value, List.map_ofFn, Function.comp_def, Expr.value, List.sum_ofFn]

def remainder (factor multiplier : Expr s) (coeff generator : Fin n → Expr s) (anchor : ℤ) : Expr s :=
  sub (.mul multiplier factor) (.add (constant anchor) (weightedSum coeff generator))

theorem remainder_value {R : Type*} [CommRing R] (factor multiplier : Expr s)
    (coeff generator : Fin n → Expr s) (anchor : ℤ) (x : Fin s → R) :
    (remainder factor multiplier coeff generator anchor).value x =
      multiplier.value x * factor.value x -
        ((anchor : R) + ∑ i, (coeff i).value x * (generator i).value x) := by
  simp only [remainder, sub_value, Expr.value, constant_value, weightedSum_value]

theorem factor_pos_of_remainder (factor multiplier : Expr s) (coeff generator : Fin n → Expr s)
    (anchor : ℤ) (x : Fin s → ℝ) (hm : 0 < multiplier.value x)
    (hc : ∀ i, 0 ≤ (coeff i).value x) (hg : ∀ i, 0 ≤ (generator i).value x)
    (ha : 0 ≤ anchor) (hs : 0 < anchor ∨ ∃ i, 0 < (coeff i).value x ∧ 0 < (generator i).value x)
    (hr : 0 ≤ (remainder factor multiplier coeff generator anchor).value x) :
    0 < factor.value x := by
  have hnonneg (i : Fin n) : 0 ≤ (coeff i).value x * (generator i).value x :=
    mul_nonneg (hc i) (hg i)
  have ha' : 0 ≤ (anchor : ℝ) := by exact_mod_cast ha
  have hp : 0 < (anchor : ℝ) + ∑ i, (coeff i).value x * (generator i).value x := by
    rcases hs with hs | ⟨i,hi,hsi⟩
    · exact add_pos_of_pos_of_nonneg (by exact_mod_cast hs) (Finset.sum_nonneg (fun i _ => hnonneg i))
    · exact add_pos_of_nonneg_of_pos ha' (Finset.sum_pos' (fun i _ => hnonneg i)
        ⟨i, Finset.mem_univ i, mul_pos hi hsi⟩)
  rw [remainder_value] at hr
  exact (mul_pos_iff_of_pos_left hm).mp (hp.trans_le (sub_nonneg.mp hr))

theorem factor_pos (degree : Fin s → ℕ) (bits : ℕ) (factor multiplier : Expr s)
    (coeff generator : Fin n → Expr s) (anchor : ℤ)
    (hcheck : SectionExpression.checkNonnegativeAt degree bits
      (remainder factor multiplier coeff generator anchor) = true)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) (hm : 0 < multiplier.value x)
    (hc : ∀ i, 0 ≤ (coeff i).value x) (hg : ∀ i, 0 ≤ (generator i).value x)
    (ha : 0 ≤ anchor) (hs : 0 < anchor ∨ ∃ i, 0 < (coeff i).value x ∧ 0 < (generator i).value x) :
    0 < factor.value x :=
  factor_pos_of_remainder factor multiplier coeff generator anchor x hm hc hg ha hs
    (SectionExpression.nonneg_of_checkNonnegativeAt degree bits _ hcheck x hx)

end OMA.MDO4.CompactChamberCertificate

namespace OMA.MDO4.CompactChamberTable

open SectionExpression (Expr)

open SectionPolynomial (Term value value_nonneg)

open SectionSupportTable (positiveCoefficients positive_of_coefficients)

variable {s n : ℕ}

def constTable (a : ℤ) : List (Term s) := [⟨a, fun _ => 0⟩]

structure Certificate (s n : ℕ) where
  sectionTable : List (Term s)
  multiplier : List (Term s)
  weights : Fin n → List (Term s)
  commonFactors : List (List (Term s))
  anchor : ℤ
  degrees : Fin s → ℕ
  bits : ℕ

private def weightedFactors (weight : List (Term s)) (factors : List (List (Term s))) : Expr s :=
  factors.foldr (fun f rest => .mul (.table f) rest) (.table weight)

private theorem weightedFactors_value (weight : List (Term s)) (factors : List (List (Term s)))
    (x : Fin s → ℝ) : (weightedFactors weight factors).value x =
      (factors.map (value x)).prod * value x weight := by
  induction factors with
  | nil => simp [weightedFactors, Expr.value]
  | cons f factors ih =>
    change value x f * (weightedFactors weight factors).value x = _
    rw [ih, List.map_cons, List.prod_cons, mul_assoc]

private def checkedRemainder (p : Expr s) (g : Fin n → Expr s) (c : Certificate s n) : Bool :=
  SectionExpression.checkNonnegativeAt c.degrees c.bits
    (CompactChamberCertificate.remainder p (.table c.multiplier)
      (fun i => weightedFactors (c.weights i) c.commonFactors) g c.anchor)

def checkExpression (p : Expr s) (g : Fin n → Expr s) (strict : Fin n → Bool) (c : Certificate s n) : Bool :=
  positiveCoefficients c.multiplier &&
    (c.commonFactors.all positiveCoefficients &&
      (decide (∀ i, (c.weights i).all (fun t => decide (0 ≤ t.coefficient)) = true) &&
        (decide (0 ≤ c.anchor) &&
          ((decide (0 < c.anchor) || decide (∃ i, strict i = true ∧ positiveCoefficients (c.weights i) = true)) &&
            checkedRemainder p g c))))

def check (g : Fin n → Expr s) (strict : Fin n → Bool) (c : Certificate s n) : Bool :=
  checkExpression (.table c.sectionTable) g strict c

private theorem value_pos (l : List (Term s)) (h : positiveCoefficients l = true)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 < value x l := by
  simpa only [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] using
    positive_of_coefficients l h x hx

theorem expression_pos (p : Expr s) (g : Fin n → Expr s) (strict : Fin n → Bool) (c : Certificate s n)
    (h : checkExpression p g strict c = true) (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ i, 0 ≤ (g i).value x) (hs : ∀ i, strict i = true → 0 < (g i).value x) :
    0 < p.value x := by
  simp only [checkExpression, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hm, hf, hw, ha, hstrict, hr⟩ := h
  have hp : 0 < (c.commonFactors.map (value x)).prod := by
    apply List.prod_pos
    intro v hv
    obtain ⟨f, hmem, rfl⟩ := List.mem_map.mp hv
    exact value_pos f (List.all_eq_true.mp hf f hmem) x hx
  refine CompactChamberCertificate.factor_pos c.degrees c.bits p
    (.table c.multiplier) (fun i => weightedFactors (c.weights i) c.commonFactors) g c.anchor
    hr x hx (value_pos _ hm x hx) ?_ hg ha ?_
  · intro i
    rw [weightedFactors_value]
    exact mul_nonneg hp.le (value_nonneg x hx _ (by
      simpa only [List.all_eq_true, decide_eq_true_eq] using hw i))
  · rcases hstrict with h | ⟨i, hstrict, hweight⟩
    · exact Or.inl h
    · refine Or.inr ⟨i, ?_, hs i hstrict⟩
      rw [weightedFactors_value]
      exact mul_pos hp (value_pos _ hweight x hx)

theorem section_pos (g : Fin n → Expr s) (strict : Fin n → Bool) (c : Certificate s n)
    (h : check g strict c = true) (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ i, 0 ≤ (g i).value x) (hs : ∀ i, strict i = true → 0 < (g i).value x) :
    0 < value x c.sectionTable :=
  expression_pos (.table c.sectionTable) g strict c h x hx hg hs

end OMA.MDO4.CompactChamberTable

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

open FiveChamberCertificate (constant coordinate scale sub)

open BlockGapCoordinates (ordinaryCost expectation exceptional)

open SpectralOrbit (Unitary4)

open SectionPolynomial (Term value)

open SectionFactorBudget (PositiveOnBudget)

open SectionEmbedding (restrict_budget liftTable)

open ContactOrbitData (axis)

open BudgetSymmetry (stabilizerUnitary)

variable {s m : ℕ}

def differenceSquare (i j : Fin s) (a b : ℤ) : Expr s :=
  let d := sub (scale a (coordinate i)) (scale b (coordinate j))
  .mul d d

theorem differenceSquare_nonneg (x : Fin s → ℝ) (i j : Fin s) (a b : ℤ) :
    0 ≤ (differenceSquare i j a b).value x := by
  simp only [differenceSquare, Expr.value]
  exact mul_self_nonneg _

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

@[simp] theorem singletonTotal_zero {R : Type*} [CommRing R] (b c : R) :
    singletonTotal 0 b c = b := rfl

@[simp] theorem singletonTotal_one {R : Type*} [CommRing R] (b c : R) :
    singletonTotal 1 b c = c := rfl

@[simp] theorem singletonTotal_two {R : Type*} [CommRing R] (b c : R) :
    singletonTotal 2 b c = b+c := rfl

def spectralDff {R : Type*} [CommRing R] (a d e : R) : R :=
  1+a+(1+a+a^2)*(d+e)+(1+a-2*a^2)*d*e

private theorem spectralDff_pos (U : Unitary4) {a d e : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : a*cost U 0+d*cost U 9+e*cost U 10 < limit U) : 0 < spectralDff a d e := by
  have hf := ThreeAxisPositivity.mixedFactor_pos U 6 a d e ha hd he h
  change 0 < (a*a+a+1)*(d+e)+a+1-(2*a*a-a-1)*d*e at hf
  unfold spectralDff
  nlinarith only [hf]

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

def cleared {R : Type*} [CommRing R] (spectral : Bool) (a d e n k V W : R) : R :=
  let mid := if spectral then 1+a+a^2 else 1
  let low := if spectral then 1+a-2*a^2 else 1-a
  k*(1+a)*W^2+mid*((k-n)*d+k*e)*V*W+(k-n)*low*d*e*V^2

def fractional {R : Type*} [CommRing R] (spectral : Bool) (a s d e n k : R) : R :=
  let V := k*s+n*d
  let W := V-n*a*s*d
  cleared spectral a d e n k V W

theorem fractional_nonneg (U : Unitary4) (g : Fin 3) (spectral : Bool)
    {a b c d e n k : ℝ} (hn : 0 < n) (hnk : n < k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : a*cost U 0+b*cost U 3+c*cost U 4+d*cost U 9+e*cost U 10 < limit U) :
    0 ≤ fractional spectral a (singletonTotal g b c) d e n k := by
  let s := singletonTotal g b c
  let V := k*s+n*d
  let W := V-n*a*s*d
  let θ := n/k
  have hk : 0 < k := hn.trans hnk
  have hs : 0 ≤ s := singletonTotal_nonneg g hb hc
  have hV₀ : 0 ≤ V := add_nonneg (mul_nonneg hk.le hs) (mul_nonneg hn.le hd)
  rcases hV₀.eq_or_lt with hV | hV
  · have h0 : k*s+n*d = 0 := hV.symm
    have hks : k*s=0 := by linarith only [h0,mul_nonneg hk.le hs,mul_nonneg hn.le hd]
    have hnd : n*d=0 := by linarith only [h0,mul_nonneg hk.le hs,mul_nonneg hn.le hd]
    have hs0 := (mul_eq_zero.mp hks).resolve_left hk.ne'
    have hd0 := (mul_eq_zero.mp hnd).resolve_left hn.ne'
    change 0 ≤ fractional spectral a s d e n k
    simp [fractional, cleared, hs0, hd0]
  have hθ : 0 < θ := div_pos hn hk
  have hθ1 : θ < 1 := (div_lt_one hk).2 hnk
  have hv : s+θ*d = V/k := by dsimp only [θ,V]; field_simp [hk.ne']
  have hv' : 0 < s+θ*d := hv.symm ▸ div_pos hV hk
  obtain ⟨Y,hY,hroot,hcost⟩ := collapsed U g hb hc h
  obtain ⟨hu,hproject⟩ := reserve U ha hs hd he hY hθ.le hθ1.le hv' hroot hcost
  let u := 1-a*(s*(θ*d)/(s+θ*d))
  let D := ((1-θ)*d)/u
  let E := e/u
  have hu' : 0 < u := hu
  have hD : 0 ≤ D := div_nonneg (mul_nonneg (sub_nonneg.mpr hθ1.le) hd) hu.le
  have hE : 0 ≤ E := div_nonneg he hu.le
  have hW : W = u*V := by
    dsimp only [W,u,θ]
    rw [show s+n/k*d = V/k from hv]
    field_simp [hk.ne',hV.ne']
  have hW' : 0 < W := hW.symm ▸ mul_pos hu' hV
  have hp : 0 < if spectral then spectralDff a D E else FiveChamberCosts.crossed a D E := by
    cases spectral
    · exact FiveChamberCosts.dff_pos U ha hD hE hproject
    · exact spectralDff_pos U ha hD hE hproject
  have hid : fractional spectral a s d e n k =
      k*W^2*(if spectral then spectralDff a D E else FiveChamberCosts.crossed a D E) := by
    change cleared spectral a d e n k V W = _
    rw [hW]
    cases spectral <;>
      simp only [cleared, spectralDff, FiveChamberCosts.crossed, Bool.false_eq_true,
        if_false, if_true, D,E,θ]
    all_goals field_simp [hu'.ne',hk.ne']
    all_goals ring
  rw [hid]
  exact (mul_pos (mul_pos hk (sq_pos_of_pos hW')) hp).le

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

theorem decrease_budget (U : Unitary4) (axes : Fin s ↪ Fin 13) (i : Fin s) (x : Fin s → ℝ)
    (hx : ∀ j, 0 ≤ x j) {v : ℝ} (hv : 0 ≤ v) (hle : v ≤ x i)
    (hc : (∑ j, x j * ordinaryCost (weight U) (axes j)) < -expectation (weight U) exceptional) :
    (∀ j, 0 ≤ Function.update x i v j) ∧
    (∑ j, Function.update x i v j * ordinaryCost (weight U) (axes j)) <
      -expectation (weight U) exceptional := by
  constructor
  · intro j
    by_cases h : j = i
    · subst j
      simpa [Function.update] using hv
    · simpa only [Function.update_of_ne h] using hx j
  · have h (j : Fin s) : Function.update x i v j ≤ x j := by
      by_cases h : j = i
      · subst j
        simpa [Function.update] using hle
      · rw [Function.update_of_ne h]
    exact (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (h j) (ordinaryCost_nonneg U _)).trans_lt hc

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

namespace OMA.MDO4.CompactFiveThreshold

open SectionExpression (Expr)

open SectionPolynomial (Term value)

open SectionFactorization (exponentBound)

open CompactChamberTable (Certificate checkExpression expression_pos)

open FiveChamberUnitInterval (bounded bounded_value translated translated_value)

variable {s n : ℕ}

def checkBounded (i : Fin s) (g : Fin n → List (Term s)) (strict : Fin n → Bool) (c : Certificate s n) : Bool :=
  checkExpression (bounded i c.sectionTable) (fun j => bounded i (g j)) strict c

def checkTranslated (i : Fin s) (g : Fin n → List (Term s)) (strict : Fin n → Bool) (c : Certificate s n) : Bool :=
  checkExpression (translated i (.table c.sectionTable)) (fun j => translated i (.table (g j))) strict c

theorem bounded_pos (i : Fin s) (g : Fin n → List (Term s)) (strict : Fin n → Bool) (c : Certificate s n)
    (h : checkBounded i g strict c = true) (x : Fin s → ℝ) (hx : ∀ j, 0 ≤ x j) (hi : x i < 1)
    (hg : ∀ j, 0 ≤ value x (g j)) (hs : ∀ j, strict j = true → 0 < value x (g j)) :
    0 < value x c.sectionTable := by
  have hden : 0 < 1-x i := sub_pos.mpr hi
  let y := Function.update x i (x i/(1-x i))
  have hy (j : Fin s) : 0 ≤ y j := by
    by_cases hji : j = i
    · subst j
      simpa only [y, Function.update_self] using div_nonneg (hx i) hden.le
    · simpa only [y, Function.update_of_ne hji] using hx j
  have hv : 0 < 1+y i := add_pos_of_pos_of_nonneg zero_lt_one (hy i)
  have hback : Function.update y i (y i/(1+y i)) = x := by
    funext j
    by_cases hji : j = i
    · subst j
      simp only [y, Function.update_self]
      have hsum : 1+x i/(1-x i) = 1/(1-x i) := by
        field_simp [hden.ne']
        ring
      rw [hsum]
      field_simp [hden.ne']
    · simp [y, Function.update_of_ne hji]
  have hval (l : List (Term s)) : (bounded i l).value y =
      (1+y i)^(exponentBound i l) * value x l := by
    rw [bounded_value i l y hv, hback]
  have hp := expression_pos (bounded i c.sectionTable) (fun j => bounded i (g j)) strict c h y hy
    (fun j => by rw [hval]; exact mul_nonneg (pow_pos hv _).le (hg j))
    (fun j hj => by rw [hval]; exact mul_pos (pow_pos hv _) (hs j hj))
  rw [hval] at hp
  exact (mul_pos_iff_of_pos_left (pow_pos hv _)).mp hp

theorem translated_pos (i : Fin s) (g : Fin n → List (Term s)) (strict : Fin n → Bool) (c : Certificate s n)
    (h : checkTranslated i g strict c = true) (x : Fin s → ℝ) (hx : ∀ j, 0 ≤ x j) (hi : 1 ≤ x i)
    (hg : ∀ j, 0 ≤ value x (g j)) (hs : ∀ j, strict j = true → 0 < value x (g j)) :
    0 < value x c.sectionTable := by
  let y := Function.update x i (x i-1)
  have hy (j : Fin s) : 0 ≤ y j := by
    by_cases hji : j = i
    · subst j
      simpa only [y, Function.update_self] using sub_nonneg.mpr hi
    · simpa only [y, Function.update_of_ne hji] using hx j
  have hp := expression_pos (translated i (.table c.sectionTable)) (fun j => translated i (.table (g j)))
    strict c h y hy (fun j => (translated_value i (.table (g j)) x).symm ▸ hg j)
    (fun j hj => (translated_value i (.table (g j)) x).symm ▸ hs j hj)
  simpa only [y, translated_value, Expr.value] using hp

end OMA.MDO4.CompactFiveThreshold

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

private def principalTwoPairs (a c d : R) : R :=
  (a^2+a+1)*(c+d)+1+a+(1+a-2*a^2)*c*d

private def twoSingletonsPair (b c d : R) : R := (1+b)*(1+c)+d-b*c*d

private def shiftedSingletons (a b c d : R) : R :=
  let T := twoSingletonsPair b c d
  ((1+b)*(1+c)+d)*twoSingletonsPair b (c+a) d +
    a*(c*T+d*(c*(b-c)+b+1+d*(1+(b-1)*c))+a*d*T)

private def singletonTwoPairs (a b c d : R) : R :=
  let u := 1+a-a*c
  let T := (a^2+a+1)*c+a+1
  let L := a*(a-1)*c*(c-1)+2*c+a^2+2*a+2
  (1+c)*principalTwoPairs a c d + b*((1+c)*u+T+d*L) + b^2*(1+d)*u

end Formulas

private theorem principalSingletonPair_pos (U : Unitary4) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a*cost U 0+b*cost U 3+c*cost U 9 < threshold U) : 0 < principalSingletonPair a b c := by
  have hp := FiveChamberCosts.dcf_nonneg U ha hb hc h
  change 0 ≤ b+c-a*b*c at hp
  unfold principalSingletonPair
  nlinarith only [hp, ha, mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg (sq_nonneg a) hc]

private theorem principalTwoPairs_pos (U : Unitary4) {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a*cost U 0+c*cost U 9+d*cost U 10 < threshold U) : 0 < principalTwoPairs a c d := by
  have hp := ThreeAxisPositivity.dff_factor_pos ha hc hd (FiveChamberCosts.dff_pos U ha hc hd h)
  unfold principalTwoPairs
  nlinarith only [hp]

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

private theorem singletonTwoPairs_pos {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hB : 0 < principalSingletonPair a b c)
    (hC : 0 < principalTwoPairs a c d) : 0 < singletonTwoPairs a b c d := by
  let T := (a^2+a+1)*c+a+1
  have hT : 0 < T := by dsimp only [T]; positivity
  have h : T*singletonTwoPairs a b c d =
      principalSingletonPair a b c*((1+c)*principalTwoPairs a c d+b*T*(1+d)) +
        b*a^2*c*d*(a*c-a-c-1)^2 := by
    simp only [T, singletonTwoPairs, principalSingletonPair, principalTwoPairs]
    ring
  have hp : 0 < T*singletonTwoPairs a b c d := by rw [h]; positivity
  exact (mul_pos_iff_of_pos_left hT).1 hp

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

private theorem signed28 (U : Unitary4) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i*cost U (axes 9 i)) < threshold U) :
    0 < signedFactor 9 (x 0) (x 1) (x 2) (x 3) := by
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
  change a*cost U (axes 9 0)+b*cost U (axes 9 1)+c*cost U (axes 9 2)+d*cost U (axes 9 3) < threshold U at hcost
  change 0 < signedFactor 9 a b c d
  change a*cost U 0+b*cost U 3+c*cost U 9+d*cost U 10 < threshold U at hcost
  exact singletonTwoPairs_pos ha hb hc hd
    (principalSingletonPair_pos U ha hb hc (by linarith only [hcost, mul_nonneg hd (hm 10)]))
    (principalTwoPairs_pos U ha hc hd (by linarith only [hcost, mul_nonneg hb (hm 3)]))

theorem factored28 (U : Unitary4) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i*cost U (axes 9 i)) < threshold U) :
    0 < factoredPolynomial 9 (x 0) (x 1) (x 2) (x 3) :=
  mul_pos (FourAxisFactors.positiveFactor_pos 9 (hx 0) (hx 1) (hx 2) (hx 3))
    (signed28 U x hx hcost)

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

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem rowValue28 (x : Fin 4 → ℝ) : value x (FourSectionData.terms 28) =
    factoredPolynomial 9 (x 0) (x 1) (x 2) (x 3) := by
  simp [OMA.MDO4.FourAxisFactors.factoredPolynomial, OMA.MDO4.FourAxisFactors.positiveFactor, OMA.MDO4.FourAxisFactors.signedFactor, OMA.MDO4.FourAxisFactors.threePrincipalsSingleton, OMA.MDO4.FourAxisFactors.twoPrincipalsTwoPairs, OMA.MDO4.FourAxisFactors.shiftedSingletons, OMA.MDO4.FourAxisFactors.singletonTwoPairs, OMA.MDO4.FourAxisFactors.principalTriple, OMA.MDO4.FourAxisFactors.principalSingletonPair, OMA.MDO4.FourAxisFactors.principalTwoPairs, OMA.MDO4.FourAxisFactors.twoSingletonsPair]
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_four, powers_at_literal]
  ring

theorem row28 : PositiveOnBudget (FourSectionData.axes 28) (FourSectionData.terms 28) := by
  intro U x hx hc
  have hAxes : FourSectionData.axes 28 = axes 9 := by
    apply Function.Embedding.ext
    decide +kernel
  rw [hAxes] at hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, rowValue28]
  exact factored28 U x hx hc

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
    principalSingletonPair, principalTwoPairs, twoSingletonsPair]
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
private theorem tripleValue13 (x : Fin 3 → ℝ) : value x (TripleSectionData.terms 13) = (1+(x 1))*(1+(x 2))*principalTwoPairs (x 0) (x 1) (x 2) := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_three, powers_at_three,
    principalSingletonPair, principalTwoPairs, twoSingletonsPair]
  ring

theorem triple13 : PositiveOnBudget (TripleSectionData.axes 13) (TripleSectionData.terms 13) := by
  intro U x hx hcost
  let a := x 0
  let b := x 1
  let c := x 2
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have hc : 0 ≤ c := hx 2
  rw [Fin.sum_univ_three] at hcost
  change a*cost U 0+b*cost U 9+c*cost U 10 < threshold U at hcost
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, tripleValue13]
  change 0 < (1+b)*(1+c)*principalTwoPairs a b c
  have h := principalTwoPairs_pos U ha hb hc hcost
  positivity

end OMA.MDO4.SparseSpecialFour

namespace OMA.MDO4.CompactFiveFractional

open scoped BigOperators Matrix

open SectionPolynomial (Term value polynomial)

open SectionExpression (Expr)

open FiveChamberCertificate (constant constant_value)

open CompactChamberTable (Certificate)

open FiveChamberGenerators

open FiveChamberCoordinates

open FiveChamberUnitInterval

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost expectation exceptional)

open FiveSectionData (axes terms)

open SectionEmbedding (liftTable)

open SectionFactorBudget (PositiveOnBudget)

private def divisor6 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨2, ![0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 2]⟩,
    ⟨2, ![0, 0, 1, 0]⟩,
    ⟨2, ![0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0]⟩,
    ⟨2, ![0, 1, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 1]⟩,
    ⟨4, ![0, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 1, 1]⟩,
    ⟨-1, ![0, 1, 1, 2]⟩,
    ⟨2, ![0, 1, 2, 0]⟩,
    ⟨-1, ![0, 1, 2, 1]⟩,
    ⟨1, ![0, 2, 0, 0]⟩,
    ⟨2, ![0, 2, 1, 0]⟩,
    ⟨-1, ![0, 2, 1, 1]⟩,
    ⟨1, ![0, 2, 2, 0]⟩,
    ⟨-1, ![0, 2, 2, 1]⟩,
    ⟨1, ![1, 0, 0, 0]⟩,
    ⟨2, ![1, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 2]⟩,
    ⟨2, ![1, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 1, 1]⟩,
    ⟨-1, ![1, 0, 1, 2]⟩,
    ⟨1, ![1, 0, 2, 0]⟩,
    ⟨-1, ![1, 0, 2, 1]⟩,
    ⟨2, ![1, 1, 0, 0]⟩,
    ⟨1, ![1, 1, 0, 1]⟩,
    ⟨-1, ![1, 1, 0, 2]⟩,
    ⟨3, ![1, 1, 1, 0]⟩,
    ⟨1, ![1, 1, 1, 2]⟩,
    ⟨1, ![1, 1, 2, 0]⟩,
    ⟨-1, ![1, 1, 2, 1]⟩,
    ⟨1, ![1, 2, 0, 0]⟩,
    ⟨-1, ![1, 2, 0, 1]⟩,
    ⟨1, ![1, 2, 1, 0]⟩,
    ⟨-1, ![1, 2, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 0, 2]⟩,
    ⟨1, ![2, 0, 1, 1]⟩,
    ⟨1, ![2, 1, 0, 1]⟩,
    ⟨1, ![2, 1, 1, 1]⟩,
    ⟨-1, ![2, 1, 1, 2]⟩]

private def quotient6 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0]⟩]

private theorem divisor6_pos : PositiveOnBudget (FourSectionData.axes 14) divisor6 :=
  SectionFactorBudget.positive_factor _ (FourSectionData.terms 14) _ quotient6
    (fun U => SparseSpecialFour.row14 U) (by decide +kernel) (by decide +kernel)

private def divisor86 : List (Term 3) := [⟨1, ![0, 0, 0]⟩,
    ⟨1, ![0, 0, 1]⟩,
    ⟨1, ![0, 1, 0]⟩,
    ⟨1, ![0, 1, 1]⟩,
    ⟨1, ![1, 0, 0]⟩,
    ⟨1, ![1, 0, 1]⟩,
    ⟨1, ![1, 1, 0]⟩,
    ⟨1, ![1, 1, 1]⟩,
    ⟨1, ![2, 0, 1]⟩,
    ⟨1, ![2, 1, 0]⟩,
    ⟨-2, ![2, 1, 1]⟩]

private def quotient86 : List (Term 3) := [⟨1, ![0, 0, 0]⟩,
    ⟨1, ![0, 0, 1]⟩,
    ⟨1, ![0, 1, 0]⟩,
    ⟨1, ![0, 1, 1]⟩]

private theorem divisor86_pos : PositiveOnBudget (TripleSectionData.axes 13) divisor86 :=
  SectionFactorBudget.positive_factor _ (TripleSectionData.terms 13) _ quotient86
    (fun U => SparseSpecialFour.triple13 U) (by decide +kernel) (by decide +kernel)

private def divisor87 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨2, ![0, 0, 1, 0]⟩,
    ⟨2, ![0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0]⟩,
    ⟨1, ![0, 0, 2, 1]⟩,
    ⟨2, ![0, 1, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 1]⟩,
    ⟨2, ![0, 1, 1, 0]⟩,
    ⟨2, ![0, 1, 1, 1]⟩,
    ⟨1, ![0, 2, 0, 0]⟩,
    ⟨1, ![0, 2, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 1]⟩,
    ⟨2, ![1, 0, 1, 0]⟩,
    ⟨2, ![1, 0, 1, 1]⟩,
    ⟨1, ![1, 0, 2, 0]⟩,
    ⟨1, ![1, 0, 2, 1]⟩,
    ⟨2, ![1, 1, 0, 0]⟩,
    ⟨2, ![1, 1, 0, 1]⟩,
    ⟨1, ![1, 1, 1, 0]⟩,
    ⟨1, ![1, 1, 1, 1]⟩,
    ⟨-1, ![1, 1, 2, 0]⟩,
    ⟨-1, ![1, 1, 2, 1]⟩,
    ⟨1, ![1, 2, 0, 0]⟩,
    ⟨1, ![1, 2, 0, 1]⟩,
    ⟨-1, ![1, 2, 1, 0]⟩,
    ⟨-1, ![1, 2, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 1, 0]⟩,
    ⟨-1, ![2, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 2, 0]⟩,
    ⟨-2, ![2, 0, 2, 1]⟩,
    ⟨1, ![2, 1, 0, 1]⟩,
    ⟨1, ![2, 1, 1, 0]⟩,
    ⟨-1, ![2, 1, 1, 1]⟩,
    ⟨1, ![2, 1, 2, 1]⟩]

private def quotient87 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨1, ![0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 1]⟩]

private theorem divisor87_pos : PositiveOnBudget (FourSectionData.axes 28) divisor87 :=
  SectionFactorBudget.positive_factor _ (FourSectionData.terms 28) _ quotient87
    (fun U => SparseSpecialFour.row28 U) (by decide +kernel) (by decide +kernel)

private def divisor88 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨2, ![0, 0, 1, 0]⟩,
    ⟨2, ![0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0]⟩,
    ⟨1, ![0, 0, 2, 1]⟩,
    ⟨2, ![0, 1, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 1]⟩,
    ⟨2, ![0, 1, 1, 0]⟩,
    ⟨2, ![0, 1, 1, 1]⟩,
    ⟨1, ![0, 2, 0, 0]⟩,
    ⟨1, ![0, 2, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 1]⟩,
    ⟨2, ![1, 0, 1, 0]⟩,
    ⟨2, ![1, 0, 1, 1]⟩,
    ⟨1, ![1, 0, 2, 0]⟩,
    ⟨1, ![1, 0, 2, 1]⟩,
    ⟨2, ![1, 1, 0, 0]⟩,
    ⟨2, ![1, 1, 0, 1]⟩,
    ⟨1, ![1, 1, 1, 0]⟩,
    ⟨1, ![1, 1, 1, 1]⟩,
    ⟨-1, ![1, 1, 2, 0]⟩,
    ⟨-1, ![1, 1, 2, 1]⟩,
    ⟨1, ![1, 2, 0, 0]⟩,
    ⟨1, ![1, 2, 0, 1]⟩,
    ⟨-1, ![1, 2, 1, 0]⟩,
    ⟨-1, ![1, 2, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 1, 0]⟩,
    ⟨-1, ![2, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 2, 0]⟩,
    ⟨-2, ![2, 0, 2, 1]⟩,
    ⟨1, ![2, 1, 0, 1]⟩,
    ⟨1, ![2, 1, 1, 0]⟩,
    ⟨-1, ![2, 1, 1, 1]⟩,
    ⟨1, ![2, 1, 2, 1]⟩]

private def quotient88 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨1, ![0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 1]⟩]

private theorem divisor88_pos : PositiveOnBudget (FourSectionData.axes 28) divisor88 :=
  SectionFactorBudget.positive_factor _ (FourSectionData.terms 28) _ quotient88
    (fun U => SparseSpecialFour.row28 U) (by decide +kernel) (by decide +kernel)

private theorem powers_at_literal (a b c d e : ℕ) :
    let p : Fin 5 → ℕ :=
      Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons e (Fin.elim0 : Fin 0 → ℕ)))))
    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d ∧ p 4 = e := ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem axes_row : ∀ i : Fin 5, axes 37 i = (![0,3,4,9,10] : Fin 5 → Fin 13) i := by
  decide +kernel

private theorem scalar_budget (U : Unitary4) (x : Fin 5 → ℝ)
    (h : (∑ i, x i*ordinaryCost (weight U) (axes 37 i)) < -expectation (weight U) exceptional) :
    x 0*ordinaryCost (weight U) 0+x 1*ordinaryCost (weight U) 3+
      x 2*ordinaryCost (weight U) 4+x 3*ordinaryCost (weight U) 9+
      x 4*ordinaryCost (weight U) 10 < -expectation (weight U) exceptional := by
  simp only [Fin.sum_univ_five, axes_row] at h
  exact h

private def table2 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 0]⟩,
    ⟨-1, ![0, 1, 1, 1, 0]⟩]

private def costMap37_2 : Fin 3 ↪ Fin 5 := ⟨![3, 1, 2], by decide +kernel⟩

private def generator2 : Expr 5 := crossed costMap37_2

private theorem generator2_value (x : Fin 5 → ℝ) :
    value x table2 = generator2.value x :=
  SectionExpression.value_eq_of_check 1 (.table table2) generator2 (by decide +kernel) x

private def table6 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨2, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨2, ![0, 0, 1, 0, 0]⟩,
    ⟨2, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 0, 2, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 1, 0]⟩,
    ⟨4, ![0, 1, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 1, 0]⟩,
    ⟨-1, ![0, 1, 1, 2, 0]⟩,
    ⟨2, ![0, 1, 2, 0, 0]⟩,
    ⟨-1, ![0, 1, 2, 1, 0]⟩,
    ⟨1, ![0, 2, 0, 0, 0]⟩,
    ⟨2, ![0, 2, 1, 0, 0]⟩,
    ⟨-1, ![0, 2, 1, 1, 0]⟩,
    ⟨1, ![0, 2, 2, 0, 0]⟩,
    ⟨-1, ![0, 2, 2, 1, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨2, ![1, 0, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 0, 2, 0]⟩,
    ⟨2, ![1, 0, 1, 0, 0]⟩,
    ⟨1, ![1, 0, 1, 1, 0]⟩,
    ⟨-1, ![1, 0, 1, 2, 0]⟩,
    ⟨1, ![1, 0, 2, 0, 0]⟩,
    ⟨-1, ![1, 0, 2, 1, 0]⟩,
    ⟨2, ![1, 1, 0, 0, 0]⟩,
    ⟨1, ![1, 1, 0, 1, 0]⟩,
    ⟨-1, ![1, 1, 0, 2, 0]⟩,
    ⟨3, ![1, 1, 1, 0, 0]⟩,
    ⟨1, ![1, 1, 1, 2, 0]⟩,
    ⟨1, ![1, 1, 2, 0, 0]⟩,
    ⟨-1, ![1, 1, 2, 1, 0]⟩,
    ⟨1, ![1, 2, 0, 0, 0]⟩,
    ⟨-1, ![1, 2, 0, 1, 0]⟩,
    ⟨1, ![1, 2, 1, 0, 0]⟩,
    ⟨-1, ![1, 2, 1, 1, 0]⟩,
    ⟨1, ![2, 0, 0, 1, 0]⟩,
    ⟨1, ![2, 0, 0, 2, 0]⟩,
    ⟨1, ![2, 0, 1, 1, 0]⟩,
    ⟨1, ![2, 1, 0, 1, 0]⟩,
    ⟨1, ![2, 1, 1, 1, 0]⟩,
    ⟨-1, ![2, 1, 1, 2, 0]⟩]

private def faceMap37_6 : Fin 4 → Fin 5 := ![0, 1, 2, 3]

private def generator6 : Expr 5 := .table (liftTable faceMap37_6 divisor6)

private theorem generator6_value (x : Fin 5 → ℝ) :
    value x table6 = generator6.value x :=
  SectionExpression.value_eq_of_check 2 (.table table6) generator6 (by decide +kernel) x

private def table7 : List (Term 5) := [⟨1, ![0, 2, 0, 0, 0]⟩,
    ⟨-2, ![1, 1, 0, 0, 0]⟩,
    ⟨1, ![2, 0, 0, 0, 0]⟩]

private def generator7 : Expr 5 := differenceSquare 0 1 (1) (1)

private theorem generator7_value (x : Fin 5 → ℝ) :
    value x table7 = generator7.value x :=
  SectionExpression.value_eq_of_check 2 (.table table7) generator7 (by decide +kernel) x

private def table8 : List (Term 5) := [⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨-2, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 0, 2, 0, 0]⟩]

private def generator8 : Expr 5 := differenceSquare 2 3 (1) (1)

private theorem generator8_value (x : Fin 5 → ℝ) :
    value x table8 = generator8.value x :=
  SectionExpression.value_eq_of_check 2 (.table table8) generator8 (by decide +kernel) x

private def table9 : List (Term 5) := [⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨-1, ![1, 1, 0, 1, 0]⟩]

private def costMap37_9 : Fin 3 ↪ Fin 5 := ⟨![0, 1, 3], by decide +kernel⟩

private def generator9 : Expr 5 := dcf costMap37_9

private theorem generator9_value (x : Fin 5 → ℝ) :
    value x table9 = generator9.value x :=
  SectionExpression.value_eq_of_check 1 (.table table9) generator9 (by decide +kernel) x

private def table10 : List (Term 5) := [⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨-1, ![1, 0, 1, 1, 0]⟩]

private def costMap37_10 : Fin 3 ↪ Fin 5 := ⟨![0, 2, 3], by decide +kernel⟩

private def generator10 : Expr 5 := dcf costMap37_10

private theorem generator10_value (x : Fin 5 → ℝ) :
    value x table10 = generator10.value x :=
  SectionExpression.value_eq_of_check 1 (.table table10) generator10 (by decide +kernel) x

private def table15 : List (Term 5) := [⟨1, ![0, 0, 2, 0, 0]⟩,
    ⟨-2, ![1, 0, 1, 0, 0]⟩,
    ⟨1, ![2, 0, 0, 0, 0]⟩]

private def generator15 : Expr 5 := differenceSquare 0 2 (1) (1)

private theorem generator15_value (x : Fin 5 → ℝ) :
    value x table15 = generator15.value x :=
  SectionExpression.value_eq_of_check 2 (.table table15) generator15 (by decide +kernel) x

private def table17 : List (Term 5) := [⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨-2, ![0, 1, 0, 1, 0]⟩,
    ⟨1, ![0, 2, 0, 0, 0]⟩]

private def generator17 : Expr 5 := differenceSquare 1 3 (1) (1)

private theorem generator17_value (x : Fin 5 → ℝ) :
    value x table17 = generator17.value x :=
  SectionExpression.value_eq_of_check 2 (.table table17) generator17 (by decide +kernel) x

private def table82 : List (Term 5) := [⟨1, ![0, 0, 2, 0, 0]⟩,
    ⟨-2, ![0, 1, 1, 0, 0]⟩,
    ⟨1, ![0, 2, 0, 0, 0]⟩]

private def generator82 : Expr 5 := differenceSquare 1 2 (1) (1)

private theorem generator82_value (x : Fin 5 → ℝ) :
    value x table82 = generator82.value x :=
  SectionExpression.value_eq_of_check 2 (.table table82) generator82 (by decide +kernel) x

private def table83 : List (Term 5) := [⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨-1, ![1, 0, 1, 1, 0]⟩,
    ⟨-1, ![1, 1, 0, 1, 0]⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem scalar83_value (x : Fin 5 → ℝ) :
    value x table83 = FiveChamberCosts.joint (x 0) (FiveFractionalBudget.singletonTotal 2 (x 1) (x 2)) (x 3) := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal, FiveChamberCosts.crossed,
    FiveChamberCosts.joint, FiveFractionalBudget.fractional,
    FiveFractionalBudget.cleared, Matrix.cons_val_zero', Matrix.cons_val_succ']
  ring

private def table84 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 0]⟩,
    ⟨-1, ![0, 1, 1, 1, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 1, 0, 0, 0]⟩,
    ⟨-1, ![1, 1, 0, 1, 0]⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem scalar84_value (x : Fin 5 → ℝ) :
    value x table84 = FiveChamberCosts.crossed (x 3) (x 1) (x 2+x 0) := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal, FiveChamberCosts.crossed,
    FiveChamberCosts.joint, FiveFractionalBudget.fractional,
    FiveFractionalBudget.cleared, Matrix.cons_val_zero', Matrix.cons_val_succ']
  ring

private def generator84 : Expr 5 := .table table84

private def table85 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 0]⟩,
    ⟨-1, ![0, 1, 1, 1, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 1, 0, 0]⟩,
    ⟨-1, ![1, 0, 1, 1, 0]⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem scalar85_value (x : Fin 5 → ℝ) :
    value x table85 = FiveChamberCosts.crossed (x 3) (x 2) (x 1+x 0) := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal, FiveChamberCosts.crossed,
    FiveChamberCosts.joint, FiveFractionalBudget.fractional,
    FiveFractionalBudget.cleared, Matrix.cons_val_zero', Matrix.cons_val_succ']
  ring

private def generator85 : Expr 5 := .table table85

private def table86 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 0, 1, 0]⟩,
    ⟨-2, ![2, 0, 0, 1, 1]⟩]

private def faceMap37_86 : Fin 3 → Fin 5 := ![0, 3, 4]

private def generator86 : Expr 5 := .table (liftTable faceMap37_86 divisor86)

private theorem generator86_value (x : Fin 5 → ℝ) :
    value x table86 = generator86.value x :=
  SectionExpression.value_eq_of_check 2 (.table table86) generator86 (by decide +kernel) x

private def table87 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨2, ![0, 0, 0, 1, 0]⟩,
    ⟨2, ![0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨1, ![0, 0, 0, 2, 1]⟩,
    ⟨2, ![0, 1, 0, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 0, 1]⟩,
    ⟨2, ![0, 1, 0, 1, 0]⟩,
    ⟨2, ![0, 1, 0, 1, 1]⟩,
    ⟨1, ![0, 2, 0, 0, 0]⟩,
    ⟨1, ![0, 2, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 1]⟩,
    ⟨2, ![1, 0, 0, 1, 0]⟩,
    ⟨2, ![1, 0, 0, 1, 1]⟩,
    ⟨1, ![1, 0, 0, 2, 0]⟩,
    ⟨1, ![1, 0, 0, 2, 1]⟩,
    ⟨2, ![1, 1, 0, 0, 0]⟩,
    ⟨2, ![1, 1, 0, 0, 1]⟩,
    ⟨1, ![1, 1, 0, 1, 0]⟩,
    ⟨1, ![1, 1, 0, 1, 1]⟩,
    ⟨-1, ![1, 1, 0, 2, 0]⟩,
    ⟨-1, ![1, 1, 0, 2, 1]⟩,
    ⟨1, ![1, 2, 0, 0, 0]⟩,
    ⟨1, ![1, 2, 0, 0, 1]⟩,
    ⟨-1, ![1, 2, 0, 1, 0]⟩,
    ⟨-1, ![1, 2, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 0, 1, 0]⟩,
    ⟨-1, ![2, 0, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 2, 0]⟩,
    ⟨-2, ![2, 0, 0, 2, 1]⟩,
    ⟨1, ![2, 1, 0, 0, 1]⟩,
    ⟨1, ![2, 1, 0, 1, 0]⟩,
    ⟨-1, ![2, 1, 0, 1, 1]⟩,
    ⟨1, ![2, 1, 0, 2, 1]⟩]

private def faceMap37_87 : Fin 4 → Fin 5 := ![0, 1, 3, 4]

private def generator87 : Expr 5 := .table (liftTable faceMap37_87 divisor87)

private theorem generator87_value (x : Fin 5 → ℝ) :
    value x table87 = generator87.value x :=
  SectionExpression.value_eq_of_check 2 (.table table87) generator87 (by decide +kernel) x

private def table88 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨2, ![0, 0, 0, 1, 0]⟩,
    ⟨2, ![0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨1, ![0, 0, 0, 2, 1]⟩,
    ⟨2, ![0, 0, 1, 0, 0]⟩,
    ⟨2, ![0, 0, 1, 0, 1]⟩,
    ⟨2, ![0, 0, 1, 1, 0]⟩,
    ⟨2, ![0, 0, 1, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0, 0]⟩,
    ⟨1, ![0, 0, 2, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 1]⟩,
    ⟨2, ![1, 0, 0, 1, 0]⟩,
    ⟨2, ![1, 0, 0, 1, 1]⟩,
    ⟨1, ![1, 0, 0, 2, 0]⟩,
    ⟨1, ![1, 0, 0, 2, 1]⟩,
    ⟨2, ![1, 0, 1, 0, 0]⟩,
    ⟨2, ![1, 0, 1, 0, 1]⟩,
    ⟨1, ![1, 0, 1, 1, 0]⟩,
    ⟨1, ![1, 0, 1, 1, 1]⟩,
    ⟨-1, ![1, 0, 1, 2, 0]⟩,
    ⟨-1, ![1, 0, 1, 2, 1]⟩,
    ⟨1, ![1, 0, 2, 0, 0]⟩,
    ⟨1, ![1, 0, 2, 0, 1]⟩,
    ⟨-1, ![1, 0, 2, 1, 0]⟩,
    ⟨-1, ![1, 0, 2, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 0, 1, 0]⟩,
    ⟨-1, ![2, 0, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 2, 0]⟩,
    ⟨-2, ![2, 0, 0, 2, 1]⟩,
    ⟨1, ![2, 0, 1, 0, 1]⟩,
    ⟨1, ![2, 0, 1, 1, 0]⟩,
    ⟨-1, ![2, 0, 1, 1, 1]⟩,
    ⟨1, ![2, 0, 1, 2, 1]⟩]

private def faceMap37_88 : Fin 4 → Fin 5 := ![0, 2, 3, 4]

private def generator88 : Expr 5 := .table (liftTable faceMap37_88 divisor88)

private theorem generator88_value (x : Fin 5 → ℝ) :
    value x table88 = generator88.value x :=
  SectionExpression.value_eq_of_check 2 (.table table88) generator88 (by decide +kernel) x

private def table89 : List (Term 5) := [⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨-2, ![1, 0, 0, 1, 0]⟩,
    ⟨1, ![2, 0, 0, 0, 0]⟩]

private def generator89 : Expr 5 := differenceSquare 0 3 (1) (1)

private theorem generator89_value (x : Fin 5 → ℝ) :
    value x table89 = generator89.value x :=
  SectionExpression.value_eq_of_check 2 (.table table89) generator89 (by decide +kernel) x

private def table90 : List (Term 5) := [⟨3, ![0, 0, 0, 2, 0]⟩,
    ⟨3, ![0, 0, 0, 2, 1]⟩,
    ⟨2, ![0, 0, 0, 3, 0]⟩,
    ⟨2, ![0, 0, 0, 3, 1]⟩,
    ⟨18, ![0, 1, 0, 1, 0]⟩,
    ⟨18, ![0, 1, 0, 1, 1]⟩,
    ⟨12, ![0, 1, 0, 2, 0]⟩,
    ⟨12, ![0, 1, 0, 2, 1]⟩,
    ⟨27, ![0, 2, 0, 0, 0]⟩,
    ⟨27, ![0, 2, 0, 0, 1]⟩,
    ⟨18, ![0, 2, 0, 1, 0]⟩,
    ⟨18, ![0, 2, 0, 1, 1]⟩,
    ⟨3, ![1, 0, 0, 2, 0]⟩,
    ⟨-2, ![1, 0, 0, 3, 1]⟩,
    ⟨18, ![1, 1, 0, 1, 0]⟩,
    ⟨-6, ![1, 1, 0, 2, 0]⟩,
    ⟨-15, ![1, 1, 0, 2, 1]⟩,
    ⟨-2, ![1, 1, 0, 3, 0]⟩,
    ⟨27, ![1, 2, 0, 0, 0]⟩,
    ⟨-18, ![1, 2, 0, 1, 0]⟩,
    ⟨-27, ![1, 2, 0, 1, 1]⟩,
    ⟨-6, ![1, 2, 0, 2, 0]⟩,
    ⟨-6, ![2, 1, 0, 2, 0]⟩,
    ⟨-18, ![2, 2, 0, 1, 0]⟩,
    ⟨3, ![2, 2, 0, 2, 0]⟩,
    ⟨3, ![3, 2, 0, 2, 0]⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem scalar90_value (x : Fin 5 → ℝ) :
    value x table90 = FiveFractionalBudget.fractional false (x 0)
      (FiveFractionalBudget.singletonTotal 0 (x 1) (x 2)) (x 3) (x 4) 1 3 := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal, FiveChamberCosts.crossed,
    FiveChamberCosts.joint, FiveFractionalBudget.fractional,
    FiveFractionalBudget.cleared, Matrix.cons_val_zero', Matrix.cons_val_succ']
  ring

private def table91 : List (Term 5) := [⟨12, ![0, 0, 0, 2, 0]⟩,
    ⟨12, ![0, 0, 0, 2, 1]⟩,
    ⟨4, ![0, 0, 0, 3, 0]⟩,
    ⟨4, ![0, 0, 0, 3, 1]⟩,
    ⟨36, ![0, 1, 0, 1, 0]⟩,
    ⟨36, ![0, 1, 0, 1, 1]⟩,
    ⟨12, ![0, 1, 0, 2, 0]⟩,
    ⟨12, ![0, 1, 0, 2, 1]⟩,
    ⟨27, ![0, 2, 0, 0, 0]⟩,
    ⟨27, ![0, 2, 0, 0, 1]⟩,
    ⟨9, ![0, 2, 0, 1, 0]⟩,
    ⟨9, ![0, 2, 0, 1, 1]⟩,
    ⟨12, ![1, 0, 0, 2, 0]⟩,
    ⟨12, ![1, 0, 0, 2, 1]⟩,
    ⟨4, ![1, 0, 0, 3, 0]⟩,
    ⟨4, ![1, 0, 0, 3, 1]⟩,
    ⟨36, ![1, 1, 0, 1, 0]⟩,
    ⟨36, ![1, 1, 0, 1, 1]⟩,
    ⟨-12, ![1, 1, 0, 2, 0]⟩,
    ⟨-4, ![1, 1, 0, 3, 0]⟩,
    ⟨27, ![1, 2, 0, 0, 0]⟩,
    ⟨27, ![1, 2, 0, 0, 1]⟩,
    ⟨-27, ![1, 2, 0, 1, 0]⟩,
    ⟨-9, ![1, 2, 0, 1, 1]⟩,
    ⟨-6, ![1, 2, 0, 2, 0]⟩,
    ⟨12, ![2, 0, 0, 2, 1]⟩,
    ⟨4, ![2, 0, 0, 3, 0]⟩,
    ⟨-8, ![2, 0, 0, 3, 1]⟩,
    ⟨36, ![2, 1, 0, 1, 1]⟩,
    ⟨-12, ![2, 1, 0, 2, 0]⟩,
    ⟨-36, ![2, 1, 0, 2, 1]⟩,
    ⟨-4, ![2, 1, 0, 3, 0]⟩,
    ⟨27, ![2, 2, 0, 0, 1]⟩,
    ⟨-27, ![2, 2, 0, 1, 0]⟩,
    ⟨-36, ![2, 2, 0, 1, 1]⟩,
    ⟨6, ![2, 2, 0, 2, 0]⟩,
    ⟨-12, ![3, 1, 0, 2, 1]⟩,
    ⟨-4, ![3, 1, 0, 3, 0]⟩,
    ⟨-18, ![3, 2, 0, 1, 1]⟩,
    ⟨6, ![3, 2, 0, 2, 0]⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem scalar91_value (x : Fin 5 → ℝ) :
    value x table91 = FiveFractionalBudget.fractional true (x 0)
      (FiveFractionalBudget.singletonTotal 0 (x 1) (x 2)) (x 3) (x 4) 2 3 := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal, FiveChamberCosts.crossed,
    FiveChamberCosts.joint, FiveFractionalBudget.fractional,
    FiveFractionalBudget.cleared, Matrix.cons_val_zero', Matrix.cons_val_succ']
  ring

private def table92 : List (Term 5) := [⟨3, ![0, 0, 0, 2, 0]⟩,
    ⟨3, ![0, 0, 0, 2, 1]⟩,
    ⟨2, ![0, 0, 0, 3, 0]⟩,
    ⟨2, ![0, 0, 0, 3, 1]⟩,
    ⟨18, ![0, 0, 1, 1, 0]⟩,
    ⟨18, ![0, 0, 1, 1, 1]⟩,
    ⟨12, ![0, 0, 1, 2, 0]⟩,
    ⟨12, ![0, 0, 1, 2, 1]⟩,
    ⟨27, ![0, 0, 2, 0, 0]⟩,
    ⟨27, ![0, 0, 2, 0, 1]⟩,
    ⟨18, ![0, 0, 2, 1, 0]⟩,
    ⟨18, ![0, 0, 2, 1, 1]⟩,
    ⟨3, ![1, 0, 0, 2, 0]⟩,
    ⟨-2, ![1, 0, 0, 3, 1]⟩,
    ⟨18, ![1, 0, 1, 1, 0]⟩,
    ⟨-6, ![1, 0, 1, 2, 0]⟩,
    ⟨-15, ![1, 0, 1, 2, 1]⟩,
    ⟨-2, ![1, 0, 1, 3, 0]⟩,
    ⟨27, ![1, 0, 2, 0, 0]⟩,
    ⟨-18, ![1, 0, 2, 1, 0]⟩,
    ⟨-27, ![1, 0, 2, 1, 1]⟩,
    ⟨-6, ![1, 0, 2, 2, 0]⟩,
    ⟨-6, ![2, 0, 1, 2, 0]⟩,
    ⟨-18, ![2, 0, 2, 1, 0]⟩,
    ⟨3, ![2, 0, 2, 2, 0]⟩,
    ⟨3, ![3, 0, 2, 2, 0]⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem scalar92_value (x : Fin 5 → ℝ) :
    value x table92 = FiveFractionalBudget.fractional false (x 0)
      (FiveFractionalBudget.singletonTotal 1 (x 1) (x 2)) (x 3) (x 4) 1 3 := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal, FiveChamberCosts.crossed,
    FiveChamberCosts.joint, FiveFractionalBudget.fractional,
    FiveFractionalBudget.cleared, Matrix.cons_val_zero', Matrix.cons_val_succ']
  ring

private def table93 : List (Term 5) := [⟨12, ![0, 0, 0, 2, 0]⟩,
    ⟨12, ![0, 0, 0, 2, 1]⟩,
    ⟨4, ![0, 0, 0, 3, 0]⟩,
    ⟨4, ![0, 0, 0, 3, 1]⟩,
    ⟨36, ![0, 0, 1, 1, 0]⟩,
    ⟨36, ![0, 0, 1, 1, 1]⟩,
    ⟨12, ![0, 0, 1, 2, 0]⟩,
    ⟨12, ![0, 0, 1, 2, 1]⟩,
    ⟨27, ![0, 0, 2, 0, 0]⟩,
    ⟨27, ![0, 0, 2, 0, 1]⟩,
    ⟨9, ![0, 0, 2, 1, 0]⟩,
    ⟨9, ![0, 0, 2, 1, 1]⟩,
    ⟨12, ![1, 0, 0, 2, 0]⟩,
    ⟨12, ![1, 0, 0, 2, 1]⟩,
    ⟨4, ![1, 0, 0, 3, 0]⟩,
    ⟨4, ![1, 0, 0, 3, 1]⟩,
    ⟨36, ![1, 0, 1, 1, 0]⟩,
    ⟨36, ![1, 0, 1, 1, 1]⟩,
    ⟨-12, ![1, 0, 1, 2, 0]⟩,
    ⟨-4, ![1, 0, 1, 3, 0]⟩,
    ⟨27, ![1, 0, 2, 0, 0]⟩,
    ⟨27, ![1, 0, 2, 0, 1]⟩,
    ⟨-27, ![1, 0, 2, 1, 0]⟩,
    ⟨-9, ![1, 0, 2, 1, 1]⟩,
    ⟨-6, ![1, 0, 2, 2, 0]⟩,
    ⟨12, ![2, 0, 0, 2, 1]⟩,
    ⟨4, ![2, 0, 0, 3, 0]⟩,
    ⟨-8, ![2, 0, 0, 3, 1]⟩,
    ⟨36, ![2, 0, 1, 1, 1]⟩,
    ⟨-12, ![2, 0, 1, 2, 0]⟩,
    ⟨-36, ![2, 0, 1, 2, 1]⟩,
    ⟨-4, ![2, 0, 1, 3, 0]⟩,
    ⟨27, ![2, 0, 2, 0, 1]⟩,
    ⟨-27, ![2, 0, 2, 1, 0]⟩,
    ⟨-36, ![2, 0, 2, 1, 1]⟩,
    ⟨6, ![2, 0, 2, 2, 0]⟩,
    ⟨-12, ![3, 0, 1, 2, 1]⟩,
    ⟨-4, ![3, 0, 1, 3, 0]⟩,
    ⟨-18, ![3, 0, 2, 1, 1]⟩,
    ⟨6, ![3, 0, 2, 2, 0]⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem scalar93_value (x : Fin 5 → ℝ) :
    value x table93 = FiveFractionalBudget.fractional true (x 0)
      (FiveFractionalBudget.singletonTotal 1 (x 1) (x 2)) (x 3) (x 4) 2 3 := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal, FiveChamberCosts.crossed,
    FiveChamberCosts.joint, FiveFractionalBudget.fractional,
    FiveFractionalBudget.cleared, Matrix.cons_val_zero', Matrix.cons_val_succ']
  ring

private def table94 : List (Term 5) := [⟨2, ![0, 0, 0, 2, 0]⟩,
    ⟨2, ![0, 0, 0, 2, 1]⟩,
    ⟨1, ![0, 0, 0, 3, 0]⟩,
    ⟨1, ![0, 0, 0, 3, 1]⟩,
    ⟨8, ![0, 0, 1, 1, 0]⟩,
    ⟨8, ![0, 0, 1, 1, 1]⟩,
    ⟨4, ![0, 0, 1, 2, 0]⟩,
    ⟨4, ![0, 0, 1, 2, 1]⟩,
    ⟨8, ![0, 0, 2, 0, 0]⟩,
    ⟨8, ![0, 0, 2, 0, 1]⟩,
    ⟨4, ![0, 0, 2, 1, 0]⟩,
    ⟨4, ![0, 0, 2, 1, 1]⟩,
    ⟨8, ![0, 1, 0, 1, 0]⟩,
    ⟨8, ![0, 1, 0, 1, 1]⟩,
    ⟨4, ![0, 1, 0, 2, 0]⟩,
    ⟨4, ![0, 1, 0, 2, 1]⟩,
    ⟨16, ![0, 1, 1, 0, 0]⟩,
    ⟨16, ![0, 1, 1, 0, 1]⟩,
    ⟨8, ![0, 1, 1, 1, 0]⟩,
    ⟨8, ![0, 1, 1, 1, 1]⟩,
    ⟨8, ![0, 2, 0, 0, 0]⟩,
    ⟨8, ![0, 2, 0, 0, 1]⟩,
    ⟨4, ![0, 2, 0, 1, 0]⟩,
    ⟨4, ![0, 2, 0, 1, 1]⟩,
    ⟨2, ![1, 0, 0, 2, 0]⟩,
    ⟨-1, ![1, 0, 0, 3, 1]⟩,
    ⟨8, ![1, 0, 1, 1, 0]⟩,
    ⟨-4, ![1, 0, 1, 2, 0]⟩,
    ⟨-6, ![1, 0, 1, 2, 1]⟩,
    ⟨-1, ![1, 0, 1, 3, 0]⟩,
    ⟨8, ![1, 0, 2, 0, 0]⟩,
    ⟨-8, ![1, 0, 2, 1, 0]⟩,
    ⟨-8, ![1, 0, 2, 1, 1]⟩,
    ⟨-2, ![1, 0, 2, 2, 0]⟩,
    ⟨8, ![1, 1, 0, 1, 0]⟩,
    ⟨-4, ![1, 1, 0, 2, 0]⟩,
    ⟨-6, ![1, 1, 0, 2, 1]⟩,
    ⟨-1, ![1, 1, 0, 3, 0]⟩,
    ⟨16, ![1, 1, 1, 0, 0]⟩,
    ⟨-16, ![1, 1, 1, 1, 0]⟩,
    ⟨-16, ![1, 1, 1, 1, 1]⟩,
    ⟨-4, ![1, 1, 1, 2, 0]⟩,
    ⟨8, ![1, 2, 0, 0, 0]⟩,
    ⟨-8, ![1, 2, 0, 1, 0]⟩,
    ⟨-8, ![1, 2, 0, 1, 1]⟩,
    ⟨-2, ![1, 2, 0, 2, 0]⟩,
    ⟨-4, ![2, 0, 1, 2, 0]⟩,
    ⟨-8, ![2, 0, 2, 1, 0]⟩,
    ⟨2, ![2, 0, 2, 2, 0]⟩,
    ⟨-4, ![2, 1, 0, 2, 0]⟩,
    ⟨-16, ![2, 1, 1, 1, 0]⟩,
    ⟨4, ![2, 1, 1, 2, 0]⟩,
    ⟨-8, ![2, 2, 0, 1, 0]⟩,
    ⟨2, ![2, 2, 0, 2, 0]⟩,
    ⟨2, ![3, 0, 2, 2, 0]⟩,
    ⟨4, ![3, 1, 1, 2, 0]⟩,
    ⟨2, ![3, 2, 0, 2, 0]⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem scalar94_value (x : Fin 5 → ℝ) :
    value x table94 = FiveFractionalBudget.fractional false (x 0)
      (FiveFractionalBudget.singletonTotal 2 (x 1) (x 2)) (x 3) (x 4) 1 2 := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal, FiveChamberCosts.crossed,
    FiveChamberCosts.joint, FiveFractionalBudget.fractional,
    FiveFractionalBudget.cleared, Matrix.cons_val_zero', Matrix.cons_val_succ']
  ring

private def table95 : List (Term 5) := [⟨12, ![0, 0, 0, 2, 0]⟩,
    ⟨12, ![0, 0, 0, 2, 1]⟩,
    ⟨4, ![0, 0, 0, 3, 0]⟩,
    ⟨4, ![0, 0, 0, 3, 1]⟩,
    ⟨36, ![0, 0, 1, 1, 0]⟩,
    ⟨36, ![0, 0, 1, 1, 1]⟩,
    ⟨12, ![0, 0, 1, 2, 0]⟩,
    ⟨12, ![0, 0, 1, 2, 1]⟩,
    ⟨27, ![0, 0, 2, 0, 0]⟩,
    ⟨27, ![0, 0, 2, 0, 1]⟩,
    ⟨9, ![0, 0, 2, 1, 0]⟩,
    ⟨9, ![0, 0, 2, 1, 1]⟩,
    ⟨36, ![0, 1, 0, 1, 0]⟩,
    ⟨36, ![0, 1, 0, 1, 1]⟩,
    ⟨12, ![0, 1, 0, 2, 0]⟩,
    ⟨12, ![0, 1, 0, 2, 1]⟩,
    ⟨54, ![0, 1, 1, 0, 0]⟩,
    ⟨54, ![0, 1, 1, 0, 1]⟩,
    ⟨18, ![0, 1, 1, 1, 0]⟩,
    ⟨18, ![0, 1, 1, 1, 1]⟩,
    ⟨27, ![0, 2, 0, 0, 0]⟩,
    ⟨27, ![0, 2, 0, 0, 1]⟩,
    ⟨9, ![0, 2, 0, 1, 0]⟩,
    ⟨9, ![0, 2, 0, 1, 1]⟩,
    ⟨12, ![1, 0, 0, 2, 0]⟩,
    ⟨12, ![1, 0, 0, 2, 1]⟩,
    ⟨4, ![1, 0, 0, 3, 0]⟩,
    ⟨4, ![1, 0, 0, 3, 1]⟩,
    ⟨36, ![1, 0, 1, 1, 0]⟩,
    ⟨36, ![1, 0, 1, 1, 1]⟩,
    ⟨-12, ![1, 0, 1, 2, 0]⟩,
    ⟨-4, ![1, 0, 1, 3, 0]⟩,
    ⟨27, ![1, 0, 2, 0, 0]⟩,
    ⟨27, ![1, 0, 2, 0, 1]⟩,
    ⟨-27, ![1, 0, 2, 1, 0]⟩,
    ⟨-9, ![1, 0, 2, 1, 1]⟩,
    ⟨-6, ![1, 0, 2, 2, 0]⟩,
    ⟨36, ![1, 1, 0, 1, 0]⟩,
    ⟨36, ![1, 1, 0, 1, 1]⟩,
    ⟨-12, ![1, 1, 0, 2, 0]⟩,
    ⟨-4, ![1, 1, 0, 3, 0]⟩,
    ⟨54, ![1, 1, 1, 0, 0]⟩,
    ⟨54, ![1, 1, 1, 0, 1]⟩,
    ⟨-54, ![1, 1, 1, 1, 0]⟩,
    ⟨-18, ![1, 1, 1, 1, 1]⟩,
    ⟨-12, ![1, 1, 1, 2, 0]⟩,
    ⟨27, ![1, 2, 0, 0, 0]⟩,
    ⟨27, ![1, 2, 0, 0, 1]⟩,
    ⟨-27, ![1, 2, 0, 1, 0]⟩,
    ⟨-9, ![1, 2, 0, 1, 1]⟩,
    ⟨-6, ![1, 2, 0, 2, 0]⟩,
    ⟨12, ![2, 0, 0, 2, 1]⟩,
    ⟨4, ![2, 0, 0, 3, 0]⟩,
    ⟨-8, ![2, 0, 0, 3, 1]⟩,
    ⟨36, ![2, 0, 1, 1, 1]⟩,
    ⟨-12, ![2, 0, 1, 2, 0]⟩,
    ⟨-36, ![2, 0, 1, 2, 1]⟩,
    ⟨-4, ![2, 0, 1, 3, 0]⟩,
    ⟨27, ![2, 0, 2, 0, 1]⟩,
    ⟨-27, ![2, 0, 2, 1, 0]⟩,
    ⟨-36, ![2, 0, 2, 1, 1]⟩,
    ⟨6, ![2, 0, 2, 2, 0]⟩,
    ⟨36, ![2, 1, 0, 1, 1]⟩,
    ⟨-12, ![2, 1, 0, 2, 0]⟩,
    ⟨-36, ![2, 1, 0, 2, 1]⟩,
    ⟨-4, ![2, 1, 0, 3, 0]⟩,
    ⟨54, ![2, 1, 1, 0, 1]⟩,
    ⟨-54, ![2, 1, 1, 1, 0]⟩,
    ⟨-72, ![2, 1, 1, 1, 1]⟩,
    ⟨12, ![2, 1, 1, 2, 0]⟩,
    ⟨27, ![2, 2, 0, 0, 1]⟩,
    ⟨-27, ![2, 2, 0, 1, 0]⟩,
    ⟨-36, ![2, 2, 0, 1, 1]⟩,
    ⟨6, ![2, 2, 0, 2, 0]⟩,
    ⟨-12, ![3, 0, 1, 2, 1]⟩,
    ⟨-4, ![3, 0, 1, 3, 0]⟩,
    ⟨-18, ![3, 0, 2, 1, 1]⟩,
    ⟨6, ![3, 0, 2, 2, 0]⟩,
    ⟨-12, ![3, 1, 0, 2, 1]⟩,
    ⟨-4, ![3, 1, 0, 3, 0]⟩,
    ⟨-36, ![3, 1, 1, 1, 1]⟩,
    ⟨12, ![3, 1, 1, 2, 0]⟩,
    ⟨-18, ![3, 2, 0, 1, 1]⟩,
    ⟨6, ![3, 2, 0, 2, 0]⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem scalar95_value (x : Fin 5 → ℝ) :
    value x table95 = FiveFractionalBudget.fractional true (x 0)
      (FiveFractionalBudget.singletonTotal 2 (x 1) (x 2)) (x 3) (x 4) 2 3 := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_at_literal, FiveChamberCosts.crossed,
    FiveChamberCosts.joint, FiveFractionalBudget.fractional,
    FiveFractionalBudget.cleared, Matrix.cons_val_zero', Matrix.cons_val_succ']
  ring

private def table96 : List (Term 5) := [⟨2, ![0, 0, 0, 0, 0]⟩,
    ⟨5, ![0, 0, 0, 1, 0]⟩,
    ⟨3, ![0, 0, 0, 2, 0]⟩,
    ⟨4, ![0, 0, 1, 0, 0]⟩,
    ⟨4, ![0, 0, 1, 1, 0]⟩,
    ⟨-1, ![0, 0, 1, 2, 0]⟩,
    ⟨2, ![0, 0, 2, 0, 0]⟩,
    ⟨-1, ![0, 0, 2, 1, 0]⟩,
    ⟨4, ![0, 1, 0, 0, 0]⟩,
    ⟨4, ![0, 1, 0, 1, 0]⟩,
    ⟨-1, ![0, 1, 0, 2, 0]⟩,
    ⟨7, ![0, 1, 1, 0, 0]⟩,
    ⟨2, ![0, 1, 1, 1, 0]⟩,
    ⟨-1, ![0, 1, 1, 2, 0]⟩,
    ⟨3, ![0, 1, 2, 0, 0]⟩,
    ⟨-2, ![0, 1, 2, 1, 0]⟩,
    ⟨2, ![0, 2, 0, 0, 0]⟩,
    ⟨-1, ![0, 2, 0, 1, 0]⟩,
    ⟨3, ![0, 2, 1, 0, 0]⟩,
    ⟨-2, ![0, 2, 1, 1, 0]⟩,
    ⟨1, ![0, 2, 2, 0, 0]⟩,
    ⟨-1, ![0, 2, 2, 1, 0]⟩]

private def generator96 : Expr 5 := replace 0 (constant 1) generator6

private theorem generator96_value (x : Fin 5 → ℝ) :
    value x table96 = generator96.value x :=
  SectionExpression.value_eq_of_check 3 (.table table96) generator96 (by decide +kernel) x

private def table97 : List (Term 5) := [⟨2, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 0, 0]⟩,
    ⟨-1, ![0, 1, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 0]⟩,
    ⟨-1, ![0, 1, 1, 1, 0]⟩]

private def generator97 : Expr 5 := replace 0 (constant 1) generator84

private theorem generator97_value (x : Fin 5 → ℝ) :
    value x table97 = generator97.value x :=
  SectionExpression.value_eq_of_check 2 (.table table97) generator97 (by decide +kernel) x

private def table98 : List (Term 5) := [⟨2, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨2, ![0, 0, 1, 0, 0]⟩,
    ⟨-1, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 0]⟩,
    ⟨-1, ![0, 1, 1, 1, 0]⟩]

private def generator98 : Expr 5 := replace 0 (constant 1) generator85

private theorem generator98_value (x : Fin 5 → ℝ) :
    value x table98 = generator98.value x :=
  SectionExpression.value_eq_of_check 2 (.table table98) generator98 (by decide +kernel) x

private def tables0 : Fin 10 → List (Term 5) := ![table2, table6, table8, table9, table10, table17, table82, table83, table84, table85]

private def strict0 : Fin 10 → Bool := ![true, true, false, false, false, false, false, false, true, true]

private def certificate0 : Certificate 5 10 :=
  ⟨terms 37,
   [⟨831390, ![0, 0, 0, 0, 0]⟩,
    ⟨237540, ![0, 0, 0, 1, 0]⟩,
    ⟨56945, ![0, 0, 1, 1, 0]⟩,
    ⟨7623, ![0, 0, 2, 0, 0]⟩,
    ⟨61825, ![0, 1, 0, 1, 0]⟩,
    ⟨8132, ![0, 1, 1, 0, 0]⟩,
    ⟨6073, ![0, 2, 0, 0, 0]⟩,
    ⟨356310, ![1, 0, 0, 1, 0]⟩,
    ⟨11667, ![1, 0, 1, 0, 0]⟩,
    ⟨7593, ![1, 1, 0, 0, 0]⟩],
   ![[⟨2022, ![0, 0, 2, 0, 1]⟩,
    ⟨8132, ![0, 1, 1, 0, 1]⟩,
    ⟨3970, ![0, 2, 0, 0, 1]⟩,
    ⟨171735, ![1, 0, 0, 1, 1]⟩,
    ⟨475080, ![1, 0, 0, 2, 1]⟩,
    ⟨93780, ![1, 0, 1, 1, 1]⟩,
    ⟨31410, ![1, 1, 0, 1, 1]⟩,
    ⟨356310, ![2, 0, 0, 2, 1]⟩,
    ⟨6420, ![2, 1, 0, 0, 1]⟩,
    ⟨145734, ![2, 1, 0, 1, 1]⟩,
    ⟨66447, ![3, 0, 0, 1, 1]⟩],
   [⟨831390, ![0, 0, 0, 0, 0]⟩,
    ⟨831390, ![0, 0, 0, 0, 1]⟩,
    ⟨237540, ![0, 0, 0, 1, 0]⟩,
    ⟨56945, ![0, 0, 1, 1, 0]⟩,
    ⟨7623, ![0, 0, 2, 0, 0]⟩,
    ⟨61825, ![0, 1, 0, 1, 0]⟩,
    ⟨8132, ![0, 1, 1, 0, 0]⟩,
    ⟨6073, ![0, 2, 0, 0, 0]⟩,
    ⟨356310, ![1, 0, 0, 1, 0]⟩,
    ⟨11667, ![1, 0, 1, 0, 0]⟩,
    ⟨7593, ![1, 1, 0, 0, 0]⟩],
   [⟨11657, ![1, 1, 1, 0, 1]⟩,
    ⟨2568, ![2, 2, 0, 0, 1]⟩,
    ⟨11667, ![3, 0, 1, 0, 1]⟩],
   [⟨133322, ![2, 0, 1, 1, 1]⟩,
    ⟨37965, ![2, 1, 0, 0, 1]⟩,
    ⟨7593, ![2, 2, 1, 0, 1]⟩],
   [⟨58335, ![2, 0, 1, 0, 1]⟩,
    ⟨11667, ![2, 1, 2, 0, 1]⟩],
   [⟨5035, ![1, 1, 1, 0, 1]⟩,
    ⟨7593, ![3, 1, 0, 0, 1]⟩],
   [⟨24891, ![2, 0, 1, 1, 1]⟩,
    ⟨22189, ![2, 1, 0, 1, 1]⟩],
   [⟨356310, ![1, 0, 0, 2, 1]⟩,
    ⟨11667, ![1, 0, 2, 0, 1]⟩,
    ⟨7623, ![1, 0, 2, 1, 1]⟩,
    ⟨12840, ![1, 1, 1, 0, 1]⟩,
    ⟨66233, ![1, 1, 1, 1, 1]⟩,
    ⟨10, ![1, 1, 2, 0, 1]⟩,
    ⟨14013, ![1, 2, 0, 0, 1]⟩,
    ⟨6073, ![1, 2, 0, 1, 1]⟩,
    ⟨2558, ![1, 2, 1, 0, 1]⟩,
    ⟨51788, ![2, 0, 1, 1, 1]⟩,
    ⟨11667, ![2, 0, 2, 0, 1]⟩,
    ⟨101115, ![2, 1, 1, 1, 1]⟩,
    ⟨7593, ![2, 2, 0, 0, 1]⟩],
   [⟨1702, ![0, 0, 0, 1, 1]⟩,
    ⟨113890, ![0, 0, 0, 2, 1]⟩,
    ⟨121513, ![0, 0, 1, 1, 1]⟩,
    ⟨5601, ![0, 0, 2, 0, 1]⟩,
    ⟨169642, ![0, 1, 0, 1, 1]⟩,
    ⟨61825, ![0, 1, 0, 2, 1]⟩,
    ⟨235403, ![0, 1, 1, 1, 1]⟩,
    ⟨11202, ![0, 1, 2, 0, 1]⟩,
    ⟨67898, ![0, 2, 0, 1, 1]⟩,
    ⟨9999, ![0, 2, 1, 0, 1]⟩,
    ⟨61825, ![0, 2, 1, 1, 1]⟩,
    ⟨3579, ![0, 2, 2, 0, 1]⟩,
    ⟨6073, ![0, 3, 0, 0, 1]⟩,
    ⟨6073, ![0, 3, 1, 0, 1]⟩,
    ⟨141623, ![1, 0, 1, 1, 1]⟩,
    ⟨7623, ![1, 0, 2, 1, 1]⟩,
    ⟨548259, ![1, 1, 0, 1, 1]⟩,
    ⟨2346, ![1, 1, 1, 0, 1]⟩,
    ⟨385886, ![1, 1, 1, 1, 1]⟩,
    ⟨5146, ![1, 1, 2, 0, 1]⟩,
    ⟨9696, ![1, 2, 0, 0, 1]⟩,
    ⟨55752, ![1, 2, 0, 1, 1]⟩,
    ⟨24730, ![1, 2, 1, 0, 1]⟩,
    ⟨61825, ![1, 2, 1, 1, 1]⟩,
    ⟨3579, ![1, 2, 2, 0, 1]⟩,
    ⟨6073, ![1, 3, 0, 0, 1]⟩,
    ⟨6073, ![1, 3, 1, 0, 1]⟩,
    ⟨145124, ![2, 0, 1, 1, 1]⟩,
    ⟨356310, ![2, 1, 0, 1, 1]⟩,
    ⟨19260, ![2, 1, 1, 0, 1]⟩,
    ⟨194451, ![2, 1, 1, 1, 1]⟩,
    ⟨7593, ![2, 2, 1, 0, 1]⟩],
   [⟨235838, ![0, 0, 0, 1, 1]⟩,
    ⟨123650, ![0, 0, 0, 2, 1]⟩,
    ⟨172972, ![0, 0, 1, 1, 1]⟩,
    ⟨56945, ![0, 0, 1, 2, 1]⟩,
    ⟨64568, ![0, 0, 2, 1, 1]⟩,
    ⟨7623, ![0, 0, 3, 0, 1]⟩,
    ⟨129723, ![0, 1, 0, 1, 1]⟩,
    ⟨129039, ![0, 1, 1, 1, 1]⟩,
    ⟨4553, ![0, 1, 2, 0, 1]⟩,
    ⟨56945, ![0, 1, 2, 1, 1]⟩,
    ⟨7623, ![0, 1, 3, 0, 1]⟩,
    ⟨2103, ![0, 2, 0, 0, 1]⟩,
    ⟨4206, ![0, 2, 1, 0, 1]⟩,
    ⟨4553, ![0, 2, 2, 0, 1]⟩,
    ⟨556195, ![1, 0, 1, 1, 1]⟩,
    ⟨17268, ![1, 0, 2, 0, 1]⟩,
    ⟨49322, ![1, 0, 2, 1, 1]⟩,
    ⟨7623, ![1, 0, 3, 0, 1]⟩,
    ⟨95061, ![1, 1, 0, 1, 1]⟩,
    ⟨23334, ![1, 1, 1, 0, 1]⟩,
    ⟨445504, ![1, 1, 1, 1, 1]⟩,
    ⟨33478, ![1, 1, 2, 0, 1]⟩,
    ⟨56945, ![1, 1, 2, 1, 1]⟩,
    ⟨7623, ![1, 1, 3, 0, 1]⟩,
    ⟨6073, ![1, 2, 0, 1, 1]⟩,
    ⟨7694, ![1, 2, 1, 0, 1]⟩,
    ⟨4553, ![1, 2, 2, 0, 1]⟩,
    ⟨304522, ![2, 0, 1, 1, 1]⟩,
    ⟨60744, ![2, 1, 0, 1, 1]⟩,
    ⟨19260, ![2, 1, 1, 0, 1]⟩,
    ⟨161859, ![2, 1, 1, 1, 1]⟩,
    ⟨11667, ![2, 1, 2, 0, 1]⟩]],
   [[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩], [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩], [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩]],
   0, ![3, 5, 5, 3, 2], 33⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 160000000 in
private theorem checked0 : CompactFiveThreshold.checkBounded 0 tables0 strict0 certificate0 = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem row_0 (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (axes 37 i)) < -expectation (weight U) exceptional)
    (hbound : x 0 < 1) : 0 < SectionBudget.evaluate x (polynomial (terms 37)) := by
  have h2 : 0 < generator2.value x :=
    ccf_pos U (axes 37) 0 costMap37_2 (by decide +kernel) x hx hc
  have h6 : 0 < generator6.value x :=
    lift_pos U 0 (FourSectionData.axes 14) (axes 37) faceMap37_6
      (by decide +kernel) (by decide +kernel) divisor6 divisor6_pos x hx hc
  have h8 : 0 ≤ generator8.value x :=
    differenceSquare_nonneg x 2 3 (1) (1)
  have h9 : 0 ≤ generator9.value x :=
    dcf_nonneg U (axes 37) 0 costMap37_9 (by decide +kernel) x hx hc
  have h10 : 0 ≤ generator10.value x :=
    dcf_nonneg U (axes 37) 6 costMap37_10 (by decide +kernel) x hx hc
  have h17 : 0 ≤ generator17.value x :=
    differenceSquare_nonneg x 1 3 (1) (1)
  have h82 : 0 ≤ generator82.value x :=
    differenceSquare_nonneg x 1 2 (1) (1)
  have h83 : 0 ≤ value x table83 := by rw [scalar83_value]; exact FiveFractionalBudget.merged_nonneg U 2 (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)
  have h84 : 0 < value x table84 := by rw [scalar84_value]; exact (FiveFractionalBudget.shifted_pos U (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)).1
  have h85 : 0 < value x table85 := by rw [scalar85_value]; exact (FiveFractionalBudget.shifted_pos U (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)).2
  have hg (i : Fin 10) : 0 ≤ value x (tables0 i) := by
    fin_cases i
    · change 0 ≤ value x table2
      rw [generator2_value]
      exact h2.le
    · change 0 ≤ value x table6
      rw [generator6_value]
      exact h6.le
    · change 0 ≤ value x table8
      rw [generator8_value]
      exact h8
    · change 0 ≤ value x table9
      rw [generator9_value]
      exact h9
    · change 0 ≤ value x table10
      rw [generator10_value]
      exact h10
    · change 0 ≤ value x table17
      rw [generator17_value]
      exact h17
    · change 0 ≤ value x table82
      rw [generator82_value]
      exact h82
    · exact h83
    · exact h84.le
    · exact h85.le
  have hs (i : Fin 10) (hi : strict0 i = true) : 0 < value x (tables0 i) := by
    fin_cases i
    · change 0 < value x table2
      rw [generator2_value]
      exact h2
    · change 0 < value x table6
      rw [generator6_value]
      exact h6
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · exact h84
    · exact h85
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact CompactFiveThreshold.bounded_pos 0 tables0 strict0 certificate0
    checked0 x hx hbound hg hs

private def tables1 : Fin 23 → List (Term 5) := ![table7, table8, table9, table10, table15, table17, table82, table83, table84, table85, table86, table87, table88, table89, table90, table91, table92, table93, table94, table95, table96, table97, table98]

private def strict1 : Fin 23 → Bool := ![false, false, false, false, false, false, false, false, true, true, true, true, true, false, false, false, false, false, false, false, true, true, true]

private def certificate1 : Certificate 5 23 :=
  ⟨terms 37,
   [⟨492861470400, ![0, 0, 0, 0, 0]⟩,
    ⟨35666935200, ![0, 0, 0, 1, 0]⟩,
    ⟨25806362400, ![0, 0, 1, 0, 0]⟩,
    ⟨29628986400, ![0, 0, 1, 1, 0]⟩,
    ⟨51895827360, ![0, 0, 2, 0, 0]⟩,
    ⟨25806362400, ![0, 1, 0, 0, 0]⟩,
    ⟨29628986400, ![0, 1, 0, 1, 0]⟩,
    ⟨51895827360, ![0, 2, 0, 0, 0]⟩,
    ⟨7960155840, ![1, 0, 0, 1, 0]⟩,
    ⟨18495622080, ![1, 0, 1, 0, 0]⟩,
    ⟨18495622080, ![1, 1, 0, 0, 0]⟩,
    ⟨17980560000, ![2, 0, 0, 0, 0]⟩],
   ![[⟨515062080, ![1, 1, 2, 1, 0]⟩,
    ⟨4532426370, ![1, 2, 1, 1, 1]⟩],
   [⟨2987868240, ![0, 0, 1, 0, 1]⟩,
    ⟨86236601265, ![0, 1, 1, 0, 1]⟩,
    ⟨78931587015, ![0, 2, 0, 0, 1]⟩,
    ⟨6582207840, ![2, 1, 0, 1, 0]⟩,
    ⟨6944427360, ![2, 1, 1, 1, 0]⟩],
   [⟨27835994160, ![1, 2, 1, 1, 0]⟩,
    ⟨7960155840, ![3, 0, 1, 1, 0]⟩,
    ⟨7960155840, ![3, 1, 0, 0, 1]⟩],
   [⟨37459927440, ![1, 1, 2, 1, 0]⟩,
    ⟨7960155840, ![3, 1, 0, 1, 0]⟩],
   [⟨4532426370, ![1, 1, 2, 1, 1]⟩,
    ⟨515062080, ![1, 2, 1, 1, 0]⟩],
   [⟨83757420360, ![0, 0, 2, 0, 1]⟩,
    ⟨2987868240, ![0, 1, 0, 0, 1]⟩,
    ⟨86236601265, ![0, 1, 1, 0, 1]⟩,
    ⟨6582207840, ![2, 0, 1, 1, 0]⟩,
    ⟨6944427360, ![2, 1, 1, 1, 0]⟩],
   [⟨143584767040, ![0, 0, 0, 2, 0]⟩,
    ⟨4195845680, ![0, 0, 1, 2, 0]⟩,
    ⟨9056923200, ![0, 0, 1, 3, 0]⟩,
    ⟨4811966640, ![0, 0, 2, 2, 0]⟩,
    ⟨4195845680, ![0, 1, 0, 2, 0]⟩,
    ⟨9056923200, ![0, 1, 0, 3, 0]⟩,
    ⟨58081392928, ![0, 1, 1, 1, 0]⟩,
    ⟨26675156835, ![0, 1, 1, 1, 1]⟩,
    ⟨28446611670, ![0, 1, 1, 2, 1]⟩,
    ⟨4811966640, ![0, 2, 0, 2, 0]⟩,
    ⟨25338238380, ![1, 0, 0, 1, 1]⟩,
    ⟨72260453200, ![2, 0, 0, 2, 0]⟩,
    ⟨6842514180, ![2, 0, 2, 1, 1]⟩,
    ⟨4811966640, ![2, 0, 2, 2, 0]⟩,
    ⟨26455777920, ![2, 1, 1, 1, 0]⟩,
    ⟨9430769340, ![2, 2, 0, 1, 1]⟩,
    ⟨4811966640, ![2, 2, 0, 2, 0]⟩,
    ⟨515062080, ![4, 0, 0, 2, 0]⟩],
   [⟨201602201580, ![0, 0, 1, 0, 1]⟩,
    ⟨130033735520, ![0, 0, 2, 1, 0]⟩,
    ⟨20198217060, ![0, 0, 2, 1, 1]⟩,
    ⟨9056923200, ![0, 0, 2, 2, 0]⟩,
    ⟨56707794000, ![0, 0, 3, 0, 0]⟩,
    ⟨42465058020, ![0, 0, 3, 0, 1]⟩,
    ⟨4811966640, ![0, 0, 3, 1, 0]⟩,
    ⟨201602201580, ![0, 1, 0, 0, 1]⟩,
    ⟨200787404480, ![0, 1, 1, 1, 0]⟩,
    ⟨149607685530, ![0, 1, 1, 1, 1]⟩,
    ⟨11515140000, ![0, 1, 1, 2, 0]⟩,
    ⟨84639915568, ![0, 1, 2, 0, 0]⟩,
    ⟨172593516375, ![0, 1, 2, 0, 1]⟩,
    ⟨96717900240, ![0, 1, 2, 1, 0]⟩,
    ⟨48644828730, ![0, 1, 2, 1, 1]⟩,
    ⟨70906511520, ![0, 1, 3, 0, 0]⟩,
    ⟨56428253730, ![0, 1, 3, 0, 1]⟩,
    ⟨130033735520, ![0, 2, 0, 1, 0]⟩,
    ⟨20198217060, ![0, 2, 0, 1, 1]⟩,
    ⟨9056923200, ![0, 2, 0, 2, 0]⟩,
    ⟨85092508592, ![0, 2, 1, 0, 0]⟩,
    ⟨172593516375, ![0, 2, 1, 0, 1]⟩,
    ⟨96717900240, ![0, 2, 1, 1, 0]⟩,
    ⟨48644828730, ![0, 2, 1, 1, 1]⟩,
    ⟨29628986400, ![0, 2, 2, 1, 0]⟩,
    ⟨56707794000, ![0, 3, 0, 0, 0]⟩,
    ⟨42465058020, ![0, 3, 0, 0, 1]⟩,
    ⟨4811966640, ![0, 3, 0, 1, 0]⟩,
    ⟨71359104544, ![0, 3, 1, 0, 0]⟩,
    ⟨56428253730, ![0, 3, 1, 0, 1]⟩,
    ⟨170444495520, ![1, 0, 1, 0, 1]⟩,
    ⟨78079789840, ![1, 0, 2, 1, 0]⟩,
    ⟨9430769340, ![1, 0, 3, 0, 1]⟩,
    ⟨4811966640, ![1, 0, 3, 1, 0]⟩,
    ⟨170444495520, ![1, 1, 0, 0, 1]⟩,
    ⟨172140857200, ![1, 1, 1, 1, 0]⟩,
    ⟨29628986400, ![1, 1, 1, 2, 0]⟩,
    ⟨38210799000, ![1, 1, 2, 0, 1]⟩,
    ⟨78079789840, ![1, 2, 0, 1, 0]⟩,
    ⟨33034288680, ![1, 2, 1, 0, 1]⟩,
    ⟨9623933280, ![1, 2, 1, 1, 0]⟩,
    ⟨9430769340, ![1, 3, 0, 0, 1]⟩,
    ⟨4811966640, ![1, 3, 0, 1, 0]⟩,
    ⟨43696955120, ![2, 0, 2, 1, 0]⟩,
    ⟨73957617760, ![2, 1, 1, 1, 0]⟩,
    ⟨43696955120, ![2, 2, 0, 1, 0]⟩,
    ⟨36476182080, ![3, 0, 1, 0, 1]⟩,
    ⟨515062080, ![3, 0, 1, 1, 0]⟩,
    ⟨28516026240, ![3, 1, 0, 0, 1]⟩,
    ⟨515062080, ![3, 1, 0, 1, 0]⟩],
   [⟨13963195710, ![0, 1, 3, 0, 1]⟩],
   [⟨13963195710, ![0, 3, 1, 0, 1]⟩],
   [⟨35666935200, ![0, 0, 0, 1, 0]⟩,
    ⟨35666935200, ![0, 0, 0, 2, 0]⟩,
    ⟨22721938200, ![0, 0, 1, 0, 0]⟩,
    ⟨22721938200, ![0, 1, 0, 0, 0]⟩,
    ⟨126803149200, ![0, 1, 1, 0, 0]⟩,
    ⟨7960155840, ![1, 0, 0, 1, 0]⟩,
    ⟨7960155840, ![1, 0, 0, 2, 0]⟩,
    ⟨25238332080, ![1, 0, 1, 0, 0]⟩,
    ⟨25238332080, ![1, 1, 0, 0, 0]⟩,
    ⟨17980560000, ![2, 0, 0, 0, 0]⟩,
    ⟨17980560000, ![2, 0, 0, 1, 0]⟩,
    ⟨15732990000, ![2, 0, 1, 0, 0]⟩,
    ⟨15732990000, ![2, 1, 0, 0, 0]⟩],
   [⟨246430735200, ![0, 0, 0, 0, 0]⟩],
   [⟨246430735200, ![0, 0, 0, 0, 0]⟩],
   [⟨13485420000, ![1, 0, 1, 0, 1]⟩,
    ⟨13485420000, ![1, 1, 0, 0, 1]⟩,
    ⟨61901835840, ![1, 1, 1, 0, 1]⟩,
    ⟨56001928320, ![1, 1, 1, 1, 0]⟩,
    ⟨2247570000, ![2, 0, 1, 0, 1]⟩,
    ⟨13485420000, ![2, 0, 1, 1, 1]⟩,
    ⟨2247570000, ![2, 1, 0, 0, 1]⟩,
    ⟨13485420000, ![2, 1, 0, 1, 1]⟩],
   [⟨279667440, ![0, 0, 1, 0, 0]⟩],
   [⟨1164564960, ![0, 0, 1, 0, 0]⟩],
   [⟨279667440, ![0, 1, 0, 0, 0]⟩],
   [⟨1164564960, ![0, 1, 0, 0, 0]⟩],
   [⟨7400820960, ![0, 0, 1, 0, 0]⟩,
    ⟨7400820960, ![0, 1, 0, 0, 0]⟩],
   [⟨2607090720, ![0, 0, 1, 0, 0]⟩,
    ⟨2607090720, ![0, 1, 0, 0, 0]⟩],
   [⟨9430769340, ![0, 0, 2, 0, 1]⟩,
    ⟨9430769340, ![0, 2, 0, 0, 1]⟩],
   [⟨157534630864, ![0, 1, 1, 0, 0]⟩,
    ⟨77274037485, ![0, 1, 1, 0, 1]⟩,
    ⟨39680821440, ![0, 1, 2, 0, 0]⟩,
    ⟨40345029000, ![0, 1, 2, 0, 1]⟩,
    ⟨19010684160, ![0, 1, 3, 0, 0]⟩,
    ⟨29628986400, ![0, 2, 1, 1, 1]⟩,
    ⟨32432550176, ![0, 3, 1, 0, 0]⟩,
    ⟨28501862310, ![0, 3, 1, 0, 1]⟩,
    ⟨37504882480, ![2, 0, 1, 1, 0]⟩],
   [⟨157987223888, ![0, 1, 1, 0, 0]⟩,
    ⟨67622370795, ![0, 1, 1, 0, 1]⟩,
    ⟨29628986400, ![0, 1, 2, 1, 1]⟩,
    ⟨32885143200, ![0, 1, 3, 0, 0]⟩,
    ⟨28501862310, ![0, 1, 3, 0, 1]⟩,
    ⟨38775635392, ![0, 2, 1, 0, 0]⟩,
    ⟨40345029000, ![0, 2, 1, 0, 1]⟩,
    ⟨19463277184, ![0, 3, 1, 0, 0]⟩,
    ⟨37504882480, ![2, 1, 0, 1, 0]⟩]],
   [[⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩], [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩], [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩]],
   0, ![4, 5, 5, 3, 2], 51⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 160000000 in
private theorem checked1 : CompactFiveThreshold.checkTranslated 0 tables1 strict1 certificate1 = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem row_1 (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (axes 37 i)) < -expectation (weight U) exceptional)
    (hbound : 1 ≤ x 0) : 0 < SectionBudget.evaluate x (polynomial (terms 37)) := by
  have h6 : 0 < generator6.value x :=
    lift_pos U 0 (FourSectionData.axes 14) (axes 37) faceMap37_6
      (by decide +kernel) (by decide +kernel) divisor6 divisor6_pos x hx hc
  have h7 : 0 ≤ generator7.value x :=
    differenceSquare_nonneg x 0 1 (1) (1)
  have h8 : 0 ≤ generator8.value x :=
    differenceSquare_nonneg x 2 3 (1) (1)
  have h9 : 0 ≤ generator9.value x :=
    dcf_nonneg U (axes 37) 0 costMap37_9 (by decide +kernel) x hx hc
  have h10 : 0 ≤ generator10.value x :=
    dcf_nonneg U (axes 37) 6 costMap37_10 (by decide +kernel) x hx hc
  have h15 : 0 ≤ generator15.value x :=
    differenceSquare_nonneg x 0 2 (1) (1)
  have h17 : 0 ≤ generator17.value x :=
    differenceSquare_nonneg x 1 3 (1) (1)
  have h82 : 0 ≤ generator82.value x :=
    differenceSquare_nonneg x 1 2 (1) (1)
  have h83 : 0 ≤ value x table83 := by rw [scalar83_value]; exact FiveFractionalBudget.merged_nonneg U 2 (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)
  have h84 : 0 < value x table84 := by rw [scalar84_value]; exact (FiveFractionalBudget.shifted_pos U (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)).1
  have h85 : 0 < value x table85 := by rw [scalar85_value]; exact (FiveFractionalBudget.shifted_pos U (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)).2
  have h86 : 0 < generator86.value x :=
    lift_pos U 0 (TripleSectionData.axes 13) (axes 37) faceMap37_86
      (by decide +kernel) (by decide +kernel) divisor86 divisor86_pos x hx hc
  have h87 : 0 < generator87.value x :=
    lift_pos U 0 (FourSectionData.axes 28) (axes 37) faceMap37_87
      (by decide +kernel) (by decide +kernel) divisor87 divisor87_pos x hx hc
  have h88 : 0 < generator88.value x :=
    lift_pos U 6 (FourSectionData.axes 28) (axes 37) faceMap37_88
      (by decide +kernel) (by decide +kernel) divisor88 divisor88_pos x hx hc
  have h89 : 0 ≤ generator89.value x :=
    differenceSquare_nonneg x 0 3 (1) (1)
  have h90 : 0 ≤ value x table90 := by rw [scalar90_value]; exact FiveFractionalBudget.fractional_nonneg U 0 false (n := 1) (k := 3) (by norm_num) (by norm_num) (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)
  have h91 : 0 ≤ value x table91 := by rw [scalar91_value]; exact FiveFractionalBudget.fractional_nonneg U 0 true (n := 2) (k := 3) (by norm_num) (by norm_num) (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)
  have h92 : 0 ≤ value x table92 := by rw [scalar92_value]; exact FiveFractionalBudget.fractional_nonneg U 1 false (n := 1) (k := 3) (by norm_num) (by norm_num) (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)
  have h93 : 0 ≤ value x table93 := by rw [scalar93_value]; exact FiveFractionalBudget.fractional_nonneg U 1 true (n := 2) (k := 3) (by norm_num) (by norm_num) (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)
  have h94 : 0 ≤ value x table94 := by rw [scalar94_value]; exact FiveFractionalBudget.fractional_nonneg U 2 false (n := 1) (k := 2) (by norm_num) (by norm_num) (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)
  have h95 : 0 ≤ value x table95 := by rw [scalar95_value]; exact FiveFractionalBudget.fractional_nonneg U 2 true (n := 2) (k := 3) (by norm_num) (by norm_num) (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)
  have h96 : 0 < generator96.value x := by
    let y := Function.update x 0 1
    obtain ⟨hy,hcost⟩ := decrease_budget U (axes 37) 0 x hx zero_le_one hbound hc
    rw [generator96, replace_value, constant_value, Int.cast_one]
    exact lift_pos U 0 (FourSectionData.axes 14) (axes 37) faceMap37_6
      (by decide +kernel) (by decide +kernel) divisor6 divisor6_pos y hy hcost
  have h97 : 0 < generator97.value x := by
    let y := Function.update x 0 1
    obtain ⟨hy,hcost⟩ := decrease_budget U (axes 37) 0 x hx zero_le_one hbound hc
    rw [generator97, replace_value, constant_value, Int.cast_one]
    change 0 < value y table84
    exact by rw [scalar84_value]; exact (FiveFractionalBudget.shifted_pos U (hy 0) (hy 1) (hy 2) (hy 3) (hy 4) (scalar_budget U y hcost)).1
  have h98 : 0 < generator98.value x := by
    let y := Function.update x 0 1
    obtain ⟨hy,hcost⟩ := decrease_budget U (axes 37) 0 x hx zero_le_one hbound hc
    rw [generator98, replace_value, constant_value, Int.cast_one]
    change 0 < value y table85
    exact by rw [scalar85_value]; exact (FiveFractionalBudget.shifted_pos U (hy 0) (hy 1) (hy 2) (hy 3) (hy 4) (scalar_budget U y hcost)).2
  have hg (i : Fin 23) : 0 ≤ value x (tables1 i) := by
    fin_cases i
    · change 0 ≤ value x table7
      rw [generator7_value]
      exact h7
    · change 0 ≤ value x table8
      rw [generator8_value]
      exact h8
    · change 0 ≤ value x table9
      rw [generator9_value]
      exact h9
    · change 0 ≤ value x table10
      rw [generator10_value]
      exact h10
    · change 0 ≤ value x table15
      rw [generator15_value]
      exact h15
    · change 0 ≤ value x table17
      rw [generator17_value]
      exact h17
    · change 0 ≤ value x table82
      rw [generator82_value]
      exact h82
    · exact h83
    · exact h84.le
    · exact h85.le
    · change 0 ≤ value x table86
      rw [generator86_value]
      exact h86.le
    · change 0 ≤ value x table87
      rw [generator87_value]
      exact h87.le
    · change 0 ≤ value x table88
      rw [generator88_value]
      exact h88.le
    · change 0 ≤ value x table89
      rw [generator89_value]
      exact h89
    · exact h90
    · exact h91
    · exact h92
    · exact h93
    · exact h94
    · exact h95
    · change 0 ≤ value x table96
      rw [generator96_value]
      exact h96.le
    · change 0 ≤ value x table97
      rw [generator97_value]
      exact h97.le
    · change 0 ≤ value x table98
      rw [generator98_value]
      exact h98.le
  have hs (i : Fin 23) (hi : strict1 i = true) : 0 < value x (tables1 i) := by
    fin_cases i
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · exact h84
    · exact h85
    · change 0 < value x table86
      rw [generator86_value]
      exact h86
    · change 0 < value x table87
      rw [generator87_value]
      exact h87
    · change 0 < value x table88
      rw [generator88_value]
      exact h88
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change false = true at hi
      cases hi
    · change 0 < value x table96
      rw [generator96_value]
      exact h96
    · change 0 < value x table97
      rw [generator97_value]
      exact h97
    · change 0 < value x table98
      rw [generator98_value]
      exact h98
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact CompactFiveThreshold.translated_pos 0 tables1 strict1 certificate1
    checked1 x hx hbound hg hs

theorem evaluate_pos : PositiveOnBudget (axes 37) (terms 37) := by
  intro U x hx hc
  rcases lt_or_ge (x 0) 1 with h | h
  · exact row_0 U x hx hc h
  · exact row_1 U x hx hc h

end OMA.MDO4.CompactFiveFractional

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

namespace OMA.MDO4.FivePrincipalBernstein

open scoped BigOperators Matrix

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open SectionPolynomial (Term value value_nonneg polynomial)

open FiveSectionData (axes terms)

variable {R : Type*} [CommRing R]

private def delta (a d f : R) : R := (1+d)*(1+f)+a*(1-d*f)

private def joint (a c d : R) : R := c+d-a*c*d

private def psi (a d f : R) : R :=
  (a^2+a+1)*(d+f)+1+a+(1+a-2*a^2)*d*f

private def base (a c d f u : R) : R :=
  let W := 1+c+d
  let L₀ := (2-u)*c^2*(1+f)+c*d*(1+f)+(3-u)*c*f+(2+u-u^2)*c+
    (u^2-2*u+2)*d*f+d+f+2*u-u^2
  let L₁ := c*(1+f)*(1-d)+u*d*f+(2-u)*(d+f)+u
  let L₂ := c*(d^2*f-d*f+d+f)+(1+d)*(d+f-2*d*f)
  W*L₀+a*(1+c)*W*L₁+a^2*(1+c)*L₂

private def remainderTerms : Fin 4 → List (Term 4) := ![
  [
    ⟨12, ![0, 0, 0, 0]⟩,
    ⟨12, ![0, 1, 0, 0]⟩,
    ⟨24, ![1, 0, 0, 0]⟩,
    ⟨12, ![1, 0, 0, 1]⟩,
    ⟨12, ![1, 0, 1, 0]⟩,
    ⟨24, ![1, 1, 0, 0]⟩,
    ⟨12, ![2, 0, 0, 0]⟩,
    ⟨24, ![2, 0, 0, 1]⟩,
    ⟨24, ![2, 0, 1, 0]⟩,
    ⟨12, ![2, 1, 0, 0]⟩,
    ⟨12, ![3, 0, 0, 1]⟩,
    ⟨12, ![3, 0, 1, 0]⟩
  ],
  [
    ⟨36, ![0, 0, 0, 0]⟩,
    ⟨12, ![0, 0, 0, 1]⟩,
    ⟨24, ![0, 0, 1, 0]⟩,
    ⟨60, ![0, 1, 0, 0]⟩,
    ⟨12, ![0, 1, 0, 1]⟩,
    ⟨24, ![0, 1, 1, 0]⟩,
    ⟨24, ![0, 2, 0, 0]⟩,
    ⟨78, ![1, 0, 0, 0]⟩,
    ⟨42, ![1, 0, 0, 1]⟩,
    ⟨66, ![1, 0, 1, 0]⟩,
    ⟨30, ![1, 0, 1, 1]⟩,
    ⟨12, ![1, 0, 2, 0]⟩,
    ⟨132, ![1, 1, 0, 0]⟩,
    ⟨48, ![1, 1, 0, 1]⟩,
    ⟨48, ![1, 1, 1, 0]⟩,
    ⟨48, ![1, 2, 0, 0]⟩,
    ⟨42, ![2, 0, 0, 0]⟩,
    ⟨78, ![2, 0, 0, 1]⟩,
    ⟨90, ![2, 0, 1, 0]⟩,
    ⟨18, ![2, 0, 1, 1]⟩,
    ⟨24, ![2, 0, 2, 0]⟩,
    ⟨72, ![2, 1, 0, 0]⟩,
    ⟨60, ![2, 1, 0, 1]⟩,
    ⟨48, ![2, 1, 1, 0]⟩,
    ⟨24, ![2, 2, 0, 0]⟩,
    ⟨42, ![3, 0, 0, 1]⟩,
    ⟨42, ![3, 0, 1, 0]⟩,
    ⟨12, ![3, 0, 2, 0]⟩,
    ⟨24, ![3, 1, 0, 1]⟩,
    ⟨24, ![3, 1, 1, 0]⟩
  ],
  [
    ⟨36, ![0, 0, 0, 0]⟩,
    ⟨24, ![0, 0, 0, 1]⟩,
    ⟨48, ![0, 0, 1, 0]⟩,
    ⟨24, ![0, 0, 1, 1]⟩,
    ⟨12, ![0, 0, 2, 0]⟩,
    ⟨84, ![0, 1, 0, 0]⟩,
    ⟨48, ![0, 1, 0, 1]⟩,
    ⟨72, ![0, 1, 1, 0]⟩,
    ⟨24, ![0, 1, 1, 1]⟩,
    ⟨12, ![0, 1, 2, 0]⟩,
    ⟨60, ![0, 2, 0, 0]⟩,
    ⟨24, ![0, 2, 0, 1]⟩,
    ⟨24, ![0, 2, 1, 0]⟩,
    ⟨12, ![0, 3, 0, 0]⟩,
    ⟨84, ![1, 0, 0, 0]⟩,
    ⟨48, ![1, 0, 0, 1]⟩,
    ⟨84, ![1, 0, 1, 0]⟩,
    ⟨36, ![1, 0, 1, 1]⟩,
    ⟨12, ![1, 0, 2, 0]⟩,
    ⟨216, ![1, 1, 0, 0]⟩,
    ⟨120, ![1, 1, 0, 1]⟩,
    ⟨144, ![1, 1, 1, 0]⟩,
    ⟨60, ![1, 1, 1, 1]⟩,
    ⟨12, ![1, 1, 2, 0]⟩,
    ⟨144, ![1, 2, 0, 0]⟩,
    ⟨60, ![1, 2, 0, 1]⟩,
    ⟨36, ![1, 2, 1, 0]⟩,
    ⟨24, ![1, 3, 0, 0]⟩,
    ⟨48, ![2, 0, 0, 0]⟩,
    ⟨84, ![2, 0, 0, 1]⟩,
    ⟨96, ![2, 0, 1, 0]⟩,
    ⟨36, ![2, 0, 1, 1]⟩,
    ⟨48, ![2, 0, 2, 0]⟩,
    ⟨132, ![2, 1, 0, 0]⟩,
    ⟨144, ![2, 1, 0, 1]⟩,
    ⟨120, ![2, 1, 1, 0]⟩,
    ⟨12, ![2, 1, 1, 1]⟩,
    ⟨12, ![2, 1, 2, 0]⟩,
    ⟨84, ![2, 2, 0, 0]⟩,
    ⟨48, ![2, 2, 0, 1]⟩,
    ⟨12, ![2, 2, 1, 0]⟩,
    ⟨12, ![2, 3, 0, 0]⟩,
    ⟨48, ![3, 0, 0, 1]⟩,
    ⟨48, ![3, 0, 1, 0]⟩,
    ⟨24, ![3, 0, 2, 0]⟩,
    ⟨60, ![3, 1, 0, 1]⟩,
    ⟨60, ![3, 1, 1, 0]⟩,
    ⟨12, ![3, 1, 2, 0]⟩,
    ⟨12, ![3, 2, 0, 1]⟩,
    ⟨12, ![3, 2, 1, 0]⟩
  ],
  [
    ⟨12, ![0, 0, 0, 0]⟩,
    ⟨12, ![0, 0, 0, 1]⟩,
    ⟨16, ![0, 0, 1, 0]⟩,
    ⟨16, ![0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0]⟩,
    ⟨36, ![0, 1, 0, 0]⟩,
    ⟨36, ![0, 1, 0, 1]⟩,
    ⟨33, ![0, 1, 1, 0]⟩,
    ⟨36, ![0, 1, 1, 1]⟩,
    ⟨28, ![0, 2, 0, 0]⟩,
    ⟨28, ![0, 2, 0, 1]⟩,
    ⟨16, ![0, 2, 1, 0]⟩,
    ⟨16, ![0, 2, 1, 1]⟩,
    ⟨12, ![0, 3, 0, 0]⟩,
    ⟨12, ![0, 3, 0, 1]⟩,
    ⟨30, ![1, 0, 0, 0]⟩,
    ⟨18, ![1, 0, 0, 1]⟩,
    ⟨34, ![1, 0, 1, 0]⟩,
    ⟨10, ![1, 0, 1, 1]⟩,
    ⟨1, ![1, 0, 2, 0]⟩,
    ⟨129, ![1, 1, 0, 0]⟩,
    ⟨93, ![1, 1, 0, 1]⟩,
    ⟨108, ![1, 1, 1, 0]⟩,
    ⟨66, ![1, 1, 1, 1]⟩,
    ⟨120, ![1, 2, 0, 0]⟩,
    ⟨84, ![1, 2, 0, 1]⟩,
    ⟨24, ![1, 2, 1, 0]⟩,
    ⟨24, ![1, 2, 1, 1]⟩,
    ⟨24, ![1, 3, 0, 0]⟩,
    ⟨24, ![1, 3, 0, 1]⟩,
    ⟨18, ![2, 0, 0, 0]⟩,
    ⟨30, ![2, 0, 0, 1]⟩,
    ⟨42, ![2, 0, 1, 0]⟩,
    ⟨10, ![2, 0, 1, 1]⟩,
    ⟨16, ![2, 0, 2, 0]⟩,
    ⟨93, ![2, 1, 0, 0]⟩,
    ⟨105, ![2, 1, 0, 1]⟩,
    ⟨87, ![2, 1, 1, 0]⟩,
    ⟨14, ![2, 1, 1, 1]⟩,
    ⟨92, ![2, 2, 0, 0]⟩,
    ⟨68, ![2, 2, 0, 1]⟩,
    ⟨24, ![2, 3, 0, 0]⟩,
    ⟨12, ![2, 3, 0, 1]⟩,
    ⟨18, ![3, 0, 0, 1]⟩,
    ⟨18, ![3, 0, 1, 0]⟩,
    ⟨12, ![3, 0, 2, 0]⟩,
    ⟨45, ![3, 1, 0, 1]⟩,
    ⟨45, ![3, 1, 1, 0]⟩,
    ⟨18, ![3, 1, 2, 0]⟩,
    ⟨20, ![3, 2, 0, 1]⟩,
    ⟨20, ![3, 2, 1, 0]⟩
  ]
]

def bernsteinRow (j : Fin 5) (a c d f : R) : R :=
  let r (j : Fin 4) := value (![a,c,d,f] : Fin 4 → R) (remainderTerms j)
  let Δ := delta a d f
  let J := joint a c d
  let Ψ := psi a d f
  match j.val with
  | 0 => r 0
  | 1 => r 1+6*a*Ψ
  | 2 => r 2+12*a*d*Δ+(24*a+12*a*d+12*a*c)*Ψ
  | 3 => r 3+3*c*d*Δ+(3*d+3*a*d+12*a*c*d+12*a*c^2+4*a^2*c*f)*J+
      (8*d+9*c*d+8*c^2+30*a+24*a*d+27*a*c+6*a*c*d+4*a*c^2)*Ψ+
      4*d^2*f*(1-a)^2
  | _ => 12*a*base a c d f 1

private theorem vector_four {T : Type*} (a c d f : T) :
    let x : Fin 4 → T := ![a,c,d,f]
    x 0 = a ∧ x 1 = c ∧ x 2 = d ∧ x 3 = f := ⟨rfl, rfl, rfl, rfl⟩

private theorem powers_four (a b c d : ℕ) :
    let p : Fin 4 → ℕ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.elim0 : Fin 0 → ℕ))))
    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d := ⟨rfl, rfl, rfl, rfl⟩

def bernsteinDonor (j : Fin 3) : SectionExpression.Expr 4 :=
  open FiveChamberCertificate FiveChamberCoordinates in
  let a : SectionExpression.Expr 4 := coordinate 0
  let c : SectionExpression.Expr 4 := coordinate 1
  let d : SectionExpression.Expr 4 := coordinate 2
  let f : SectionExpression.Expr 4 := coordinate 3
  let one := constant 1
  let df := SectionExpression.Expr.mul d f
  let Δ := SectionExpression.Expr.add (.mul (.add one d) (.add one f)) (.mul a (sub one df))
  let J := sub (.add c d) (.mul (.mul a c) d)
  let a2 := power a 2
  let c2 := power c 2
  let Ψ := SectionExpression.Expr.add (.add (.mul (.add (.add a2 a) one) (.add d f)) (.add one a))
    (.mul (sub (.add one a) (scale 2 a2)) df)
  match j.val with
  | 0 => .add (.add (.table (remainderTerms 2)) (scale 12 (.mul (.mul a d) Δ)))
      (.mul (scale 12 (.mul a (.add (constant 2) (.add d c)))) Ψ)
  | 1 =>
    let aJ := SectionExpression.Expr.add (.add (scale 3 (.mul (.add one a) d))
      (scale 12 (.mul (.mul a c) (.add d c)))) (scale 4 (.mul (.mul a2 c) f))
    let aΨ : SectionExpression.Expr 4 :=
      .table [⟨8, ![0,0,1,0]⟩, ⟨9, ![0,1,1,0]⟩, ⟨8, ![0,2,0,0]⟩,
                ⟨30, ![1,0,0,0]⟩, ⟨24, ![1,0,1,0]⟩, ⟨27, ![1,1,0,0]⟩,
                ⟨6, ![1,1,1,0]⟩, ⟨4, ![1,2,0,0]⟩]
    .add (.add (.add (.add (.table (remainderTerms 3)) (scale 3 (.mul (.mul c d) Δ)))
      (.mul aJ J)) (.mul aΨ Ψ)) (scale 4 (.mul (.mul (power d 2) f) (power (sub one a) 2)))
  | _ =>
    let W := SectionExpression.Expr.add (.add one c) d
    let L₀ := SectionExpression.Expr.add (.mul (.add c2 (.mul c d)) (.add one f))
      (.table [⟨2, ![0,1,0,1]⟩, ⟨2, ![0,1,0,0]⟩, ⟨1, ![0,0,1,1]⟩,
                ⟨1, ![0,0,1,0]⟩, ⟨1, ![0,0,0,1]⟩, ⟨1, ![0,0,0,0]⟩])
    let L₁ := SectionExpression.Expr.add (.mul (.mul c (.add one f)) (sub one d))
      (.mul (.add one d) (.add one f))
    let L₂ := SectionExpression.Expr.add (.mul c (.add (sub (.mul d df) df) (.add d f)))
      (.mul (.add one d) (sub (.add d f) (scale 2 df)))
    scale 12 (.mul a (.add (.add (.mul W L₀) (.mul (.mul (.mul a (.add one c)) W) L₁))
      (.mul (.mul a2 (.add one c)) L₂)))

set_option maxRecDepth 10000 in
theorem bernsteinDonor_value (j : Fin 3) (a c d f : ℝ) :
    (bernsteinDonor j).value ![a,c,d,f] = bernsteinRow ⟨j.val+2, by omega⟩ a c d f := by
  fin_cases j <;>
    simp only [bernsteinDonor, bernsteinRow, SectionExpression.Expr.value,
      FiveChamberCertificate.constant_value, FiveChamberCertificate.coordinate_value,
      FiveChamberCertificate.sub_value, FiveChamberCertificate.scale_value,
      FiveChamberCoordinates.power_value, Nat.reduceAdd, delta, joint, psi, base] <;>
    norm_num [value, Fin.prod_univ_four, vector_four, powers_four, delta, joint, psi, base] <;> ring

private theorem remainder_checked : ∀ j : Fin 4,
    (remainderTerms j).all (fun t => decide (0 ≤ t.coefficient)) = true := by decide +kernel

private theorem remainder_nonneg (j : Fin 4) (a c d f : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f) :
    0 ≤ value (![a,c,d,f] : Fin 4 → ℝ) (remainderTerms j) := by
  have hx (i : Fin 4) : 0 ≤ (![a,c,d,f] : Fin 4 → ℝ) i := by
    fin_cases i
    · exact ha
    · exact hc
    · exact hd
    · exact hf
  exact value_nonneg _ hx _ (by simpa only [List.all_eq_true, decide_eq_true_eq] using remainder_checked j)

private theorem base_face (a c d f : ℝ) :
    base a c d f 1 = (1+c)*FourAxisFactors.signedFactor 9 a c d f := by
  simp [OMA.MDO4.FourAxisFactors.factoredPolynomial, OMA.MDO4.FourAxisFactors.positiveFactor, OMA.MDO4.FourAxisFactors.signedFactor, OMA.MDO4.FourAxisFactors.threePrincipalsSingleton, OMA.MDO4.FourAxisFactors.twoPrincipalsTwoPairs, OMA.MDO4.FourAxisFactors.shiftedSingletons, OMA.MDO4.FourAxisFactors.singletonTwoPairs, OMA.MDO4.FourAxisFactors.principalTriple, OMA.MDO4.FourAxisFactors.principalSingletonPair, OMA.MDO4.FourAxisFactors.principalTwoPairs, OMA.MDO4.FourAxisFactors.twoSingletonsPair]
  simp only [base]
  ring

private theorem joint_nonneg (U : Unitary4) {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a*ordinaryCost (weight U) 0+c*ordinaryCost (weight U) 3+d*ordinaryCost (weight U) 9 <
      -expectation (weight U) exceptional) : 0 ≤ joint a c d := by
  rcases hc.eq_or_lt with he | hc'
  · simp [joint, ← he, hd]
  rcases hd.eq_or_lt with he | hd'
  · simp [joint, ← he, hc]
  have h₂ : a*ordinaryCost (weight U) 0+c*ordinaryCost (weight U) 3+d*ordinaryCost (weight U) 9 <
      2*CanonicalMatrixBudget.canonicalObstruction (weight U) := by
    unfold CanonicalMatrixBudget.canonicalObstruction
    linarith only [h]
  have hu := CanonicalMatrixBudget.unitary_dcf_reciprocal U a c d ha hc' hd' h₂
  rw [div_add_div _ _ hc'.ne' hd'.ne', lt_div_iff₀ (mul_pos hc' hd')] at hu
  unfold joint
  nlinarith only [hu]

private theorem delta_pos (U : Unitary4) {a d f : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (h : a*ordinaryCost (weight U) 0+d*ordinaryCost (weight U) 9+f*ordinaryCost (weight U) 10 <
      -expectation (weight U) exceptional) : 0 < delta a d f := by
  unfold delta
  apply SpectralOrbit.crossed_pair_cost_pos (A := Real.sqrt (ordinaryCost (weight U) 0))
    (F := Real.sqrt (ordinaryCost (weight U) 9)) (G := Real.sqrt (ordinaryCost (weight U) 10)) ha hd hf
  · simpa only [Real.sq_sqrt (ordinaryCost_nonneg U 0)] using CanonicalCrossedBudget.unitary_dff U
  · simp only [Real.sq_sqrt (ordinaryCost_nonneg U 0), Real.sq_sqrt (ordinaryCost_nonneg U 9),
      Real.sq_sqrt (ordinaryCost_nonneg U 10)]
    unfold CanonicalMatrixBudget.canonicalObstruction
    linarith only [h]

private theorem psi_pos (U : Unitary4) {a d f : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (h : a*ordinaryCost (weight U) 0+d*ordinaryCost (weight U) 9+f*ordinaryCost (weight U) 10 <
      -expectation (weight U) exceptional) : 0 < psi a d f := by
  have H := ThreeAxisPositivity.mixedFactor_pos U 6 a d f ha hd hf h
  change 0 < (a*a+a+1)*(d+f)+a+1-(2*a*a-a-1)*d*f at H
  unfold psi
  nlinarith only [H]

private theorem base_pos (U : Unitary4) {a c d f : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : 0 ≤ f) (h : a*ordinaryCost (weight U) 0+c*ordinaryCost (weight U) 3+
      d*ordinaryCost (weight U) 9+f*ordinaryCost (weight U) 10 <
        -expectation (weight U) exceptional) : 0 < base a c d f 1 := by
  rw [base_face]
  apply mul_pos (by positivity)
  let y : Fin 4 → ℝ := ![a,c,d,f]
  have hy (i : Fin 4) : 0 ≤ y i := by
    fin_cases i
    · exact ha
    · exact hc
    · exact hd
    · exact hf
  apply FourAxisFactors.signedFactor_pos U 9 y hy
  rw [Fin.sum_univ_four]
  exact h

theorem bernsteinRow_nonneg (U : Unitary4) (j : Fin 5) {a c d f : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (h : a*ordinaryCost (weight U) 0+c*ordinaryCost (weight U) 3+
      d*ordinaryCost (weight U) 9+f*ordinaryCost (weight U) 10 <
        -expectation (weight U) exceptional) : 0 ≤ bernsteinRow j a c d f := by
  have hDCF : a*ordinaryCost (weight U) 0+c*ordinaryCost (weight U) 3+
      d*ordinaryCost (weight U) 9 < -expectation (weight U) exceptional := by
    linarith only [h, mul_nonneg hf (ordinaryCost_nonneg U 10)]
  have hDFF : a*ordinaryCost (weight U) 0+d*ordinaryCost (weight U) 9+
      f*ordinaryCost (weight U) 10 < -expectation (weight U) exceptional := by
    linarith only [h, mul_nonneg hc (ordinaryCost_nonneg U 3)]
  have hΔ := (delta_pos U ha hd hf hDFF).le
  have hJ := joint_nonneg U ha hc hd hDCF
  have hΨ := (psi_pos U ha hd hf hDFF).le
  have hbase := (base_pos U ha hc hd hf h).le
  have hR₀ := remainder_nonneg 0 a c d f ha hc hd hf
  have hR₁ := remainder_nonneg 1 a c d f ha hc hd hf
  have hR₂ := remainder_nonneg 2 a c d f ha hc hd hf
  have hR₃ := remainder_nonneg 3 a c d f ha hc hd hf
  fin_cases j <;> simp only [bernsteinRow] <;> positivity

end OMA.MDO4.FivePrincipalBernstein

namespace OMA.MDO4.SixTwoSingletonCosts

open SpectralOrbit (Unitary4 crossed_pair_cost_pos)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)

open CanonicalMatrixBudget (canonicalObstruction)

private theorem clip_bound {τ A F G X : ℝ} (hF : 0 ≤ F) (hX : 0 ≤ X)
    (hpair : 2*τ ≤ A^2+2*A*(F+G)+2*F*G) (hsingle : τ ≤ A*(X+F)) :
    2*τ ≤ A^2+2*A*(F+min G X)+2*F*min G X := by
  rcases le_total G X with h | h
  · rwa [min_eq_left h]
  · rw [min_eq_right h]
    nlinarith only [hsingle, sq_nonneg A, mul_nonneg hF hX]

theorem shifted_dff_pos (U : Unitary4) (first second : Bool) {a c d f g : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hcost : let m := ordinaryCost (weight U)
      a*m 0+c*m 3+d*m 4+f*m 9+g*m 10 < -expectation (weight U) exceptional) :
    let H := g+(if first then c else 0)+(if second then d else 0)
    0 < (1+f)*(1+H)+a*(1-f*H) ∧
    0 < (a^2+a+1)*(f+H)+1+a+(1+a-2*a^2)*f*H := by
  let m := ordinaryCost (weight U)
  let τ := canonicalObstruction (weight U)
  let A := Real.sqrt (m 0)
  let X := Real.sqrt (m 3)
  let Y := Real.sqrt (m 4)
  let F := Real.sqrt (m 9)
  let G := Real.sqrt (m 10)
  let T := if first then min G X else G
  let Z := if second then min T Y else T
  let H := g+(if first then c else 0)+(if second then d else 0)
  have hm (i : Fin 13) : 0 ≤ m i := ordinaryCost_nonneg U i
  have hA : A^2 = m 0 := Real.sq_sqrt (hm 0)
  have hX : X^2 = m 3 := Real.sq_sqrt (hm 3)
  have hY : Y^2 = m 4 := Real.sq_sqrt (hm 4)
  have hF : F^2 = m 9 := Real.sq_sqrt (hm 9)
  have hG : G^2 = m 10 := Real.sq_sqrt (hm 10)
  have hnX : 0 ≤ X := Real.sqrt_nonneg _
  have hnY : 0 ≤ Y := Real.sqrt_nonneg _
  have hnF : 0 ≤ F := Real.sqrt_nonneg _
  have hnG : 0 ≤ G := Real.sqrt_nonneg _
  have hnT : 0 ≤ T := by
    cases first <;> simp [T,hnG,hnX]
  have hnZ : 0 ≤ Z := by
    cases second <;> simp [Z,hnT,hnY]
  have hTG : T ≤ G := by
    cases first <;> simp [T]
  have hZT : Z ≤ T := by
    cases second <;> simp [Z]
  have hpair : 2*τ ≤ A^2+2*A*(F+G)+2*F*G := by
    rw [hA]
    exact CanonicalCrossedBudget.unitary_dff U
  have hT : 2*τ ≤ A^2+2*A*(F+T)+2*F*T := by
    cases first
    · exact hpair
    · exact clip_bound hnF hnX hpair (CanonicalMatrixBudget.unitary_dcf U)
  have hZ : 2*τ ≤ A^2+2*A*(F+Z)+2*F*Z := by
    cases second
    · exact hT
    · exact clip_bound hnF hnY hT (CanonicalCrossedBudget.unitary_dcf_other_singleton U)
  have hcut (q R : ℝ) (hq : 0 ≤ q) (hqn : Z ≤ R) : q*Z^2 ≤ q*R^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnZ hqn 2) hq
  have hG' : g*Z^2 ≤ g*m 10 := by
    rw [← hG]
    exact hcut g G hg (hZT.trans hTG)
  have hX' : (if first then c else 0)*Z^2 ≤ c*m 3 := by
    cases first
    · simpa using mul_nonneg hc (hm 3)
    · rw [← hX]
      exact hcut c X hc (hZT.trans (min_le_right G X))
  have hY' : (if second then d else 0)*Z^2 ≤ d*m 4 := by
    cases second
    · simpa using mul_nonneg hd (hm 4)
    · rw [← hY]
      exact hcut d Y hd (min_le_right T Y)
  have hτ : -expectation (weight U) exceptional = 2*τ := by
    dsimp [τ, canonicalObstruction]
    ring
  have hcost' : a*A^2+f*F^2+H*Z^2 < 2*τ := by
    rw [hA,hF,← hτ]
    dsimp only [H]
    simp only [add_mul]
    linarith only [hcost,hG',hX',hY']
  have hH : 0 ≤ H := by cases first <;> cases second <;> simp [H] <;> positivity
  have hδ := crossed_pair_cost_pos ha hf hH hZ hcost'
  have hΨ := ThreeAxisPositivity.dff_factor_pos ha hf hH hδ
  refine ⟨hδ,?_⟩
  change 0 < (a^2+a+1)*(f+H)+1+a+(1+a-2*a^2)*f*H
  nlinarith only [hΨ]

end OMA.MDO4.SixTwoSingletonCosts

namespace OMA.MDO4.SixTwoSingletonData

open SectionPolynomial (Term)

def stripped : List (Term 6) := [
  ⟨1, ![0, 0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 0, 0, 1]⟩,
  ⟨2, ![0, 0, 0, 0, 1, 0]⟩,
  ⟨2, ![0, 0, 0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 0, 0, 2, 0]⟩,
  ⟨1, ![0, 0, 0, 0, 2, 1]⟩,
  ⟨3, ![0, 0, 0, 1, 0, 0]⟩,
  ⟨3, ![0, 0, 0, 1, 0, 1]⟩,
  ⟨4, ![0, 0, 0, 1, 1, 0]⟩,
  ⟨4, ![0, 0, 0, 1, 1, 1]⟩,
  ⟨1, ![0, 0, 0, 1, 2, 0]⟩,
  ⟨1, ![0, 0, 0, 1, 2, 1]⟩,
  ⟨3, ![0, 0, 0, 2, 0, 0]⟩,
  ⟨3, ![0, 0, 0, 2, 0, 1]⟩,
  ⟨2, ![0, 0, 0, 2, 1, 0]⟩,
  ⟨2, ![0, 0, 0, 2, 1, 1]⟩,
  ⟨1, ![0, 0, 0, 3, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 3, 0, 1]⟩,
  ⟨3, ![0, 0, 1, 0, 0, 0]⟩,
  ⟨3, ![0, 0, 1, 0, 0, 1]⟩,
  ⟨4, ![0, 0, 1, 0, 1, 0]⟩,
  ⟨4, ![0, 0, 1, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 1, 0, 2, 0]⟩,
  ⟨1, ![0, 0, 1, 0, 2, 1]⟩,
  ⟨9, ![0, 0, 1, 1, 0, 0]⟩,
  ⟨9, ![0, 0, 1, 1, 0, 1]⟩,
  ⟨7, ![0, 0, 1, 1, 1, 0]⟩,
  ⟨7, ![0, 0, 1, 1, 1, 1]⟩,
  ⟨9, ![0, 0, 1, 2, 0, 0]⟩,
  ⟨9, ![0, 0, 1, 2, 0, 1]⟩,
  ⟨2, ![0, 0, 1, 2, 1, 0]⟩,
  ⟨2, ![0, 0, 1, 2, 1, 1]⟩,
  ⟨-1, ![0, 0, 1, 2, 2, 0]⟩,
  ⟨-1, ![0, 0, 1, 2, 2, 1]⟩,
  ⟨3, ![0, 0, 1, 3, 0, 0]⟩,
  ⟨3, ![0, 0, 1, 3, 0, 1]⟩,
  ⟨-1, ![0, 0, 1, 3, 1, 0]⟩,
  ⟨-1, ![0, 0, 1, 3, 1, 1]⟩,
  ⟨3, ![0, 0, 2, 0, 0, 0]⟩,
  ⟨3, ![0, 0, 2, 0, 0, 1]⟩,
  ⟨2, ![0, 0, 2, 0, 1, 0]⟩,
  ⟨2, ![0, 0, 2, 0, 1, 1]⟩,
  ⟨9, ![0, 0, 2, 1, 0, 0]⟩,
  ⟨9, ![0, 0, 2, 1, 0, 1]⟩,
  ⟨2, ![0, 0, 2, 1, 1, 0]⟩,
  ⟨2, ![0, 0, 2, 1, 1, 1]⟩,
  ⟨-1, ![0, 0, 2, 1, 2, 0]⟩,
  ⟨-1, ![0, 0, 2, 1, 2, 1]⟩,
  ⟨9, ![0, 0, 2, 2, 0, 0]⟩,
  ⟨9, ![0, 0, 2, 2, 0, 1]⟩,
  ⟨-2, ![0, 0, 2, 2, 1, 0]⟩,
  ⟨-2, ![0, 0, 2, 2, 1, 1]⟩,
  ⟨-1, ![0, 0, 2, 2, 2, 0]⟩,
  ⟨-1, ![0, 0, 2, 2, 2, 1]⟩,
  ⟨3, ![0, 0, 2, 3, 0, 0]⟩,
  ⟨3, ![0, 0, 2, 3, 0, 1]⟩,
  ⟨-2, ![0, 0, 2, 3, 1, 0]⟩,
  ⟨-2, ![0, 0, 2, 3, 1, 1]⟩,
  ⟨1, ![0, 0, 3, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 3, 0, 0, 1]⟩,
  ⟨3, ![0, 0, 3, 1, 0, 0]⟩,
  ⟨3, ![0, 0, 3, 1, 0, 1]⟩,
  ⟨-1, ![0, 0, 3, 1, 1, 0]⟩,
  ⟨-1, ![0, 0, 3, 1, 1, 1]⟩,
  ⟨3, ![0, 0, 3, 2, 0, 0]⟩,
  ⟨3, ![0, 0, 3, 2, 0, 1]⟩,
  ⟨-2, ![0, 0, 3, 2, 1, 0]⟩,
  ⟨-2, ![0, 0, 3, 2, 1, 1]⟩,
  ⟨1, ![0, 0, 3, 3, 0, 0]⟩,
  ⟨1, ![0, 0, 3, 3, 0, 1]⟩,
  ⟨-1, ![0, 0, 3, 3, 1, 0]⟩,
  ⟨-1, ![0, 0, 3, 3, 1, 1]⟩,
  ⟨1, ![0, 1, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 1, 0, 0, 0, 1]⟩,
  ⟨2, ![0, 1, 0, 0, 1, 0]⟩,
  ⟨2, ![0, 1, 0, 0, 1, 1]⟩,
  ⟨1, ![0, 1, 0, 0, 2, 0]⟩,
  ⟨1, ![0, 1, 0, 0, 2, 1]⟩,
  ⟨3, ![0, 1, 0, 1, 0, 0]⟩,
  ⟨3, ![0, 1, 0, 1, 0, 1]⟩,
  ⟨4, ![0, 1, 0, 1, 1, 0]⟩,
  ⟨4, ![0, 1, 0, 1, 1, 1]⟩,
  ⟨1, ![0, 1, 0, 1, 2, 0]⟩,
  ⟨1, ![0, 1, 0, 1, 2, 1]⟩,
  ⟨3, ![0, 1, 0, 2, 0, 0]⟩,
  ⟨3, ![0, 1, 0, 2, 0, 1]⟩,
  ⟨2, ![0, 1, 0, 2, 1, 0]⟩,
  ⟨2, ![0, 1, 0, 2, 1, 1]⟩,
  ⟨1, ![0, 1, 0, 3, 0, 0]⟩,
  ⟨1, ![0, 1, 0, 3, 0, 1]⟩,
  ⟨3, ![0, 1, 1, 0, 0, 0]⟩,
  ⟨3, ![0, 1, 1, 0, 0, 1]⟩,
  ⟨4, ![0, 1, 1, 0, 1, 0]⟩,
  ⟨4, ![0, 1, 1, 0, 1, 1]⟩,
  ⟨1, ![0, 1, 1, 0, 2, 0]⟩,
  ⟨1, ![0, 1, 1, 0, 2, 1]⟩,
  ⟨9, ![0, 1, 1, 1, 0, 0]⟩,
  ⟨9, ![0, 1, 1, 1, 0, 1]⟩,
  ⟨8, ![0, 1, 1, 1, 1, 0]⟩,
  ⟨8, ![0, 1, 1, 1, 1, 1]⟩,
  ⟨1, ![0, 1, 1, 1, 2, 0]⟩,
  ⟨1, ![0, 1, 1, 1, 2, 1]⟩,
  ⟨9, ![0, 1, 1, 2, 0, 0]⟩,
  ⟨9, ![0, 1, 1, 2, 0, 1]⟩,
  ⟨4, ![0, 1, 1, 2, 1, 0]⟩,
  ⟨4, ![0, 1, 1, 2, 1, 1]⟩,
  ⟨3, ![0, 1, 1, 3, 0, 0]⟩,
  ⟨3, ![0, 1, 1, 3, 0, 1]⟩,
  ⟨3, ![0, 1, 2, 0, 0, 0]⟩,
  ⟨3, ![0, 1, 2, 0, 0, 1]⟩,
  ⟨2, ![0, 1, 2, 0, 1, 0]⟩,
  ⟨2, ![0, 1, 2, 0, 1, 1]⟩,
  ⟨9, ![0, 1, 2, 1, 0, 0]⟩,
  ⟨9, ![0, 1, 2, 1, 0, 1]⟩,
  ⟨4, ![0, 1, 2, 1, 1, 0]⟩,
  ⟨4, ![0, 1, 2, 1, 1, 1]⟩,
  ⟨9, ![0, 1, 2, 2, 0, 0]⟩,
  ⟨9, ![0, 1, 2, 2, 0, 1]⟩,
  ⟨2, ![0, 1, 2, 2, 1, 0]⟩,
  ⟨2, ![0, 1, 2, 2, 1, 1]⟩,
  ⟨3, ![0, 1, 2, 3, 0, 0]⟩,
  ⟨3, ![0, 1, 2, 3, 0, 1]⟩,
  ⟨1, ![0, 1, 3, 0, 0, 0]⟩,
  ⟨1, ![0, 1, 3, 0, 0, 1]⟩,
  ⟨3, ![0, 1, 3, 1, 0, 0]⟩,
  ⟨3, ![0, 1, 3, 1, 0, 1]⟩,
  ⟨3, ![0, 1, 3, 2, 0, 0]⟩,
  ⟨3, ![0, 1, 3, 2, 0, 1]⟩,
  ⟨1, ![0, 1, 3, 3, 0, 0]⟩,
  ⟨1, ![0, 1, 3, 3, 0, 1]⟩,
  ⟨1, ![1, 0, 0, 0, 0, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 0, 1]⟩,
  ⟨2, ![1, 0, 0, 0, 1, 0]⟩,
  ⟨2, ![1, 0, 0, 0, 1, 1]⟩,
  ⟨1, ![1, 0, 0, 0, 2, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 2, 1]⟩,
  ⟨3, ![1, 0, 0, 1, 0, 0]⟩,
  ⟨3, ![1, 0, 0, 1, 0, 1]⟩,
  ⟨3, ![1, 0, 0, 1, 1, 0]⟩,
  ⟨3, ![1, 0, 0, 1, 1, 1]⟩,
  ⟨3, ![1, 0, 0, 2, 0, 0]⟩,
  ⟨3, ![1, 0, 0, 2, 0, 1]⟩,
  ⟨-1, ![1, 0, 0, 2, 2, 0]⟩,
  ⟨-1, ![1, 0, 0, 2, 2, 1]⟩,
  ⟨1, ![1, 0, 0, 3, 0, 0]⟩,
  ⟨1, ![1, 0, 0, 3, 0, 1]⟩,
  ⟨-1, ![1, 0, 0, 3, 1, 0]⟩,
  ⟨-1, ![1, 0, 0, 3, 1, 1]⟩,
  ⟨3, ![1, 0, 1, 0, 0, 0]⟩,
  ⟨3, ![1, 0, 1, 0, 0, 1]⟩,
  ⟨3, ![1, 0, 1, 0, 1, 0]⟩,
  ⟨3, ![1, 0, 1, 0, 1, 1]⟩,
  ⟨8, ![1, 0, 1, 1, 0, 0]⟩,
  ⟨8, ![1, 0, 1, 1, 0, 1]⟩,
  ⟨4, ![1, 0, 1, 1, 1, 0]⟩,
  ⟨4, ![1, 0, 1, 1, 1, 1]⟩,
  ⟨7, ![1, 0, 1, 2, 0, 0]⟩,
  ⟨7, ![1, 0, 1, 2, 0, 1]⟩,
  ⟨-1, ![1, 0, 1, 2, 1, 0]⟩,
  ⟨-1, ![1, 0, 1, 2, 1, 1]⟩,
  ⟨2, ![1, 0, 1, 3, 0, 0]⟩,
  ⟨2, ![1, 0, 1, 3, 0, 1]⟩,
  ⟨-2, ![1, 0, 1, 3, 1, 0]⟩,
  ⟨-2, ![1, 0, 1, 3, 1, 1]⟩,
  ⟨3, ![1, 0, 2, 0, 0, 0]⟩,
  ⟨3, ![1, 0, 2, 0, 0, 1]⟩,
  ⟨-1, ![1, 0, 2, 0, 2, 0]⟩,
  ⟨-1, ![1, 0, 2, 0, 2, 1]⟩,
  ⟨7, ![1, 0, 2, 1, 0, 0]⟩,
  ⟨7, ![1, 0, 2, 1, 0, 1]⟩,
  ⟨-1, ![1, 0, 2, 1, 1, 0]⟩,
  ⟨-1, ![1, 0, 2, 1, 1, 1]⟩,
  ⟨5, ![1, 0, 2, 2, 0, 0]⟩,
  ⟨5, ![1, 0, 2, 2, 0, 1]⟩,
  ⟨-2, ![1, 0, 2, 2, 1, 0]⟩,
  ⟨-2, ![1, 0, 2, 2, 1, 1]⟩,
  ⟨1, ![1, 0, 2, 2, 2, 0]⟩,
  ⟨1, ![1, 0, 2, 2, 2, 1]⟩,
  ⟨1, ![1, 0, 2, 3, 0, 0]⟩,
  ⟨1, ![1, 0, 2, 3, 0, 1]⟩,
  ⟨-1, ![1, 0, 2, 3, 1, 0]⟩,
  ⟨-1, ![1, 0, 2, 3, 1, 1]⟩,
  ⟨1, ![1, 0, 3, 0, 0, 0]⟩,
  ⟨1, ![1, 0, 3, 0, 0, 1]⟩,
  ⟨-1, ![1, 0, 3, 0, 1, 0]⟩,
  ⟨-1, ![1, 0, 3, 0, 1, 1]⟩,
  ⟨2, ![1, 0, 3, 1, 0, 0]⟩,
  ⟨2, ![1, 0, 3, 1, 0, 1]⟩,
  ⟨-2, ![1, 0, 3, 1, 1, 0]⟩,
  ⟨-2, ![1, 0, 3, 1, 1, 1]⟩,
  ⟨1, ![1, 0, 3, 2, 0, 0]⟩,
  ⟨1, ![1, 0, 3, 2, 0, 1]⟩,
  ⟨-1, ![1, 0, 3, 2, 1, 0]⟩,
  ⟨-1, ![1, 0, 3, 2, 1, 1]⟩,
  ⟨1, ![1, 1, 0, 1, 0, 0]⟩,
  ⟨1, ![1, 1, 0, 1, 0, 1]⟩,
  ⟨1, ![1, 1, 0, 1, 1, 0]⟩,
  ⟨1, ![1, 1, 0, 1, 1, 1]⟩,
  ⟨2, ![1, 1, 0, 2, 0, 0]⟩,
  ⟨2, ![1, 1, 0, 2, 0, 1]⟩,
  ⟨1, ![1, 1, 0, 2, 1, 0]⟩,
  ⟨1, ![1, 1, 0, 2, 1, 1]⟩,
  ⟨1, ![1, 1, 0, 3, 0, 0]⟩,
  ⟨1, ![1, 1, 0, 3, 0, 1]⟩,
  ⟨1, ![1, 1, 1, 0, 0, 0]⟩,
  ⟨1, ![1, 1, 1, 0, 0, 1]⟩,
  ⟨1, ![1, 1, 1, 0, 1, 0]⟩,
  ⟨1, ![1, 1, 1, 0, 1, 1]⟩,
  ⟨4, ![1, 1, 1, 1, 0, 0]⟩,
  ⟨4, ![1, 1, 1, 1, 0, 1]⟩,
  ⟨2, ![1, 1, 1, 1, 1, 0]⟩,
  ⟨2, ![1, 1, 1, 1, 1, 1]⟩,
  ⟨5, ![1, 1, 1, 2, 0, 0]⟩,
  ⟨5, ![1, 1, 1, 2, 0, 1]⟩,
  ⟨1, ![1, 1, 1, 2, 1, 0]⟩,
  ⟨1, ![1, 1, 1, 2, 1, 1]⟩,
  ⟨2, ![1, 1, 1, 3, 0, 0]⟩,
  ⟨2, ![1, 1, 1, 3, 0, 1]⟩,
  ⟨2, ![1, 1, 2, 0, 0, 0]⟩,
  ⟨2, ![1, 1, 2, 0, 0, 1]⟩,
  ⟨1, ![1, 1, 2, 0, 1, 0]⟩,
  ⟨1, ![1, 1, 2, 0, 1, 1]⟩,
  ⟨5, ![1, 1, 2, 1, 0, 0]⟩,
  ⟨5, ![1, 1, 2, 1, 0, 1]⟩,
  ⟨1, ![1, 1, 2, 1, 1, 0]⟩,
  ⟨1, ![1, 1, 2, 1, 1, 1]⟩,
  ⟨4, ![1, 1, 2, 2, 0, 0]⟩,
  ⟨4, ![1, 1, 2, 2, 0, 1]⟩,
  ⟨1, ![1, 1, 2, 3, 0, 0]⟩,
  ⟨1, ![1, 1, 2, 3, 0, 1]⟩,
  ⟨1, ![1, 1, 3, 0, 0, 0]⟩,
  ⟨1, ![1, 1, 3, 0, 0, 1]⟩,
  ⟨2, ![1, 1, 3, 1, 0, 0]⟩,
  ⟨2, ![1, 1, 3, 1, 0, 1]⟩,
  ⟨1, ![1, 1, 3, 2, 0, 0]⟩,
  ⟨1, ![1, 1, 3, 2, 0, 1]⟩,
  ⟨-1, ![1, 2, 0, 0, 0, 0]⟩,
  ⟨-1, ![1, 2, 0, 0, 0, 1]⟩,
  ⟨-2, ![1, 2, 0, 0, 1, 0]⟩,
  ⟨-2, ![1, 2, 0, 0, 1, 1]⟩,
  ⟨-1, ![1, 2, 0, 0, 2, 0]⟩,
  ⟨-1, ![1, 2, 0, 0, 2, 1]⟩,
  ⟨-2, ![1, 2, 0, 1, 0, 0]⟩,
  ⟨-2, ![1, 2, 0, 1, 0, 1]⟩,
  ⟨-2, ![1, 2, 0, 1, 1, 0]⟩,
  ⟨-2, ![1, 2, 0, 1, 1, 1]⟩,
  ⟨-1, ![1, 2, 0, 2, 0, 0]⟩,
  ⟨-1, ![1, 2, 0, 2, 0, 1]⟩,
  ⟨-2, ![1, 2, 1, 0, 0, 0]⟩,
  ⟨-2, ![1, 2, 1, 0, 0, 1]⟩,
  ⟨-2, ![1, 2, 1, 0, 1, 0]⟩,
  ⟨-2, ![1, 2, 1, 0, 1, 1]⟩,
  ⟨-4, ![1, 2, 1, 1, 0, 0]⟩,
  ⟨-4, ![1, 2, 1, 1, 0, 1]⟩,
  ⟨-2, ![1, 2, 1, 1, 1, 0]⟩,
  ⟨-2, ![1, 2, 1, 1, 1, 1]⟩,
  ⟨-2, ![1, 2, 1, 2, 0, 0]⟩,
  ⟨-2, ![1, 2, 1, 2, 0, 1]⟩,
  ⟨-1, ![1, 2, 2, 0, 0, 0]⟩,
  ⟨-1, ![1, 2, 2, 0, 0, 1]⟩,
  ⟨-2, ![1, 2, 2, 1, 0, 0]⟩,
  ⟨-2, ![1, 2, 2, 1, 0, 1]⟩,
  ⟨-1, ![1, 2, 2, 2, 0, 0]⟩,
  ⟨-1, ![1, 2, 2, 2, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 1, 0]⟩,
  ⟨-1, ![2, 0, 0, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 2, 0]⟩,
  ⟨-2, ![2, 0, 0, 0, 2, 1]⟩,
  ⟨2, ![2, 0, 0, 1, 0, 1]⟩,
  ⟨2, ![2, 0, 0, 1, 1, 0]⟩,
  ⟨-2, ![2, 0, 0, 1, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 1, 2, 0]⟩,
  ⟨-1, ![2, 0, 0, 1, 2, 1]⟩,
  ⟨1, ![2, 0, 0, 2, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 2, 1, 0]⟩,
  ⟨-1, ![2, 0, 0, 2, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 2, 2, 1]⟩,
  ⟨2, ![2, 0, 1, 0, 0, 1]⟩,
  ⟨2, ![2, 0, 1, 0, 1, 0]⟩,
  ⟨-2, ![2, 0, 1, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 1, 0, 2, 0]⟩,
  ⟨-1, ![2, 0, 1, 0, 2, 1]⟩,
  ⟨4, ![2, 0, 1, 1, 0, 1]⟩,
  ⟨4, ![2, 0, 1, 1, 1, 0]⟩,
  ⟨-4, ![2, 0, 1, 1, 1, 1]⟩,
  ⟨2, ![2, 0, 1, 2, 0, 1]⟩,
  ⟨2, ![2, 0, 1, 2, 1, 0]⟩,
  ⟨-2, ![2, 0, 1, 2, 1, 1]⟩,
  ⟨-1, ![2, 0, 1, 2, 2, 0]⟩,
  ⟨1, ![2, 0, 1, 2, 2, 1]⟩,
  ⟨1, ![2, 0, 2, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 2, 0, 1, 0]⟩,
  ⟨-1, ![2, 0, 2, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 2, 0, 2, 1]⟩,
  ⟨2, ![2, 0, 2, 1, 0, 1]⟩,
  ⟨2, ![2, 0, 2, 1, 1, 0]⟩,
  ⟨-2, ![2, 0, 2, 1, 1, 1]⟩,
  ⟨-1, ![2, 0, 2, 1, 2, 0]⟩,
  ⟨1, ![2, 0, 2, 1, 2, 1]⟩,
  ⟨1, ![2, 0, 2, 2, 0, 1]⟩,
  ⟨1, ![2, 0, 2, 2, 1, 0]⟩,
  ⟨-1, ![2, 0, 2, 2, 1, 1]⟩,
  ⟨-1, ![2, 0, 2, 2, 2, 0]⟩,
  ⟨-1, ![2, 1, 0, 0, 0, 0]⟩,
  ⟨1, ![2, 1, 0, 0, 0, 1]⟩,
  ⟨1, ![2, 1, 0, 0, 2, 0]⟩,
  ⟨-1, ![2, 1, 0, 0, 2, 1]⟩,
  ⟨-2, ![2, 1, 0, 1, 0, 0]⟩,
  ⟨2, ![2, 1, 0, 1, 0, 1]⟩,
  ⟨1, ![2, 1, 0, 1, 1, 0]⟩,
  ⟨-1, ![2, 1, 0, 1, 1, 1]⟩,
  ⟨1, ![2, 1, 0, 1, 2, 0]⟩,
  ⟨-1, ![2, 1, 0, 1, 2, 1]⟩,
  ⟨-1, ![2, 1, 0, 2, 0, 0]⟩,
  ⟨1, ![2, 1, 0, 2, 0, 1]⟩,
  ⟨1, ![2, 1, 0, 2, 1, 0]⟩,
  ⟨-1, ![2, 1, 0, 2, 1, 1]⟩,
  ⟨-2, ![2, 1, 1, 0, 0, 0]⟩,
  ⟨2, ![2, 1, 1, 0, 0, 1]⟩,
  ⟨1, ![2, 1, 1, 0, 1, 0]⟩,
  ⟨-1, ![2, 1, 1, 0, 1, 1]⟩,
  ⟨1, ![2, 1, 1, 0, 2, 0]⟩,
  ⟨-1, ![2, 1, 1, 0, 2, 1]⟩,
  ⟨-4, ![2, 1, 1, 1, 0, 0]⟩,
  ⟨4, ![2, 1, 1, 1, 0, 1]⟩,
  ⟨4, ![2, 1, 1, 1, 1, 0]⟩,
  ⟨-2, ![2, 1, 1, 1, 1, 1]⟩,
  ⟨1, ![2, 1, 1, 1, 2, 0]⟩,
  ⟨-1, ![2, 1, 1, 1, 2, 1]⟩,
  ⟨-2, ![2, 1, 1, 2, 0, 0]⟩,
  ⟨2, ![2, 1, 1, 2, 0, 1]⟩,
  ⟨3, ![2, 1, 1, 2, 1, 0]⟩,
  ⟨-1, ![2, 1, 1, 2, 1, 1]⟩,
  ⟨-1, ![2, 1, 2, 0, 0, 0]⟩,
  ⟨1, ![2, 1, 2, 0, 0, 1]⟩,
  ⟨1, ![2, 1, 2, 0, 1, 0]⟩,
  ⟨-1, ![2, 1, 2, 0, 1, 1]⟩,
  ⟨-2, ![2, 1, 2, 1, 0, 0]⟩,
  ⟨2, ![2, 1, 2, 1, 0, 1]⟩,
  ⟨3, ![2, 1, 2, 1, 1, 0]⟩,
  ⟨-1, ![2, 1, 2, 1, 1, 1]⟩,
  ⟨-1, ![2, 1, 2, 2, 0, 0]⟩,
  ⟨1, ![2, 1, 2, 2, 0, 1]⟩,
  ⟨2, ![2, 1, 2, 2, 1, 0]⟩,
  ⟨-1, ![2, 2, 0, 0, 0, 0]⟩,
  ⟨-1, ![2, 2, 0, 0, 1, 0]⟩,
  ⟨1, ![2, 2, 0, 0, 1, 1]⟩,
  ⟨1, ![2, 2, 0, 0, 2, 1]⟩,
  ⟨-2, ![2, 2, 0, 1, 0, 0]⟩,
  ⟨-1, ![2, 2, 0, 1, 1, 0]⟩,
  ⟨1, ![2, 2, 0, 1, 1, 1]⟩,
  ⟨-1, ![2, 2, 0, 2, 0, 0]⟩,
  ⟨-2, ![2, 2, 1, 0, 0, 0]⟩,
  ⟨-1, ![2, 2, 1, 0, 1, 0]⟩,
  ⟨1, ![2, 2, 1, 0, 1, 1]⟩,
  ⟨-4, ![2, 2, 1, 1, 0, 0]⟩,
  ⟨-1, ![2, 2, 1, 1, 1, 0]⟩,
  ⟨1, ![2, 2, 1, 1, 1, 1]⟩,
  ⟨-2, ![2, 2, 1, 2, 0, 0]⟩,
  ⟨-1, ![2, 2, 2, 0, 0, 0]⟩,
  ⟨-2, ![2, 2, 2, 1, 0, 0]⟩,
  ⟨-1, ![2, 2, 2, 2, 0, 0]⟩]

private def row0 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 1, 0, 0]⟩,
  ⟨1, ![0, 1, 0, 0, 0]⟩,
  ⟨2, ![1, 0, 0, 0, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 1]⟩,
  ⟨1, ![1, 0, 0, 1, 0]⟩,
  ⟨2, ![1, 0, 1, 0, 0]⟩,
  ⟨2, ![1, 1, 0, 0, 0]⟩,
  ⟨1, ![2, 0, 0, 0, 0]⟩,
  ⟨2, ![2, 0, 0, 0, 1]⟩,
  ⟨2, ![2, 0, 0, 1, 0]⟩,
  ⟨1, ![2, 0, 1, 0, 0]⟩,
  ⟨1, ![2, 1, 0, 0, 0]⟩,
  ⟨1, ![3, 0, 0, 0, 1]⟩,
  ⟨1, ![3, 0, 0, 1, 0]⟩]

private def row1 : List (Term 5) := [
  ⟨6, ![0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 0, 1]⟩,
  ⟨2, ![0, 0, 0, 1, 0]⟩,
  ⟨8, ![0, 0, 1, 0, 0]⟩,
  ⟨1, ![0, 0, 1, 0, 1]⟩,
  ⟨2, ![0, 0, 1, 1, 0]⟩,
  ⟨2, ![0, 0, 2, 0, 0]⟩,
  ⟨8, ![0, 1, 0, 0, 0]⟩,
  ⟨1, ![0, 1, 0, 0, 1]⟩,
  ⟨2, ![0, 1, 0, 1, 0]⟩,
  ⟨5, ![0, 1, 1, 0, 0]⟩,
  ⟨2, ![0, 2, 0, 0, 0]⟩,
  ⟨13, ![1, 0, 0, 0, 0]⟩,
  ⟨7, ![1, 0, 0, 0, 1]⟩,
  ⟨9, ![1, 0, 0, 1, 0]⟩,
  ⟨3, ![1, 0, 0, 1, 1]⟩,
  ⟨1, ![1, 0, 0, 2, 0]⟩,
  ⟨17, ![1, 0, 1, 0, 0]⟩,
  ⟨4, ![1, 0, 1, 0, 1]⟩,
  ⟨4, ![1, 0, 1, 1, 0]⟩,
  ⟨4, ![1, 0, 2, 0, 0]⟩,
  ⟨17, ![1, 1, 0, 0, 0]⟩,
  ⟨4, ![1, 1, 0, 0, 1]⟩,
  ⟨4, ![1, 1, 0, 1, 0]⟩,
  ⟨9, ![1, 1, 1, 0, 0]⟩,
  ⟨4, ![1, 2, 0, 0, 0]⟩,
  ⟨7, ![2, 0, 0, 0, 0]⟩,
  ⟨13, ![2, 0, 0, 0, 1]⟩,
  ⟨14, ![2, 0, 0, 1, 0]⟩,
  ⟨2, ![2, 0, 0, 1, 1]⟩,
  ⟨2, ![2, 0, 0, 2, 0]⟩,
  ⟨9, ![2, 0, 1, 0, 0]⟩,
  ⟨5, ![2, 0, 1, 0, 1]⟩,
  ⟨4, ![2, 0, 1, 1, 0]⟩,
  ⟨2, ![2, 0, 2, 0, 0]⟩,
  ⟨9, ![2, 1, 0, 0, 0]⟩,
  ⟨5, ![2, 1, 0, 0, 1]⟩,
  ⟨4, ![2, 1, 0, 1, 0]⟩,
  ⟨4, ![2, 1, 1, 0, 0]⟩,
  ⟨2, ![2, 2, 0, 0, 0]⟩,
  ⟨7, ![3, 0, 0, 0, 1]⟩,
  ⟨7, ![3, 0, 0, 1, 0]⟩,
  ⟨-1, ![3, 0, 0, 1, 1]⟩,
  ⟨1, ![3, 0, 0, 2, 0]⟩,
  ⟨2, ![3, 0, 1, 0, 1]⟩,
  ⟨2, ![3, 0, 1, 1, 0]⟩,
  ⟨2, ![3, 1, 0, 0, 1]⟩,
  ⟨2, ![3, 1, 0, 1, 0]⟩]

private def row2 : List (Term 5) := [
  ⟨15, ![0, 0, 0, 0, 0]⟩,
  ⟨5, ![0, 0, 0, 0, 1]⟩,
  ⟨10, ![0, 0, 0, 1, 0]⟩,
  ⟨2, ![0, 0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 0, 2, 0]⟩,
  ⟨25, ![0, 0, 1, 0, 0]⟩,
  ⟨7, ![0, 0, 1, 0, 1]⟩,
  ⟨12, ![0, 0, 1, 1, 0]⟩,
  ⟨2, ![0, 0, 1, 1, 1]⟩,
  ⟨1, ![0, 0, 1, 2, 0]⟩,
  ⟨11, ![0, 0, 2, 0, 0]⟩,
  ⟨2, ![0, 0, 2, 0, 1]⟩,
  ⟨2, ![0, 0, 2, 1, 0]⟩,
  ⟨1, ![0, 0, 3, 0, 0]⟩,
  ⟨25, ![0, 1, 0, 0, 0]⟩,
  ⟨7, ![0, 1, 0, 0, 1]⟩,
  ⟨12, ![0, 1, 0, 1, 0]⟩,
  ⟨2, ![0, 1, 0, 1, 1]⟩,
  ⟨1, ![0, 1, 0, 2, 0]⟩,
  ⟨29, ![0, 1, 1, 0, 0]⟩,
  ⟨5, ![0, 1, 1, 0, 1]⟩,
  ⟨6, ![0, 1, 1, 1, 0]⟩,
  ⟨7, ![0, 1, 2, 0, 0]⟩,
  ⟨11, ![0, 2, 0, 0, 0]⟩,
  ⟨2, ![0, 2, 0, 0, 1]⟩,
  ⟨2, ![0, 2, 0, 1, 0]⟩,
  ⟨7, ![0, 2, 1, 0, 0]⟩,
  ⟨1, ![0, 3, 0, 0, 0]⟩,
  ⟨36, ![1, 0, 0, 0, 0]⟩,
  ⟨21, ![1, 0, 0, 0, 1]⟩,
  ⟨32, ![1, 0, 0, 1, 0]⟩,
  ⟨16, ![1, 0, 0, 1, 1]⟩,
  ⟨6, ![1, 0, 0, 2, 0]⟩,
  ⟨2, ![1, 0, 0, 2, 1]⟩,
  ⟨58, ![1, 0, 1, 0, 0]⟩,
  ⟨23, ![1, 0, 1, 0, 1]⟩,
  ⟨25, ![1, 0, 1, 1, 0]⟩,
  ⟨6, ![1, 0, 1, 1, 1]⟩,
  ⟨1, ![1, 0, 1, 2, 0]⟩,
  ⟨24, ![1, 0, 2, 0, 0]⟩,
  ⟨5, ![1, 0, 2, 0, 1]⟩,
  ⟨3, ![1, 0, 2, 1, 0]⟩,
  ⟨2, ![1, 0, 3, 0, 0]⟩,
  ⟨58, ![1, 1, 0, 0, 0]⟩,
  ⟨23, ![1, 1, 0, 0, 1]⟩,
  ⟨25, ![1, 1, 0, 1, 0]⟩,
  ⟨6, ![1, 1, 0, 1, 1]⟩,
  ⟨1, ![1, 1, 0, 2, 0]⟩,
  ⟨58, ![1, 1, 1, 0, 0]⟩,
  ⟨13, ![1, 1, 1, 0, 1]⟩,
  ⟨8, ![1, 1, 1, 1, 0]⟩,
  ⟨12, ![1, 1, 2, 0, 0]⟩,
  ⟨24, ![1, 2, 0, 0, 0]⟩,
  ⟨5, ![1, 2, 0, 0, 1]⟩,
  ⟨3, ![1, 2, 0, 1, 0]⟩,
  ⟨12, ![1, 2, 1, 0, 0]⟩,
  ⟨2, ![1, 3, 0, 0, 0]⟩,
  ⟨21, ![2, 0, 0, 0, 0]⟩,
  ⟨36, ![2, 0, 0, 0, 1]⟩,
  ⟨42, ![2, 0, 0, 1, 0]⟩,
  ⟨12, ![2, 0, 0, 1, 1]⟩,
  ⟨11, ![2, 0, 0, 2, 0]⟩,
  ⟨33, ![2, 0, 1, 0, 0]⟩,
  ⟨28, ![2, 0, 1, 0, 1]⟩,
  ⟨23, ![2, 0, 1, 1, 0]⟩,
  ⟨2, ![2, 0, 1, 1, 1]⟩,
  ⟨1, ![2, 0, 1, 2, 0]⟩,
  ⟨13, ![2, 0, 2, 0, 0]⟩,
  ⟨4, ![2, 0, 2, 0, 1]⟩,
  ⟨1, ![2, 0, 2, 1, 0]⟩,
  ⟨1, ![2, 0, 3, 0, 0]⟩,
  ⟨33, ![2, 1, 0, 0, 0]⟩,
  ⟨28, ![2, 1, 0, 0, 1]⟩,
  ⟨23, ![2, 1, 0, 1, 0]⟩,
  ⟨2, ![2, 1, 0, 1, 1]⟩,
  ⟨1, ![2, 1, 0, 2, 0]⟩,
  ⟨28, ![2, 1, 1, 0, 0]⟩,
  ⟨12, ![2, 1, 1, 0, 1]⟩,
  ⟨8, ![2, 1, 1, 1, 0]⟩,
  ⟨5, ![2, 1, 2, 0, 0]⟩,
  ⟨13, ![2, 2, 0, 0, 0]⟩,
  ⟨4, ![2, 2, 0, 0, 1]⟩,
  ⟨1, ![2, 2, 0, 1, 0]⟩,
  ⟨5, ![2, 2, 1, 0, 0]⟩,
  ⟨1, ![2, 3, 0, 0, 0]⟩,
  ⟨21, ![3, 0, 0, 0, 1]⟩,
  ⟨21, ![3, 0, 0, 1, 0]⟩,
  ⟨-6, ![3, 0, 0, 1, 1]⟩,
  ⟨6, ![3, 0, 0, 2, 0]⟩,
  ⟨-2, ![3, 0, 0, 2, 1]⟩,
  ⟨12, ![3, 0, 1, 0, 1]⟩,
  ⟨12, ![3, 0, 1, 1, 0]⟩,
  ⟨-2, ![3, 0, 1, 1, 1]⟩,
  ⟨1, ![3, 0, 1, 2, 0]⟩,
  ⟨1, ![3, 0, 2, 0, 1]⟩,
  ⟨1, ![3, 0, 2, 1, 0]⟩,
  ⟨12, ![3, 1, 0, 0, 1]⟩,
  ⟨12, ![3, 1, 0, 1, 0]⟩,
  ⟨-2, ![3, 1, 0, 1, 1]⟩,
  ⟨1, ![3, 1, 0, 2, 0]⟩,
  ⟨4, ![3, 1, 1, 0, 1]⟩,
  ⟨4, ![3, 1, 1, 1, 0]⟩,
  ⟨1, ![3, 2, 0, 0, 1]⟩,
  ⟨1, ![3, 2, 0, 1, 0]⟩]

private def row3 : List (Term 5) := [
  ⟨20, ![0, 0, 0, 0, 0]⟩,
  ⟨10, ![0, 0, 0, 0, 1]⟩,
  ⟨20, ![0, 0, 0, 1, 0]⟩,
  ⟨8, ![0, 0, 0, 1, 1]⟩,
  ⟨4, ![0, 0, 0, 2, 0]⟩,
  ⟨1, ![0, 0, 0, 2, 1]⟩,
  ⟨40, ![0, 0, 1, 0, 0]⟩,
  ⟨18, ![0, 0, 1, 0, 1]⟩,
  ⟨28, ![0, 0, 1, 1, 0]⟩,
  ⟨10, ![0, 0, 1, 1, 1]⟩,
  ⟨4, ![0, 0, 1, 2, 0]⟩,
  ⟨1, ![0, 0, 1, 2, 1]⟩,
  ⟨24, ![0, 0, 2, 0, 0]⟩,
  ⟨9, ![0, 0, 2, 0, 1]⟩,
  ⟨8, ![0, 0, 2, 1, 0]⟩,
  ⟨2, ![0, 0, 2, 1, 1]⟩,
  ⟨4, ![0, 0, 3, 0, 0]⟩,
  ⟨1, ![0, 0, 3, 0, 1]⟩,
  ⟨40, ![0, 1, 0, 0, 0]⟩,
  ⟨18, ![0, 1, 0, 0, 1]⟩,
  ⟨28, ![0, 1, 0, 1, 0]⟩,
  ⟨10, ![0, 1, 0, 1, 1]⟩,
  ⟨4, ![0, 1, 0, 2, 0]⟩,
  ⟨1, ![0, 1, 0, 2, 1]⟩,
  ⟨66, ![0, 1, 1, 0, 0]⟩,
  ⟨24, ![0, 1, 1, 0, 1]⟩,
  ⟨26, ![0, 1, 1, 1, 0]⟩,
  ⟨6, ![0, 1, 1, 1, 1]⟩,
  ⟨1, ![0, 1, 1, 2, 0]⟩,
  ⟨30, ![0, 1, 2, 0, 0]⟩,
  ⟨7, ![0, 1, 2, 0, 1]⟩,
  ⟨4, ![0, 1, 2, 1, 0]⟩,
  ⟨3, ![0, 1, 3, 0, 0]⟩,
  ⟨24, ![0, 2, 0, 0, 0]⟩,
  ⟨9, ![0, 2, 0, 0, 1]⟩,
  ⟨8, ![0, 2, 0, 1, 0]⟩,
  ⟨2, ![0, 2, 0, 1, 1]⟩,
  ⟨30, ![0, 2, 1, 0, 0]⟩,
  ⟨7, ![0, 2, 1, 0, 1]⟩,
  ⟨4, ![0, 2, 1, 1, 0]⟩,
  ⟨8, ![0, 2, 2, 0, 0]⟩,
  ⟨4, ![0, 3, 0, 0, 0]⟩,
  ⟨1, ![0, 3, 0, 0, 1]⟩,
  ⟨3, ![0, 3, 1, 0, 0]⟩,
  ⟨55, ![1, 0, 0, 0, 0]⟩,
  ⟨35, ![1, 0, 0, 0, 1]⟩,
  ⟨60, ![1, 0, 0, 1, 0]⟩,
  ⟨36, ![1, 0, 0, 1, 1]⟩,
  ⟨15, ![1, 0, 0, 2, 0]⟩,
  ⟨8, ![1, 0, 0, 2, 1]⟩,
  ⟨105, ![1, 0, 1, 0, 0]⟩,
  ⟨55, ![1, 0, 1, 0, 1]⟩,
  ⟨64, ![1, 0, 1, 1, 0]⟩,
  ⟨27, ![1, 0, 1, 1, 1]⟩,
  ⟨5, ![1, 0, 1, 2, 0]⟩,
  ⟨1, ![1, 0, 1, 2, 1]⟩,
  ⟨59, ![1, 0, 2, 0, 0]⟩,
  ⟨23, ![1, 0, 2, 0, 1]⟩,
  ⟨14, ![1, 0, 2, 1, 0]⟩,
  ⟨3, ![1, 0, 2, 1, 1]⟩,
  ⟨9, ![1, 0, 3, 0, 0]⟩,
  ⟨2, ![1, 0, 3, 0, 1]⟩,
  ⟨105, ![1, 1, 0, 0, 0]⟩,
  ⟨55, ![1, 1, 0, 0, 1]⟩,
  ⟨64, ![1, 1, 0, 1, 0]⟩,
  ⟨27, ![1, 1, 0, 1, 1]⟩,
  ⟨5, ![1, 1, 0, 2, 0]⟩,
  ⟨1, ![1, 1, 0, 2, 1]⟩,
  ⟨151, ![1, 1, 1, 0, 0]⟩,
  ⟨61, ![1, 1, 1, 0, 1]⟩,
  ⟨40, ![1, 1, 1, 1, 0]⟩,
  ⟨10, ![1, 1, 1, 1, 1]⟩,
  ⟨59, ![1, 1, 2, 0, 0]⟩,
  ⟨14, ![1, 1, 2, 0, 1]⟩,
  ⟨3, ![1, 1, 2, 1, 0]⟩,
  ⟨5, ![1, 1, 3, 0, 0]⟩,
  ⟨59, ![1, 2, 0, 0, 0]⟩,
  ⟨23, ![1, 2, 0, 0, 1]⟩,
  ⟨14, ![1, 2, 0, 1, 0]⟩,
  ⟨3, ![1, 2, 0, 1, 1]⟩,
  ⟨59, ![1, 2, 1, 0, 0]⟩,
  ⟨14, ![1, 2, 1, 0, 1]⟩,
  ⟨3, ![1, 2, 1, 1, 0]⟩,
  ⟨12, ![1, 2, 2, 0, 0]⟩,
  ⟨9, ![1, 3, 0, 0, 0]⟩,
  ⟨2, ![1, 3, 0, 0, 1]⟩,
  ⟨5, ![1, 3, 1, 0, 0]⟩,
  ⟨35, ![2, 0, 0, 0, 0]⟩,
  ⟨55, ![2, 0, 0, 0, 1]⟩,
  ⟨70, ![2, 0, 0, 1, 0]⟩,
  ⟨30, ![2, 0, 0, 1, 1]⟩,
  ⟨25, ![2, 0, 0, 2, 0]⟩,
  ⟨1, ![2, 0, 0, 2, 1]⟩,
  ⟨65, ![2, 0, 1, 0, 0]⟩,
  ⟨65, ![2, 0, 1, 0, 1]⟩,
  ⟨55, ![2, 0, 1, 1, 0]⟩,
  ⟨11, ![2, 0, 1, 1, 1]⟩,
  ⟨4, ![2, 0, 1, 2, 0]⟩,
  ⟨-1, ![2, 0, 1, 2, 1]⟩,
  ⟨35, ![2, 0, 2, 0, 0]⟩,
  ⟨19, ![2, 0, 2, 0, 1]⟩,
  ⟨4, ![2, 0, 2, 1, 0]⟩,
  ⟨-1, ![2, 0, 2, 1, 1]⟩,
  ⟨-1, ![2, 0, 2, 2, 0]⟩,
  ⟨5, ![2, 0, 3, 0, 0]⟩,
  ⟨1, ![2, 0, 3, 0, 1]⟩,
  ⟨-1, ![2, 0, 3, 1, 0]⟩,
  ⟨65, ![2, 1, 0, 0, 0]⟩,
  ⟨65, ![2, 1, 0, 0, 1]⟩,
  ⟨55, ![2, 1, 0, 1, 0]⟩,
  ⟨11, ![2, 1, 0, 1, 1]⟩,
  ⟨4, ![2, 1, 0, 2, 0]⟩,
  ⟨-1, ![2, 1, 0, 2, 1]⟩,
  ⟨80, ![2, 1, 1, 0, 0]⟩,
  ⟨56, ![2, 1, 1, 0, 1]⟩,
  ⟨36, ![2, 1, 1, 1, 0]⟩,
  ⟨2, ![2, 1, 1, 1, 1]⟩,
  ⟨1, ![2, 1, 1, 2, 0]⟩,
  ⟨27, ![2, 1, 2, 0, 0]⟩,
  ⟨9, ![2, 1, 2, 0, 1]⟩,
  ⟨2, ![2, 1, 2, 1, 0]⟩,
  ⟨2, ![2, 1, 3, 0, 0]⟩,
  ⟨35, ![2, 2, 0, 0, 0]⟩,
  ⟨19, ![2, 2, 0, 0, 1]⟩,
  ⟨4, ![2, 2, 0, 1, 0]⟩,
  ⟨-1, ![2, 2, 0, 1, 1]⟩,
  ⟨-1, ![2, 2, 0, 2, 0]⟩,
  ⟨27, ![2, 2, 1, 0, 0]⟩,
  ⟨9, ![2, 2, 1, 0, 1]⟩,
  ⟨2, ![2, 2, 1, 1, 0]⟩,
  ⟨4, ![2, 2, 2, 0, 0]⟩,
  ⟨5, ![2, 3, 0, 0, 0]⟩,
  ⟨1, ![2, 3, 0, 0, 1]⟩,
  ⟨-1, ![2, 3, 0, 1, 0]⟩,
  ⟨2, ![2, 3, 1, 0, 0]⟩,
  ⟨35, ![3, 0, 0, 0, 1]⟩,
  ⟨35, ![3, 0, 0, 1, 0]⟩,
  ⟨-15, ![3, 0, 0, 1, 1]⟩,
  ⟨15, ![3, 0, 0, 2, 0]⟩,
  ⟨-10, ![3, 0, 0, 2, 1]⟩,
  ⟨30, ![3, 0, 1, 0, 1]⟩,
  ⟨30, ![3, 0, 1, 1, 0]⟩,
  ⟨-10, ![3, 0, 1, 1, 1]⟩,
  ⟨5, ![3, 0, 1, 2, 0]⟩,
  ⟨-1, ![3, 0, 1, 2, 1]⟩,
  ⟨5, ![3, 0, 2, 0, 1]⟩,
  ⟨5, ![3, 0, 2, 1, 0]⟩,
  ⟨-1, ![3, 0, 2, 1, 1]⟩,
  ⟨30, ![3, 1, 0, 0, 1]⟩,
  ⟨30, ![3, 1, 0, 1, 0]⟩,
  ⟨-10, ![3, 1, 0, 1, 1]⟩,
  ⟨5, ![3, 1, 0, 2, 0]⟩,
  ⟨-1, ![3, 1, 0, 2, 1]⟩,
  ⟨20, ![3, 1, 1, 0, 1]⟩,
  ⟨20, ![3, 1, 1, 1, 0]⟩,
  ⟨-4, ![3, 1, 1, 1, 1]⟩,
  ⟨2, ![3, 1, 2, 0, 1]⟩,
  ⟨2, ![3, 1, 2, 1, 0]⟩,
  ⟨5, ![3, 2, 0, 0, 1]⟩,
  ⟨5, ![3, 2, 0, 1, 0]⟩,
  ⟨-1, ![3, 2, 0, 1, 1]⟩,
  ⟨2, ![3, 2, 1, 0, 1]⟩,
  ⟨2, ![3, 2, 1, 1, 0]⟩]

private def row4 : List (Term 5) := [
  ⟨15, ![0, 0, 0, 0, 0]⟩,
  ⟨10, ![0, 0, 0, 0, 1]⟩,
  ⟨20, ![0, 0, 0, 1, 0]⟩,
  ⟨12, ![0, 0, 0, 1, 1]⟩,
  ⟨6, ![0, 0, 0, 2, 0]⟩,
  ⟨3, ![0, 0, 0, 2, 1]⟩,
  ⟨35, ![0, 0, 1, 0, 0]⟩,
  ⟨22, ![0, 0, 1, 0, 1]⟩,
  ⟨32, ![0, 0, 1, 1, 0]⟩,
  ⟨18, ![0, 0, 1, 1, 1]⟩,
  ⟨6, ![0, 0, 1, 2, 0]⟩,
  ⟨3, ![0, 0, 1, 2, 1]⟩,
  ⟨26, ![0, 0, 2, 0, 0]⟩,
  ⟨15, ![0, 0, 2, 0, 1]⟩,
  ⟨12, ![0, 0, 2, 1, 0]⟩,
  ⟨6, ![0, 0, 2, 1, 1]⟩,
  ⟨6, ![0, 0, 3, 0, 0]⟩,
  ⟨3, ![0, 0, 3, 0, 1]⟩,
  ⟨35, ![0, 1, 0, 0, 0]⟩,
  ⟨22, ![0, 1, 0, 0, 1]⟩,
  ⟨32, ![0, 1, 0, 1, 0]⟩,
  ⟨18, ![0, 1, 0, 1, 1]⟩,
  ⟨6, ![0, 1, 0, 2, 0]⟩,
  ⟨3, ![0, 1, 0, 2, 1]⟩,
  ⟨74, ![0, 1, 1, 0, 0]⟩,
  ⟨42, ![0, 1, 1, 0, 1]⟩,
  ⟨42, ![0, 1, 1, 1, 0]⟩,
  ⟨20, ![0, 1, 1, 1, 1]⟩,
  ⟨3, ![0, 1, 1, 2, 0]⟩,
  ⟨1, ![0, 1, 1, 2, 1]⟩,
  ⟨48, ![0, 1, 2, 0, 0]⟩,
  ⟨23, ![0, 1, 2, 0, 1]⟩,
  ⟨12, ![0, 1, 2, 1, 0]⟩,
  ⟨4, ![0, 1, 2, 1, 1]⟩,
  ⟨9, ![0, 1, 3, 0, 0]⟩,
  ⟨3, ![0, 1, 3, 0, 1]⟩,
  ⟨26, ![0, 2, 0, 0, 0]⟩,
  ⟨15, ![0, 2, 0, 0, 1]⟩,
  ⟨12, ![0, 2, 0, 1, 0]⟩,
  ⟨6, ![0, 2, 0, 1, 1]⟩,
  ⟨48, ![0, 2, 1, 0, 0]⟩,
  ⟨23, ![0, 2, 1, 0, 1]⟩,
  ⟨12, ![0, 2, 1, 1, 0]⟩,
  ⟨4, ![0, 2, 1, 1, 1]⟩,
  ⟨25, ![0, 2, 2, 0, 0]⟩,
  ⟨8, ![0, 2, 2, 0, 1]⟩,
  ⟨2, ![0, 2, 2, 1, 0]⟩,
  ⟨3, ![0, 2, 3, 0, 0]⟩,
  ⟨6, ![0, 3, 0, 0, 0]⟩,
  ⟨3, ![0, 3, 0, 0, 1]⟩,
  ⟨9, ![0, 3, 1, 0, 0]⟩,
  ⟨3, ![0, 3, 1, 0, 1]⟩,
  ⟨3, ![0, 3, 2, 0, 0]⟩,
  ⟨50, ![1, 0, 0, 0, 0]⟩,
  ⟨35, ![1, 0, 0, 0, 1]⟩,
  ⟨65, ![1, 0, 0, 1, 0]⟩,
  ⟨44, ![1, 0, 0, 1, 1]⟩,
  ⟨20, ![1, 0, 0, 2, 0]⟩,
  ⟨13, ![1, 0, 0, 2, 1]⟩,
  ⟨110, ![1, 0, 1, 0, 0]⟩,
  ⟨70, ![1, 0, 1, 0, 1]⟩,
  ⟨86, ![1, 0, 1, 1, 0]⟩,
  ⟨49, ![1, 0, 1, 1, 1]⟩,
  ⟨10, ![1, 0, 1, 2, 0]⟩,
  ⟨4, ![1, 0, 1, 2, 1]⟩,
  ⟨76, ![1, 0, 2, 0, 0]⟩,
  ⟨42, ![1, 0, 2, 0, 1]⟩,
  ⟨26, ![1, 0, 2, 1, 0]⟩,
  ⟨11, ![1, 0, 2, 1, 1]⟩,
  ⟨16, ![1, 0, 3, 0, 0]⟩,
  ⟨7, ![1, 0, 3, 0, 1]⟩,
  ⟨110, ![1, 1, 0, 0, 0]⟩,
  ⟨70, ![1, 1, 0, 0, 1]⟩,
  ⟨86, ![1, 1, 0, 1, 0]⟩,
  ⟨49, ![1, 1, 0, 1, 1]⟩,
  ⟨10, ![1, 1, 0, 2, 0]⟩,
  ⟨4, ![1, 1, 0, 2, 1]⟩,
  ⟨204, ![1, 1, 1, 0, 0]⟩,
  ⟨114, ![1, 1, 1, 0, 1]⟩,
  ⟨79, ![1, 1, 1, 1, 0]⟩,
  ⟨36, ![1, 1, 1, 1, 1]⟩,
  ⟨114, ![1, 1, 2, 0, 0]⟩,
  ⟨51, ![1, 1, 2, 0, 1]⟩,
  ⟨11, ![1, 1, 2, 1, 0]⟩,
  ⟨3, ![1, 1, 2, 1, 1]⟩,
  ⟨-1, ![1, 1, 2, 2, 0]⟩,
  ⟨18, ![1, 1, 3, 0, 0]⟩,
  ⟨5, ![1, 1, 3, 0, 1]⟩,
  ⟨-1, ![1, 1, 3, 1, 0]⟩,
  ⟨76, ![1, 2, 0, 0, 0]⟩,
  ⟨42, ![1, 2, 0, 0, 1]⟩,
  ⟨26, ![1, 2, 0, 1, 0]⟩,
  ⟨11, ![1, 2, 0, 1, 1]⟩,
  ⟨114, ![1, 2, 1, 0, 0]⟩,
  ⟨51, ![1, 2, 1, 0, 1]⟩,
  ⟨11, ![1, 2, 1, 1, 0]⟩,
  ⟨3, ![1, 2, 1, 1, 1]⟩,
  ⟨-1, ![1, 2, 1, 2, 0]⟩,
  ⟨46, ![1, 2, 2, 0, 0]⟩,
  ⟨13, ![1, 2, 2, 0, 1]⟩,
  ⟨-2, ![1, 2, 2, 1, 0]⟩,
  ⟨4, ![1, 2, 3, 0, 0]⟩,
  ⟨16, ![1, 3, 0, 0, 0]⟩,
  ⟨7, ![1, 3, 0, 0, 1]⟩,
  ⟨18, ![1, 3, 1, 0, 0]⟩,
  ⟨5, ![1, 3, 1, 0, 1]⟩,
  ⟨-1, ![1, 3, 1, 1, 0]⟩,
  ⟨4, ![1, 3, 2, 0, 0]⟩,
  ⟨35, ![2, 0, 0, 0, 0]⟩,
  ⟨50, ![2, 0, 0, 0, 1]⟩,
  ⟨70, ![2, 0, 0, 1, 0]⟩,
  ⟨40, ![2, 0, 0, 1, 1]⟩,
  ⟨30, ![2, 0, 0, 2, 0]⟩,
  ⟨4, ![2, 0, 0, 2, 1]⟩,
  ⟨75, ![2, 0, 1, 0, 0]⟩,
  ⟨80, ![2, 0, 1, 0, 1]⟩,
  ⟨70, ![2, 0, 1, 1, 0]⟩,
  ⟨24, ![2, 0, 1, 1, 1]⟩,
  ⟨6, ![2, 0, 1, 2, 0]⟩,
  ⟨-3, ![2, 0, 1, 2, 1]⟩,
  ⟨50, ![2, 0, 2, 0, 0]⟩,
  ⟨36, ![2, 0, 2, 0, 1]⟩,
  ⟨6, ![2, 0, 2, 1, 0]⟩,
  ⟨-3, ![2, 0, 2, 1, 1]⟩,
  ⟨-4, ![2, 0, 2, 2, 0]⟩,
  ⟨-1, ![2, 0, 2, 2, 1]⟩,
  ⟨10, ![2, 0, 3, 0, 0]⟩,
  ⟨4, ![2, 0, 3, 0, 1]⟩,
  ⟨-4, ![2, 0, 3, 1, 0]⟩,
  ⟨-1, ![2, 0, 3, 1, 1]⟩,
  ⟨75, ![2, 1, 0, 0, 0]⟩,
  ⟨80, ![2, 1, 0, 0, 1]⟩,
  ⟨70, ![2, 1, 0, 1, 0]⟩,
  ⟨24, ![2, 1, 0, 1, 1]⟩,
  ⟨6, ![2, 1, 0, 2, 0]⟩,
  ⟨-3, ![2, 1, 0, 2, 1]⟩,
  ⟨120, ![2, 1, 1, 0, 0]⟩,
  ⟨104, ![2, 1, 1, 0, 1]⟩,
  ⟨64, ![2, 1, 1, 1, 0]⟩,
  ⟨10, ![2, 1, 1, 1, 1]⟩,
  ⟨3, ![2, 1, 1, 2, 0]⟩,
  ⟨-1, ![2, 1, 1, 2, 1]⟩,
  ⟨58, ![2, 1, 2, 0, 0]⟩,
  ⟨34, ![2, 1, 2, 0, 1]⟩,
  ⟨5, ![2, 1, 2, 1, 0]⟩,
  ⟨-2, ![2, 1, 2, 1, 1]⟩,
  ⟨8, ![2, 1, 3, 0, 0]⟩,
  ⟨2, ![2, 1, 3, 0, 1]⟩,
  ⟨-2, ![2, 1, 3, 1, 0]⟩,
  ⟨50, ![2, 2, 0, 0, 0]⟩,
  ⟨36, ![2, 2, 0, 0, 1]⟩,
  ⟨6, ![2, 2, 0, 1, 0]⟩,
  ⟨-3, ![2, 2, 0, 1, 1]⟩,
  ⟨-4, ![2, 2, 0, 2, 0]⟩,
  ⟨-1, ![2, 2, 0, 2, 1]⟩,
  ⟨58, ![2, 2, 1, 0, 0]⟩,
  ⟨34, ![2, 2, 1, 0, 1]⟩,
  ⟨5, ![2, 2, 1, 1, 0]⟩,
  ⟨-2, ![2, 2, 1, 1, 1]⟩,
  ⟨17, ![2, 2, 2, 0, 0]⟩,
  ⟨6, ![2, 2, 2, 0, 1]⟩,
  ⟨1, ![2, 2, 3, 0, 0]⟩,
  ⟨10, ![2, 3, 0, 0, 0]⟩,
  ⟨4, ![2, 3, 0, 0, 1]⟩,
  ⟨-4, ![2, 3, 0, 1, 0]⟩,
  ⟨-1, ![2, 3, 0, 1, 1]⟩,
  ⟨8, ![2, 3, 1, 0, 0]⟩,
  ⟨2, ![2, 3, 1, 0, 1]⟩,
  ⟨-2, ![2, 3, 1, 1, 0]⟩,
  ⟨1, ![2, 3, 2, 0, 0]⟩,
  ⟨35, ![3, 0, 0, 0, 1]⟩,
  ⟨35, ![3, 0, 0, 1, 0]⟩,
  ⟨-20, ![3, 0, 0, 1, 1]⟩,
  ⟨20, ![3, 0, 0, 2, 0]⟩,
  ⟨-20, ![3, 0, 0, 2, 1]⟩,
  ⟨40, ![3, 0, 1, 0, 1]⟩,
  ⟨40, ![3, 0, 1, 1, 0]⟩,
  ⟨-20, ![3, 0, 1, 1, 1]⟩,
  ⟨10, ![3, 0, 1, 2, 0]⟩,
  ⟨-4, ![3, 0, 1, 2, 1]⟩,
  ⟨10, ![3, 0, 2, 0, 1]⟩,
  ⟨10, ![3, 0, 2, 1, 0]⟩,
  ⟨-4, ![3, 0, 2, 1, 1]⟩,
  ⟨1, ![3, 0, 2, 2, 1]⟩,
  ⟨40, ![3, 1, 0, 0, 1]⟩,
  ⟨40, ![3, 1, 0, 1, 0]⟩,
  ⟨-20, ![3, 1, 0, 1, 1]⟩,
  ⟨10, ![3, 1, 0, 2, 0]⟩,
  ⟨-4, ![3, 1, 0, 2, 1]⟩,
  ⟨40, ![3, 1, 1, 0, 1]⟩,
  ⟨40, ![3, 1, 1, 1, 0]⟩,
  ⟨-16, ![3, 1, 1, 1, 1]⟩,
  ⟨8, ![3, 1, 2, 0, 1]⟩,
  ⟨8, ![3, 1, 2, 1, 0]⟩,
  ⟨-2, ![3, 1, 2, 1, 1]⟩,
  ⟨-1, ![3, 1, 2, 2, 0]⟩,
  ⟨10, ![3, 2, 0, 0, 1]⟩,
  ⟨10, ![3, 2, 0, 1, 0]⟩,
  ⟨-4, ![3, 2, 0, 1, 1]⟩,
  ⟨1, ![3, 2, 0, 2, 1]⟩,
  ⟨8, ![3, 2, 1, 0, 1]⟩,
  ⟨8, ![3, 2, 1, 1, 0]⟩,
  ⟨-2, ![3, 2, 1, 1, 1]⟩,
  ⟨-1, ![3, 2, 1, 2, 0]⟩,
  ⟨1, ![3, 2, 2, 0, 1]⟩,
  ⟨1, ![3, 2, 2, 1, 0]⟩]

private def row5 : List (Term 5) := [
  ⟨6, ![0, 0, 0, 0, 0]⟩,
  ⟨5, ![0, 0, 0, 0, 1]⟩,
  ⟨10, ![0, 0, 0, 1, 0]⟩,
  ⟨8, ![0, 0, 0, 1, 1]⟩,
  ⟨4, ![0, 0, 0, 2, 0]⟩,
  ⟨3, ![0, 0, 0, 2, 1]⟩,
  ⟨16, ![0, 0, 1, 0, 0]⟩,
  ⟨13, ![0, 0, 1, 0, 1]⟩,
  ⟨18, ![0, 0, 1, 1, 0]⟩,
  ⟨14, ![0, 0, 1, 1, 1]⟩,
  ⟨4, ![0, 0, 1, 2, 0]⟩,
  ⟨3, ![0, 0, 1, 2, 1]⟩,
  ⟨14, ![0, 0, 2, 0, 0]⟩,
  ⟨11, ![0, 0, 2, 0, 1]⟩,
  ⟨8, ![0, 0, 2, 1, 0]⟩,
  ⟨6, ![0, 0, 2, 1, 1]⟩,
  ⟨4, ![0, 0, 3, 0, 0]⟩,
  ⟨3, ![0, 0, 3, 0, 1]⟩,
  ⟨16, ![0, 1, 0, 0, 0]⟩,
  ⟨13, ![0, 1, 0, 0, 1]⟩,
  ⟨18, ![0, 1, 0, 1, 0]⟩,
  ⟨14, ![0, 1, 0, 1, 1]⟩,
  ⟨4, ![0, 1, 0, 2, 0]⟩,
  ⟨3, ![0, 1, 0, 2, 1]⟩,
  ⟨41, ![0, 1, 1, 0, 0]⟩,
  ⟨32, ![0, 1, 1, 0, 1]⟩,
  ⟨30, ![0, 1, 1, 1, 0]⟩,
  ⟨22, ![0, 1, 1, 1, 1]⟩,
  ⟨3, ![0, 1, 1, 2, 0]⟩,
  ⟨2, ![0, 1, 1, 2, 1]⟩,
  ⟨34, ![0, 1, 2, 0, 0]⟩,
  ⟨25, ![0, 1, 2, 0, 1]⟩,
  ⟨12, ![0, 1, 2, 1, 0]⟩,
  ⟨8, ![0, 1, 2, 1, 1]⟩,
  ⟨9, ![0, 1, 3, 0, 0]⟩,
  ⟨6, ![0, 1, 3, 0, 1]⟩,
  ⟨14, ![0, 2, 0, 0, 0]⟩,
  ⟨11, ![0, 2, 0, 0, 1]⟩,
  ⟨8, ![0, 2, 0, 1, 0]⟩,
  ⟨6, ![0, 2, 0, 1, 1]⟩,
  ⟨34, ![0, 2, 1, 0, 0]⟩,
  ⟨25, ![0, 2, 1, 0, 1]⟩,
  ⟨12, ![0, 2, 1, 1, 0]⟩,
  ⟨8, ![0, 2, 1, 1, 1]⟩,
  ⟨26, ![0, 2, 2, 0, 0]⟩,
  ⟨17, ![0, 2, 2, 0, 1]⟩,
  ⟨4, ![0, 2, 2, 1, 0]⟩,
  ⟨2, ![0, 2, 2, 1, 1]⟩,
  ⟨6, ![0, 2, 3, 0, 0]⟩,
  ⟨3, ![0, 2, 3, 0, 1]⟩,
  ⟨4, ![0, 3, 0, 0, 0]⟩,
  ⟨3, ![0, 3, 0, 0, 1]⟩,
  ⟨9, ![0, 3, 1, 0, 0]⟩,
  ⟨6, ![0, 3, 1, 0, 1]⟩,
  ⟨6, ![0, 3, 2, 0, 0]⟩,
  ⟨3, ![0, 3, 2, 0, 1]⟩,
  ⟨1, ![0, 3, 3, 0, 0]⟩,
  ⟨27, ![1, 0, 0, 0, 0]⟩,
  ⟨21, ![1, 0, 0, 0, 1]⟩,
  ⟨41, ![1, 0, 0, 1, 0]⟩,
  ⟨31, ![1, 0, 0, 1, 1]⟩,
  ⟨15, ![1, 0, 0, 2, 0]⟩,
  ⟨11, ![1, 0, 0, 2, 1]⟩,
  ⟨67, ![1, 0, 1, 0, 0]⟩,
  ⟨50, ![1, 0, 1, 0, 1]⟩,
  ⟨64, ![1, 0, 1, 1, 0]⟩,
  ⟨45, ![1, 0, 1, 1, 1]⟩,
  ⟨10, ![1, 0, 1, 2, 0]⟩,
  ⟨6, ![1, 0, 1, 2, 1]⟩,
  ⟨54, ![1, 0, 2, 0, 0]⟩,
  ⟨38, ![1, 0, 2, 0, 1]⟩,
  ⟨24, ![1, 0, 2, 1, 0]⟩,
  ⟨15, ![1, 0, 2, 1, 1]⟩,
  ⟨14, ![1, 0, 3, 0, 0]⟩,
  ⟨9, ![1, 0, 3, 0, 1]⟩,
  ⟨67, ![1, 1, 0, 0, 0]⟩,
  ⟨50, ![1, 1, 0, 0, 1]⟩,
  ⟨64, ![1, 1, 0, 1, 0]⟩,
  ⟨45, ![1, 1, 0, 1, 1]⟩,
  ⟨10, ![1, 1, 0, 2, 0]⟩,
  ⟨6, ![1, 1, 0, 2, 1]⟩,
  ⟨151, ![1, 1, 1, 0, 0]⟩,
  ⟨106, ![1, 1, 1, 0, 1]⟩,
  ⟨77, ![1, 1, 1, 1, 0]⟩,
  ⟨49, ![1, 1, 1, 1, 1]⟩,
  ⟨108, ![1, 1, 2, 0, 0]⟩,
  ⟨69, ![1, 1, 2, 0, 1]⟩,
  ⟨15, ![1, 1, 2, 1, 0]⟩,
  ⟨8, ![1, 1, 2, 1, 1]⟩,
  ⟨-3, ![1, 1, 2, 2, 0]⟩,
  ⟨-1, ![1, 1, 2, 2, 1]⟩,
  ⟨24, ![1, 1, 3, 0, 0]⟩,
  ⟨13, ![1, 1, 3, 0, 1]⟩,
  ⟨-3, ![1, 1, 3, 1, 0]⟩,
  ⟨-1, ![1, 1, 3, 1, 1]⟩,
  ⟨54, ![1, 2, 0, 0, 0]⟩,
  ⟨38, ![1, 2, 0, 0, 1]⟩,
  ⟨24, ![1, 2, 0, 1, 0]⟩,
  ⟨15, ![1, 2, 0, 1, 1]⟩,
  ⟨108, ![1, 2, 1, 0, 0]⟩,
  ⟨69, ![1, 2, 1, 0, 1]⟩,
  ⟨15, ![1, 2, 1, 1, 0]⟩,
  ⟨8, ![1, 2, 1, 1, 1]⟩,
  ⟨-3, ![1, 2, 1, 2, 0]⟩,
  ⟨-1, ![1, 2, 1, 2, 1]⟩,
  ⟨65, ![1, 2, 2, 0, 0]⟩,
  ⟨35, ![1, 2, 2, 0, 1]⟩,
  ⟨-6, ![1, 2, 2, 1, 0]⟩,
  ⟨-2, ![1, 2, 2, 1, 1]⟩,
  ⟨-1, ![1, 2, 2, 2, 0]⟩,
  ⟨11, ![1, 2, 3, 0, 0]⟩,
  ⟨4, ![1, 2, 3, 0, 1]⟩,
  ⟨-2, ![1, 2, 3, 1, 0]⟩,
  ⟨14, ![1, 3, 0, 0, 0]⟩,
  ⟨9, ![1, 3, 0, 0, 1]⟩,
  ⟨24, ![1, 3, 1, 0, 0]⟩,
  ⟨13, ![1, 3, 1, 0, 1]⟩,
  ⟨-3, ![1, 3, 1, 1, 0]⟩,
  ⟨-1, ![1, 3, 1, 1, 1]⟩,
  ⟨11, ![1, 3, 2, 0, 0]⟩,
  ⟨4, ![1, 3, 2, 0, 1]⟩,
  ⟨-2, ![1, 3, 2, 1, 0]⟩,
  ⟨1, ![1, 3, 3, 0, 0]⟩,
  ⟨21, ![2, 0, 0, 0, 0]⟩,
  ⟨27, ![2, 0, 0, 0, 1]⟩,
  ⟨42, ![2, 0, 0, 1, 0]⟩,
  ⟨30, ![2, 0, 0, 1, 1]⟩,
  ⟨20, ![2, 0, 0, 2, 0]⟩,
  ⟨6, ![2, 0, 0, 2, 1]⟩,
  ⟨51, ![2, 0, 1, 0, 0]⟩,
  ⟨55, ![2, 0, 1, 0, 1]⟩,
  ⟨50, ![2, 0, 1, 1, 0]⟩,
  ⟨26, ![2, 0, 1, 1, 1]⟩,
  ⟨4, ![2, 0, 1, 2, 0]⟩,
  ⟨-3, ![2, 0, 1, 2, 1]⟩,
  ⟨40, ![2, 0, 2, 0, 0]⟩,
  ⟨34, ![2, 0, 2, 0, 1]⟩,
  ⟨4, ![2, 0, 2, 1, 0]⟩,
  ⟨-3, ![2, 0, 2, 1, 1]⟩,
  ⟨-6, ![2, 0, 2, 2, 0]⟩,
  ⟨-3, ![2, 0, 2, 2, 1]⟩,
  ⟨10, ![2, 0, 3, 0, 0]⟩,
  ⟨6, ![2, 0, 3, 0, 1]⟩,
  ⟨-6, ![2, 0, 3, 1, 0]⟩,
  ⟨-3, ![2, 0, 3, 1, 1]⟩,
  ⟨51, ![2, 1, 0, 0, 0]⟩,
  ⟨55, ![2, 1, 0, 0, 1]⟩,
  ⟨50, ![2, 1, 0, 1, 0]⟩,
  ⟨26, ![2, 1, 0, 1, 1]⟩,
  ⟨4, ![2, 1, 0, 2, 0]⟩,
  ⟨-3, ![2, 1, 0, 2, 1]⟩,
  ⟨100, ![2, 1, 1, 0, 0]⟩,
  ⟨96, ![2, 1, 1, 0, 1]⟩,
  ⟨56, ![2, 1, 1, 1, 0]⟩,
  ⟨18, ![2, 1, 1, 1, 1]⟩,
  ⟨3, ![2, 1, 1, 2, 0]⟩,
  ⟨-2, ![2, 1, 1, 2, 1]⟩,
  ⟨62, ![2, 1, 2, 0, 0]⟩,
  ⟨48, ![2, 1, 2, 0, 1]⟩,
  ⟨3, ![2, 1, 2, 1, 0]⟩,
  ⟨-5, ![2, 1, 2, 1, 1]⟩,
  ⟨12, ![2, 1, 3, 0, 0]⟩,
  ⟨6, ![2, 1, 3, 0, 1]⟩,
  ⟨-6, ![2, 1, 3, 1, 0]⟩,
  ⟨-2, ![2, 1, 3, 1, 1]⟩,
  ⟨40, ![2, 2, 0, 0, 0]⟩,
  ⟨34, ![2, 2, 0, 0, 1]⟩,
  ⟨4, ![2, 2, 0, 1, 0]⟩,
  ⟨-3, ![2, 2, 0, 1, 1]⟩,
  ⟨-6, ![2, 2, 0, 2, 0]⟩,
  ⟨-3, ![2, 2, 0, 2, 1]⟩,
  ⟨62, ![2, 2, 1, 0, 0]⟩,
  ⟨48, ![2, 2, 1, 0, 1]⟩,
  ⟨3, ![2, 2, 1, 1, 0]⟩,
  ⟨-5, ![2, 2, 1, 1, 1]⟩,
  ⟨27, ![2, 2, 2, 0, 0]⟩,
  ⟨17, ![2, 2, 2, 0, 1]⟩,
  ⟨-2, ![2, 2, 2, 1, 0]⟩,
  ⟨-2, ![2, 2, 2, 1, 1]⟩,
  ⟨1, ![2, 2, 2, 2, 0]⟩,
  ⟨3, ![2, 2, 3, 0, 0]⟩,
  ⟨1, ![2, 2, 3, 0, 1]⟩,
  ⟨-1, ![2, 2, 3, 1, 0]⟩,
  ⟨10, ![2, 3, 0, 0, 0]⟩,
  ⟨6, ![2, 3, 0, 0, 1]⟩,
  ⟨-6, ![2, 3, 0, 1, 0]⟩,
  ⟨-3, ![2, 3, 0, 1, 1]⟩,
  ⟨12, ![2, 3, 1, 0, 0]⟩,
  ⟨6, ![2, 3, 1, 0, 1]⟩,
  ⟨-6, ![2, 3, 1, 1, 0]⟩,
  ⟨-2, ![2, 3, 1, 1, 1]⟩,
  ⟨3, ![2, 3, 2, 0, 0]⟩,
  ⟨1, ![2, 3, 2, 0, 1]⟩,
  ⟨-1, ![2, 3, 2, 1, 0]⟩,
  ⟨21, ![3, 0, 0, 0, 1]⟩,
  ⟨21, ![3, 0, 0, 1, 0]⟩,
  ⟨-15, ![3, 0, 0, 1, 1]⟩,
  ⟨15, ![3, 0, 0, 2, 0]⟩,
  ⟨-20, ![3, 0, 0, 2, 1]⟩,
  ⟨30, ![3, 0, 1, 0, 1]⟩,
  ⟨30, ![3, 0, 1, 1, 0]⟩,
  ⟨-20, ![3, 0, 1, 1, 1]⟩,
  ⟨10, ![3, 0, 1, 2, 0]⟩,
  ⟨-6, ![3, 0, 1, 2, 1]⟩,
  ⟨10, ![3, 0, 2, 0, 1]⟩,
  ⟨10, ![3, 0, 2, 1, 0]⟩,
  ⟨-6, ![3, 0, 2, 1, 1]⟩,
  ⟨3, ![3, 0, 2, 2, 1]⟩,
  ⟨30, ![3, 1, 0, 0, 1]⟩,
  ⟨30, ![3, 1, 0, 1, 0]⟩,
  ⟨-20, ![3, 1, 0, 1, 1]⟩,
  ⟨10, ![3, 1, 0, 2, 0]⟩,
  ⟨-6, ![3, 1, 0, 2, 1]⟩,
  ⟨40, ![3, 1, 1, 0, 1]⟩,
  ⟨40, ![3, 1, 1, 1, 0]⟩,
  ⟨-24, ![3, 1, 1, 1, 1]⟩,
  ⟨12, ![3, 1, 2, 0, 1]⟩,
  ⟨12, ![3, 1, 2, 1, 0]⟩,
  ⟨-6, ![3, 1, 2, 1, 1]⟩,
  ⟨-3, ![3, 1, 2, 2, 0]⟩,
  ⟨1, ![3, 1, 2, 2, 1]⟩,
  ⟨10, ![3, 2, 0, 0, 1]⟩,
  ⟨10, ![3, 2, 0, 1, 0]⟩,
  ⟨-6, ![3, 2, 0, 1, 1]⟩,
  ⟨3, ![3, 2, 0, 2, 1]⟩,
  ⟨12, ![3, 2, 1, 0, 1]⟩,
  ⟨12, ![3, 2, 1, 1, 0]⟩,
  ⟨-6, ![3, 2, 1, 1, 1]⟩,
  ⟨-3, ![3, 2, 1, 2, 0]⟩,
  ⟨1, ![3, 2, 1, 2, 1]⟩,
  ⟨3, ![3, 2, 2, 0, 1]⟩,
  ⟨3, ![3, 2, 2, 1, 0]⟩,
  ⟨-1, ![3, 2, 2, 1, 1]⟩,
  ⟨-1, ![3, 2, 2, 2, 0]⟩]

private def row6 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 0, 1]⟩,
  ⟨2, ![0, 0, 0, 1, 0]⟩,
  ⟨2, ![0, 0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 0, 2, 0]⟩,
  ⟨1, ![0, 0, 0, 2, 1]⟩,
  ⟨3, ![0, 0, 1, 0, 0]⟩,
  ⟨3, ![0, 0, 1, 0, 1]⟩,
  ⟨4, ![0, 0, 1, 1, 0]⟩,
  ⟨4, ![0, 0, 1, 1, 1]⟩,
  ⟨1, ![0, 0, 1, 2, 0]⟩,
  ⟨1, ![0, 0, 1, 2, 1]⟩,
  ⟨3, ![0, 0, 2, 0, 0]⟩,
  ⟨3, ![0, 0, 2, 0, 1]⟩,
  ⟨2, ![0, 0, 2, 1, 0]⟩,
  ⟨2, ![0, 0, 2, 1, 1]⟩,
  ⟨1, ![0, 0, 3, 0, 0]⟩,
  ⟨1, ![0, 0, 3, 0, 1]⟩,
  ⟨3, ![0, 1, 0, 0, 0]⟩,
  ⟨3, ![0, 1, 0, 0, 1]⟩,
  ⟨4, ![0, 1, 0, 1, 0]⟩,
  ⟨4, ![0, 1, 0, 1, 1]⟩,
  ⟨1, ![0, 1, 0, 2, 0]⟩,
  ⟨1, ![0, 1, 0, 2, 1]⟩,
  ⟨9, ![0, 1, 1, 0, 0]⟩,
  ⟨9, ![0, 1, 1, 0, 1]⟩,
  ⟨8, ![0, 1, 1, 1, 0]⟩,
  ⟨8, ![0, 1, 1, 1, 1]⟩,
  ⟨1, ![0, 1, 1, 2, 0]⟩,
  ⟨1, ![0, 1, 1, 2, 1]⟩,
  ⟨9, ![0, 1, 2, 0, 0]⟩,
  ⟨9, ![0, 1, 2, 0, 1]⟩,
  ⟨4, ![0, 1, 2, 1, 0]⟩,
  ⟨4, ![0, 1, 2, 1, 1]⟩,
  ⟨3, ![0, 1, 3, 0, 0]⟩,
  ⟨3, ![0, 1, 3, 0, 1]⟩,
  ⟨3, ![0, 2, 0, 0, 0]⟩,
  ⟨3, ![0, 2, 0, 0, 1]⟩,
  ⟨2, ![0, 2, 0, 1, 0]⟩,
  ⟨2, ![0, 2, 0, 1, 1]⟩,
  ⟨9, ![0, 2, 1, 0, 0]⟩,
  ⟨9, ![0, 2, 1, 0, 1]⟩,
  ⟨4, ![0, 2, 1, 1, 0]⟩,
  ⟨4, ![0, 2, 1, 1, 1]⟩,
  ⟨9, ![0, 2, 2, 0, 0]⟩,
  ⟨9, ![0, 2, 2, 0, 1]⟩,
  ⟨2, ![0, 2, 2, 1, 0]⟩,
  ⟨2, ![0, 2, 2, 1, 1]⟩,
  ⟨3, ![0, 2, 3, 0, 0]⟩,
  ⟨3, ![0, 2, 3, 0, 1]⟩,
  ⟨1, ![0, 3, 0, 0, 0]⟩,
  ⟨1, ![0, 3, 0, 0, 1]⟩,
  ⟨3, ![0, 3, 1, 0, 0]⟩,
  ⟨3, ![0, 3, 1, 0, 1]⟩,
  ⟨3, ![0, 3, 2, 0, 0]⟩,
  ⟨3, ![0, 3, 2, 0, 1]⟩,
  ⟨1, ![0, 3, 3, 0, 0]⟩,
  ⟨1, ![0, 3, 3, 0, 1]⟩,
  ⟨8, ![1, 0, 0, 0, 0]⟩,
  ⟨7, ![1, 0, 0, 0, 1]⟩,
  ⟨14, ![1, 0, 0, 1, 0]⟩,
  ⟨12, ![1, 0, 0, 1, 1]⟩,
  ⟨6, ![1, 0, 0, 2, 0]⟩,
  ⟨5, ![1, 0, 0, 2, 1]⟩,
  ⟨22, ![1, 0, 1, 0, 0]⟩,
  ⟨19, ![1, 0, 1, 0, 1]⟩,
  ⟨25, ![1, 0, 1, 1, 0]⟩,
  ⟨21, ![1, 0, 1, 1, 1]⟩,
  ⟨5, ![1, 0, 1, 2, 0]⟩,
  ⟨4, ![1, 0, 1, 2, 1]⟩,
  ⟨20, ![1, 0, 2, 0, 0]⟩,
  ⟨17, ![1, 0, 2, 0, 1]⟩,
  ⟨11, ![1, 0, 2, 1, 0]⟩,
  ⟨9, ![1, 0, 2, 1, 1]⟩,
  ⟨6, ![1, 0, 3, 0, 0]⟩,
  ⟨5, ![1, 0, 3, 0, 1]⟩,
  ⟨22, ![1, 1, 0, 0, 0]⟩,
  ⟨19, ![1, 1, 0, 0, 1]⟩,
  ⟨25, ![1, 1, 0, 1, 0]⟩,
  ⟨21, ![1, 1, 0, 1, 1]⟩,
  ⟨5, ![1, 1, 0, 2, 0]⟩,
  ⟨4, ![1, 1, 0, 2, 1]⟩,
  ⟨58, ![1, 1, 1, 0, 0]⟩,
  ⟨49, ![1, 1, 1, 0, 1]⟩,
  ⟨37, ![1, 1, 1, 1, 0]⟩,
  ⟨30, ![1, 1, 1, 1, 1]⟩,
  ⟨50, ![1, 1, 2, 0, 0]⟩,
  ⟨41, ![1, 1, 2, 0, 1]⟩,
  ⟨9, ![1, 1, 2, 1, 0]⟩,
  ⟨7, ![1, 1, 2, 1, 1]⟩,
  ⟨-3, ![1, 1, 2, 2, 0]⟩,
  ⟨-2, ![1, 1, 2, 2, 1]⟩,
  ⟨14, ![1, 1, 3, 0, 0]⟩,
  ⟨11, ![1, 1, 3, 0, 1]⟩,
  ⟨-3, ![1, 1, 3, 1, 0]⟩,
  ⟨-2, ![1, 1, 3, 1, 1]⟩,
  ⟨20, ![1, 2, 0, 0, 0]⟩,
  ⟨17, ![1, 2, 0, 0, 1]⟩,
  ⟨11, ![1, 2, 0, 1, 0]⟩,
  ⟨9, ![1, 2, 0, 1, 1]⟩,
  ⟨50, ![1, 2, 1, 0, 0]⟩,
  ⟨41, ![1, 2, 1, 0, 1]⟩,
  ⟨9, ![1, 2, 1, 1, 0]⟩,
  ⟨7, ![1, 2, 1, 1, 1]⟩,
  ⟨-3, ![1, 2, 1, 2, 0]⟩,
  ⟨-2, ![1, 2, 1, 2, 1]⟩,
  ⟨40, ![1, 2, 2, 0, 0]⟩,
  ⟨31, ![1, 2, 2, 0, 1]⟩,
  ⟨-6, ![1, 2, 2, 1, 0]⟩,
  ⟨-4, ![1, 2, 2, 1, 1]⟩,
  ⟨-2, ![1, 2, 2, 2, 0]⟩,
  ⟨-1, ![1, 2, 2, 2, 1]⟩,
  ⟨10, ![1, 2, 3, 0, 0]⟩,
  ⟨7, ![1, 2, 3, 0, 1]⟩,
  ⟨-4, ![1, 2, 3, 1, 0]⟩,
  ⟨-2, ![1, 2, 3, 1, 1]⟩,
  ⟨6, ![1, 3, 0, 0, 0]⟩,
  ⟨5, ![1, 3, 0, 0, 1]⟩,
  ⟨14, ![1, 3, 1, 0, 0]⟩,
  ⟨11, ![1, 3, 1, 0, 1]⟩,
  ⟨-3, ![1, 3, 1, 1, 0]⟩,
  ⟨-2, ![1, 3, 1, 1, 1]⟩,
  ⟨10, ![1, 3, 2, 0, 0]⟩,
  ⟨7, ![1, 3, 2, 0, 1]⟩,
  ⟨-4, ![1, 3, 2, 1, 0]⟩,
  ⟨-2, ![1, 3, 2, 1, 1]⟩,
  ⟨2, ![1, 3, 3, 0, 0]⟩,
  ⟨1, ![1, 3, 3, 0, 1]⟩,
  ⟨-1, ![1, 3, 3, 1, 0]⟩,
  ⟨7, ![2, 0, 0, 0, 0]⟩,
  ⟨8, ![2, 0, 0, 0, 1]⟩,
  ⟨14, ![2, 0, 0, 1, 0]⟩,
  ⟨12, ![2, 0, 0, 1, 1]⟩,
  ⟨7, ![2, 0, 0, 2, 0]⟩,
  ⟨4, ![2, 0, 0, 2, 1]⟩,
  ⟨19, ![2, 0, 1, 0, 0]⟩,
  ⟨20, ![2, 0, 1, 0, 1]⟩,
  ⟨19, ![2, 0, 1, 1, 0]⟩,
  ⟨14, ![2, 0, 1, 1, 1]⟩,
  ⟨1, ![2, 0, 1, 2, 0]⟩,
  ⟨-1, ![2, 0, 1, 2, 1]⟩,
  ⟨17, ![2, 0, 2, 0, 0]⟩,
  ⟨16, ![2, 0, 2, 0, 1]⟩,
  ⟨1, ![2, 0, 2, 1, 0]⟩,
  ⟨-1, ![2, 0, 2, 1, 1]⟩,
  ⟨-4, ![2, 0, 2, 2, 0]⟩,
  ⟨-3, ![2, 0, 2, 2, 1]⟩,
  ⟨5, ![2, 0, 3, 0, 0]⟩,
  ⟨4, ![2, 0, 3, 0, 1]⟩,
  ⟨-4, ![2, 0, 3, 1, 0]⟩,
  ⟨-3, ![2, 0, 3, 1, 1]⟩,
  ⟨19, ![2, 1, 0, 0, 0]⟩,
  ⟨20, ![2, 1, 0, 0, 1]⟩,
  ⟨19, ![2, 1, 0, 1, 0]⟩,
  ⟨14, ![2, 1, 0, 1, 1]⟩,
  ⟨1, ![2, 1, 0, 2, 0]⟩,
  ⟨-1, ![2, 1, 0, 2, 1]⟩,
  ⟨44, ![2, 1, 1, 0, 0]⟩,
  ⟨44, ![2, 1, 1, 0, 1]⟩,
  ⟨24, ![2, 1, 1, 1, 0]⟩,
  ⟨14, ![2, 1, 1, 1, 1]⟩,
  ⟨1, ![2, 1, 1, 2, 0]⟩,
  ⟨-1, ![2, 1, 1, 2, 1]⟩,
  ⟨33, ![2, 1, 2, 0, 0]⟩,
  ⟨30, ![2, 1, 2, 0, 1]⟩,
  ⟨-1, ![2, 1, 2, 1, 0]⟩,
  ⟨-4, ![2, 1, 2, 1, 1]⟩,
  ⟨8, ![2, 1, 3, 0, 0]⟩,
  ⟨6, ![2, 1, 3, 0, 1]⟩,
  ⟨-6, ![2, 1, 3, 1, 0]⟩,
  ⟨-4, ![2, 1, 3, 1, 1]⟩,
  ⟨17, ![2, 2, 0, 0, 0]⟩,
  ⟨16, ![2, 2, 0, 0, 1]⟩,
  ⟨1, ![2, 2, 0, 1, 0]⟩,
  ⟨-1, ![2, 2, 0, 1, 1]⟩,
  ⟨-4, ![2, 2, 0, 2, 0]⟩,
  ⟨-3, ![2, 2, 0, 2, 1]⟩,
  ⟨33, ![2, 2, 1, 0, 0]⟩,
  ⟨30, ![2, 2, 1, 0, 1]⟩,
  ⟨-1, ![2, 2, 1, 1, 0]⟩,
  ⟨-4, ![2, 2, 1, 1, 1]⟩,
  ⟨19, ![2, 2, 2, 0, 0]⟩,
  ⟨16, ![2, 2, 2, 0, 1]⟩,
  ⟨-4, ![2, 2, 2, 1, 0]⟩,
  ⟨-4, ![2, 2, 2, 1, 1]⟩,
  ⟨2, ![2, 2, 2, 2, 0]⟩,
  ⟨1, ![2, 2, 2, 2, 1]⟩,
  ⟨3, ![2, 2, 3, 0, 0]⟩,
  ⟨2, ![2, 2, 3, 0, 1]⟩,
  ⟨-2, ![2, 2, 3, 1, 0]⟩,
  ⟨-1, ![2, 2, 3, 1, 1]⟩,
  ⟨5, ![2, 3, 0, 0, 0]⟩,
  ⟨4, ![2, 3, 0, 0, 1]⟩,
  ⟨-4, ![2, 3, 0, 1, 0]⟩,
  ⟨-3, ![2, 3, 0, 1, 1]⟩,
  ⟨8, ![2, 3, 1, 0, 0]⟩,
  ⟨6, ![2, 3, 1, 0, 1]⟩,
  ⟨-6, ![2, 3, 1, 1, 0]⟩,
  ⟨-4, ![2, 3, 1, 1, 1]⟩,
  ⟨3, ![2, 3, 2, 0, 0]⟩,
  ⟨2, ![2, 3, 2, 0, 1]⟩,
  ⟨-2, ![2, 3, 2, 1, 0]⟩,
  ⟨-1, ![2, 3, 2, 1, 1]⟩,
  ⟨7, ![3, 0, 0, 0, 1]⟩,
  ⟨7, ![3, 0, 0, 1, 0]⟩,
  ⟨-6, ![3, 0, 0, 1, 1]⟩,
  ⟨6, ![3, 0, 0, 2, 0]⟩,
  ⟨-10, ![3, 0, 0, 2, 1]⟩,
  ⟨12, ![3, 0, 1, 0, 1]⟩,
  ⟨12, ![3, 0, 1, 1, 0]⟩,
  ⟨-10, ![3, 0, 1, 1, 1]⟩,
  ⟨5, ![3, 0, 1, 2, 0]⟩,
  ⟨-4, ![3, 0, 1, 2, 1]⟩,
  ⟨5, ![3, 0, 2, 0, 1]⟩,
  ⟨5, ![3, 0, 2, 1, 0]⟩,
  ⟨-4, ![3, 0, 2, 1, 1]⟩,
  ⟨3, ![3, 0, 2, 2, 1]⟩,
  ⟨12, ![3, 1, 0, 0, 1]⟩,
  ⟨12, ![3, 1, 0, 1, 0]⟩,
  ⟨-10, ![3, 1, 0, 1, 1]⟩,
  ⟨5, ![3, 1, 0, 2, 0]⟩,
  ⟨-4, ![3, 1, 0, 2, 1]⟩,
  ⟨20, ![3, 1, 1, 0, 1]⟩,
  ⟨20, ![3, 1, 1, 1, 0]⟩,
  ⟨-16, ![3, 1, 1, 1, 1]⟩,
  ⟨8, ![3, 1, 2, 0, 1]⟩,
  ⟨8, ![3, 1, 2, 1, 0]⟩,
  ⟨-6, ![3, 1, 2, 1, 1]⟩,
  ⟨-3, ![3, 1, 2, 2, 0]⟩,
  ⟨2, ![3, 1, 2, 2, 1]⟩,
  ⟨5, ![3, 2, 0, 0, 1]⟩,
  ⟨5, ![3, 2, 0, 1, 0]⟩,
  ⟨-4, ![3, 2, 0, 1, 1]⟩,
  ⟨3, ![3, 2, 0, 2, 1]⟩,
  ⟨8, ![3, 2, 1, 0, 1]⟩,
  ⟨8, ![3, 2, 1, 1, 0]⟩,
  ⟨-6, ![3, 2, 1, 1, 1]⟩,
  ⟨-3, ![3, 2, 1, 2, 0]⟩,
  ⟨2, ![3, 2, 1, 2, 1]⟩,
  ⟨3, ![3, 2, 2, 0, 1]⟩,
  ⟨3, ![3, 2, 2, 1, 0]⟩,
  ⟨-2, ![3, 2, 2, 1, 1]⟩,
  ⟨-2, ![3, 2, 2, 2, 0]⟩]

private def row7 : List (Term 5) := [
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 1]⟩,
  ⟨2, ![1, 0, 0, 1, 0]⟩,
  ⟨2, ![1, 0, 0, 1, 1]⟩,
  ⟨1, ![1, 0, 0, 2, 0]⟩,
  ⟨1, ![1, 0, 0, 2, 1]⟩,
  ⟨3, ![1, 0, 1, 0, 0]⟩,
  ⟨3, ![1, 0, 1, 0, 1]⟩,
  ⟨4, ![1, 0, 1, 1, 0]⟩,
  ⟨4, ![1, 0, 1, 1, 1]⟩,
  ⟨1, ![1, 0, 1, 2, 0]⟩,
  ⟨1, ![1, 0, 1, 2, 1]⟩,
  ⟨3, ![1, 0, 2, 0, 0]⟩,
  ⟨3, ![1, 0, 2, 0, 1]⟩,
  ⟨2, ![1, 0, 2, 1, 0]⟩,
  ⟨2, ![1, 0, 2, 1, 1]⟩,
  ⟨1, ![1, 0, 3, 0, 0]⟩,
  ⟨1, ![1, 0, 3, 0, 1]⟩,
  ⟨3, ![1, 1, 0, 0, 0]⟩,
  ⟨3, ![1, 1, 0, 0, 1]⟩,
  ⟨4, ![1, 1, 0, 1, 0]⟩,
  ⟨4, ![1, 1, 0, 1, 1]⟩,
  ⟨1, ![1, 1, 0, 2, 0]⟩,
  ⟨1, ![1, 1, 0, 2, 1]⟩,
  ⟨9, ![1, 1, 1, 0, 0]⟩,
  ⟨9, ![1, 1, 1, 0, 1]⟩,
  ⟨7, ![1, 1, 1, 1, 0]⟩,
  ⟨7, ![1, 1, 1, 1, 1]⟩,
  ⟨9, ![1, 1, 2, 0, 0]⟩,
  ⟨9, ![1, 1, 2, 0, 1]⟩,
  ⟨2, ![1, 1, 2, 1, 0]⟩,
  ⟨2, ![1, 1, 2, 1, 1]⟩,
  ⟨-1, ![1, 1, 2, 2, 0]⟩,
  ⟨-1, ![1, 1, 2, 2, 1]⟩,
  ⟨3, ![1, 1, 3, 0, 0]⟩,
  ⟨3, ![1, 1, 3, 0, 1]⟩,
  ⟨-1, ![1, 1, 3, 1, 0]⟩,
  ⟨-1, ![1, 1, 3, 1, 1]⟩,
  ⟨3, ![1, 2, 0, 0, 0]⟩,
  ⟨3, ![1, 2, 0, 0, 1]⟩,
  ⟨2, ![1, 2, 0, 1, 0]⟩,
  ⟨2, ![1, 2, 0, 1, 1]⟩,
  ⟨9, ![1, 2, 1, 0, 0]⟩,
  ⟨9, ![1, 2, 1, 0, 1]⟩,
  ⟨2, ![1, 2, 1, 1, 0]⟩,
  ⟨2, ![1, 2, 1, 1, 1]⟩,
  ⟨-1, ![1, 2, 1, 2, 0]⟩,
  ⟨-1, ![1, 2, 1, 2, 1]⟩,
  ⟨9, ![1, 2, 2, 0, 0]⟩,
  ⟨9, ![1, 2, 2, 0, 1]⟩,
  ⟨-2, ![1, 2, 2, 1, 0]⟩,
  ⟨-2, ![1, 2, 2, 1, 1]⟩,
  ⟨-1, ![1, 2, 2, 2, 0]⟩,
  ⟨-1, ![1, 2, 2, 2, 1]⟩,
  ⟨3, ![1, 2, 3, 0, 0]⟩,
  ⟨3, ![1, 2, 3, 0, 1]⟩,
  ⟨-2, ![1, 2, 3, 1, 0]⟩,
  ⟨-2, ![1, 2, 3, 1, 1]⟩,
  ⟨1, ![1, 3, 0, 0, 0]⟩,
  ⟨1, ![1, 3, 0, 0, 1]⟩,
  ⟨3, ![1, 3, 1, 0, 0]⟩,
  ⟨3, ![1, 3, 1, 0, 1]⟩,
  ⟨-1, ![1, 3, 1, 1, 0]⟩,
  ⟨-1, ![1, 3, 1, 1, 1]⟩,
  ⟨3, ![1, 3, 2, 0, 0]⟩,
  ⟨3, ![1, 3, 2, 0, 1]⟩,
  ⟨-2, ![1, 3, 2, 1, 0]⟩,
  ⟨-2, ![1, 3, 2, 1, 1]⟩,
  ⟨1, ![1, 3, 3, 0, 0]⟩,
  ⟨1, ![1, 3, 3, 0, 1]⟩,
  ⟨-1, ![1, 3, 3, 1, 0]⟩,
  ⟨-1, ![1, 3, 3, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 0]⟩,
  ⟨1, ![2, 0, 0, 0, 1]⟩,
  ⟨2, ![2, 0, 0, 1, 0]⟩,
  ⟨2, ![2, 0, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 2, 0]⟩,
  ⟨1, ![2, 0, 0, 2, 1]⟩,
  ⟨3, ![2, 0, 1, 0, 0]⟩,
  ⟨3, ![2, 0, 1, 0, 1]⟩,
  ⟨3, ![2, 0, 1, 1, 0]⟩,
  ⟨3, ![2, 0, 1, 1, 1]⟩,
  ⟨3, ![2, 0, 2, 0, 0]⟩,
  ⟨3, ![2, 0, 2, 0, 1]⟩,
  ⟨-1, ![2, 0, 2, 2, 0]⟩,
  ⟨-1, ![2, 0, 2, 2, 1]⟩,
  ⟨1, ![2, 0, 3, 0, 0]⟩,
  ⟨1, ![2, 0, 3, 0, 1]⟩,
  ⟨-1, ![2, 0, 3, 1, 0]⟩,
  ⟨-1, ![2, 0, 3, 1, 1]⟩,
  ⟨3, ![2, 1, 0, 0, 0]⟩,
  ⟨3, ![2, 1, 0, 0, 1]⟩,
  ⟨3, ![2, 1, 0, 1, 0]⟩,
  ⟨3, ![2, 1, 0, 1, 1]⟩,
  ⟨8, ![2, 1, 1, 0, 0]⟩,
  ⟨8, ![2, 1, 1, 0, 1]⟩,
  ⟨4, ![2, 1, 1, 1, 0]⟩,
  ⟨4, ![2, 1, 1, 1, 1]⟩,
  ⟨7, ![2, 1, 2, 0, 0]⟩,
  ⟨7, ![2, 1, 2, 0, 1]⟩,
  ⟨-1, ![2, 1, 2, 1, 0]⟩,
  ⟨-1, ![2, 1, 2, 1, 1]⟩,
  ⟨2, ![2, 1, 3, 0, 0]⟩,
  ⟨2, ![2, 1, 3, 0, 1]⟩,
  ⟨-2, ![2, 1, 3, 1, 0]⟩,
  ⟨-2, ![2, 1, 3, 1, 1]⟩,
  ⟨3, ![2, 2, 0, 0, 0]⟩,
  ⟨3, ![2, 2, 0, 0, 1]⟩,
  ⟨-1, ![2, 2, 0, 2, 0]⟩,
  ⟨-1, ![2, 2, 0, 2, 1]⟩,
  ⟨7, ![2, 2, 1, 0, 0]⟩,
  ⟨7, ![2, 2, 1, 0, 1]⟩,
  ⟨-1, ![2, 2, 1, 1, 0]⟩,
  ⟨-1, ![2, 2, 1, 1, 1]⟩,
  ⟨5, ![2, 2, 2, 0, 0]⟩,
  ⟨5, ![2, 2, 2, 0, 1]⟩,
  ⟨-2, ![2, 2, 2, 1, 0]⟩,
  ⟨-2, ![2, 2, 2, 1, 1]⟩,
  ⟨1, ![2, 2, 2, 2, 0]⟩,
  ⟨1, ![2, 2, 2, 2, 1]⟩,
  ⟨1, ![2, 2, 3, 0, 0]⟩,
  ⟨1, ![2, 2, 3, 0, 1]⟩,
  ⟨-1, ![2, 2, 3, 1, 0]⟩,
  ⟨-1, ![2, 2, 3, 1, 1]⟩,
  ⟨1, ![2, 3, 0, 0, 0]⟩,
  ⟨1, ![2, 3, 0, 0, 1]⟩,
  ⟨-1, ![2, 3, 0, 1, 0]⟩,
  ⟨-1, ![2, 3, 0, 1, 1]⟩,
  ⟨2, ![2, 3, 1, 0, 0]⟩,
  ⟨2, ![2, 3, 1, 0, 1]⟩,
  ⟨-2, ![2, 3, 1, 1, 0]⟩,
  ⟨-2, ![2, 3, 1, 1, 1]⟩,
  ⟨1, ![2, 3, 2, 0, 0]⟩,
  ⟨1, ![2, 3, 2, 0, 1]⟩,
  ⟨-1, ![2, 3, 2, 1, 0]⟩,
  ⟨-1, ![2, 3, 2, 1, 1]⟩,
  ⟨1, ![3, 0, 0, 0, 1]⟩,
  ⟨1, ![3, 0, 0, 1, 0]⟩,
  ⟨-1, ![3, 0, 0, 1, 1]⟩,
  ⟨1, ![3, 0, 0, 2, 0]⟩,
  ⟨-2, ![3, 0, 0, 2, 1]⟩,
  ⟨2, ![3, 0, 1, 0, 1]⟩,
  ⟨2, ![3, 0, 1, 1, 0]⟩,
  ⟨-2, ![3, 0, 1, 1, 1]⟩,
  ⟨1, ![3, 0, 1, 2, 0]⟩,
  ⟨-1, ![3, 0, 1, 2, 1]⟩,
  ⟨1, ![3, 0, 2, 0, 1]⟩,
  ⟨1, ![3, 0, 2, 1, 0]⟩,
  ⟨-1, ![3, 0, 2, 1, 1]⟩,
  ⟨1, ![3, 0, 2, 2, 1]⟩,
  ⟨2, ![3, 1, 0, 0, 1]⟩,
  ⟨2, ![3, 1, 0, 1, 0]⟩,
  ⟨-2, ![3, 1, 0, 1, 1]⟩,
  ⟨1, ![3, 1, 0, 2, 0]⟩,
  ⟨-1, ![3, 1, 0, 2, 1]⟩,
  ⟨4, ![3, 1, 1, 0, 1]⟩,
  ⟨4, ![3, 1, 1, 1, 0]⟩,
  ⟨-4, ![3, 1, 1, 1, 1]⟩,
  ⟨2, ![3, 1, 2, 0, 1]⟩,
  ⟨2, ![3, 1, 2, 1, 0]⟩,
  ⟨-2, ![3, 1, 2, 1, 1]⟩,
  ⟨-1, ![3, 1, 2, 2, 0]⟩,
  ⟨1, ![3, 1, 2, 2, 1]⟩,
  ⟨1, ![3, 2, 0, 0, 1]⟩,
  ⟨1, ![3, 2, 0, 1, 0]⟩,
  ⟨-1, ![3, 2, 0, 1, 1]⟩,
  ⟨1, ![3, 2, 0, 2, 1]⟩,
  ⟨2, ![3, 2, 1, 0, 1]⟩,
  ⟨2, ![3, 2, 1, 1, 0]⟩,
  ⟨-2, ![3, 2, 1, 1, 1]⟩,
  ⟨-1, ![3, 2, 1, 2, 0]⟩,
  ⟨1, ![3, 2, 1, 2, 1]⟩,
  ⟨1, ![3, 2, 2, 0, 1]⟩,
  ⟨1, ![3, 2, 2, 1, 0]⟩,
  ⟨-1, ![3, 2, 2, 1, 1]⟩,
  ⟨-1, ![3, 2, 2, 2, 0]⟩]

def row : Fin 8 → List (Term 5) := ![row0,row1,row2,row3,row4,row5,row6,row7]

private def gen0 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 1, 0]⟩,
  ⟨1, ![0, 0, 1, 0, 0]⟩,
  ⟨1, ![0, 1, 0, 0, 0]⟩,
  ⟨-1, ![1, 0, 1, 1, 0]⟩,
  ⟨-1, ![1, 1, 0, 1, 0]⟩]

private def gen1 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 1, 0]⟩,
  ⟨1, ![0, 0, 1, 0, 0]⟩,
  ⟨1, ![0, 1, 0, 0, 0]⟩,
  ⟨1, ![0, 1, 1, 0, 0]⟩,
  ⟨-1, ![0, 1, 1, 1, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨1, ![1, 0, 1, 0, 0]⟩,
  ⟨-1, ![1, 0, 1, 1, 0]⟩]

private def gen2 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 1, 0]⟩,
  ⟨1, ![0, 0, 1, 0, 0]⟩,
  ⟨1, ![0, 1, 0, 0, 0]⟩,
  ⟨1, ![0, 1, 1, 0, 0]⟩,
  ⟨-1, ![0, 1, 1, 1, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨1, ![1, 1, 0, 0, 0]⟩,
  ⟨-1, ![1, 1, 0, 1, 0]⟩]

private def gen3 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨-2, ![1, 0, 0, 0, 0]⟩,
  ⟨1, ![2, 0, 0, 0, 0]⟩]

private def gen4 : List (Term 5) := [
  ⟨1, ![0, 0, 2, 0, 0]⟩,
  ⟨-2, ![1, 0, 1, 0, 0]⟩,
  ⟨1, ![2, 0, 0, 0, 0]⟩]

private def gen5 : List (Term 5) := [
  ⟨1, ![0, 0, 2, 0, 0]⟩,
  ⟨-2, ![0, 1, 1, 0, 0]⟩,
  ⟨1, ![0, 2, 0, 0, 0]⟩]

private def gen6 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 0, 1, 0]⟩,
  ⟨1, ![0, 0, 0, 1, 1]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨-1, ![1, 0, 0, 1, 1]⟩]

private def gen7 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 0, 1, 0]⟩,
  ⟨1, ![0, 0, 0, 1, 1]⟩,
  ⟨1, ![0, 1, 0, 0, 0]⟩,
  ⟨1, ![0, 1, 0, 1, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨-1, ![1, 0, 0, 1, 1]⟩,
  ⟨-1, ![1, 1, 0, 1, 0]⟩]

private def gen8 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 0, 1, 0]⟩,
  ⟨1, ![0, 0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 1, 0, 0]⟩,
  ⟨1, ![0, 0, 1, 1, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨-1, ![1, 0, 0, 1, 1]⟩,
  ⟨-1, ![1, 0, 1, 1, 0]⟩]

private def gen9 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 0, 1, 0]⟩,
  ⟨1, ![0, 0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 1, 0, 0]⟩,
  ⟨1, ![0, 0, 1, 1, 0]⟩,
  ⟨1, ![0, 1, 0, 0, 0]⟩,
  ⟨1, ![0, 1, 0, 1, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨-1, ![1, 0, 0, 1, 1]⟩,
  ⟨-1, ![1, 0, 1, 1, 0]⟩,
  ⟨-1, ![1, 1, 0, 1, 0]⟩]

private def gen10 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 0, 1, 0]⟩,
  ⟨1, ![0, 0, 0, 1, 1]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 1]⟩,
  ⟨1, ![1, 0, 0, 1, 0]⟩,
  ⟨1, ![1, 0, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 1, 0]⟩,
  ⟨-2, ![2, 0, 0, 1, 1]⟩]

private def gen11 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 0, 1, 0]⟩,
  ⟨1, ![0, 0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 1, 0, 0]⟩,
  ⟨1, ![0, 0, 1, 1, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 1]⟩,
  ⟨1, ![1, 0, 0, 1, 0]⟩,
  ⟨1, ![1, 0, 0, 1, 1]⟩,
  ⟨1, ![1, 0, 1, 0, 0]⟩,
  ⟨1, ![1, 0, 1, 1, 0]⟩,
  ⟨1, ![2, 0, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 1, 0]⟩,
  ⟨-2, ![2, 0, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 1, 0, 0]⟩,
  ⟨-2, ![2, 0, 1, 1, 0]⟩]

private def gen12 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 0, 1, 0]⟩,
  ⟨1, ![0, 0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 1, 0, 0]⟩,
  ⟨1, ![0, 0, 1, 1, 0]⟩,
  ⟨1, ![0, 1, 0, 0, 0]⟩,
  ⟨1, ![0, 1, 0, 1, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 1]⟩,
  ⟨1, ![1, 0, 0, 1, 0]⟩,
  ⟨1, ![1, 0, 0, 1, 1]⟩,
  ⟨1, ![1, 0, 1, 0, 0]⟩,
  ⟨1, ![1, 0, 1, 1, 0]⟩,
  ⟨1, ![1, 1, 0, 0, 0]⟩,
  ⟨1, ![1, 1, 0, 1, 0]⟩,
  ⟨1, ![2, 0, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 1, 0]⟩,
  ⟨-2, ![2, 0, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 1, 0, 0]⟩,
  ⟨-2, ![2, 0, 1, 1, 0]⟩,
  ⟨1, ![2, 1, 0, 0, 0]⟩,
  ⟨-2, ![2, 1, 0, 1, 0]⟩]

private def gen13 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 1, 0]⟩,
  ⟨1, ![0, 1, 0, 0, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨1, ![1, 0, 0, 1, 0]⟩,
  ⟨1, ![1, 1, 0, 0, 0]⟩,
  ⟨-1, ![1, 1, 0, 1, 0]⟩,
  ⟨1, ![2, 0, 0, 1, 0]⟩]

private def gen14 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 0, 1]⟩,
  ⟨2, ![0, 0, 0, 1, 0]⟩,
  ⟨2, ![0, 0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 0, 2, 0]⟩,
  ⟨1, ![0, 0, 0, 2, 1]⟩,
  ⟨2, ![0, 1, 0, 0, 0]⟩,
  ⟨2, ![0, 1, 0, 0, 1]⟩,
  ⟨2, ![0, 1, 0, 1, 0]⟩,
  ⟨2, ![0, 1, 0, 1, 1]⟩,
  ⟨1, ![0, 2, 0, 0, 0]⟩,
  ⟨1, ![0, 2, 0, 0, 1]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 1]⟩,
  ⟨2, ![1, 0, 0, 1, 0]⟩,
  ⟨2, ![1, 0, 0, 1, 1]⟩,
  ⟨1, ![1, 0, 0, 2, 0]⟩,
  ⟨1, ![1, 0, 0, 2, 1]⟩,
  ⟨2, ![1, 1, 0, 0, 0]⟩,
  ⟨2, ![1, 1, 0, 0, 1]⟩,
  ⟨1, ![1, 1, 0, 1, 0]⟩,
  ⟨1, ![1, 1, 0, 1, 1]⟩,
  ⟨-1, ![1, 1, 0, 2, 0]⟩,
  ⟨-1, ![1, 1, 0, 2, 1]⟩,
  ⟨1, ![1, 2, 0, 0, 0]⟩,
  ⟨1, ![1, 2, 0, 0, 1]⟩,
  ⟨-1, ![1, 2, 0, 1, 0]⟩,
  ⟨-1, ![1, 2, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 1, 0]⟩,
  ⟨-1, ![2, 0, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 2, 0]⟩,
  ⟨-2, ![2, 0, 0, 2, 1]⟩,
  ⟨1, ![2, 1, 0, 0, 1]⟩,
  ⟨1, ![2, 1, 0, 1, 0]⟩,
  ⟨-1, ![2, 1, 0, 1, 1]⟩,
  ⟨1, ![2, 1, 0, 2, 1]⟩]

private def gen15 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 0, 1]⟩,
  ⟨2, ![0, 0, 0, 1, 0]⟩,
  ⟨2, ![0, 0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 0, 2, 0]⟩,
  ⟨1, ![0, 0, 0, 2, 1]⟩,
  ⟨2, ![0, 0, 1, 0, 0]⟩,
  ⟨2, ![0, 0, 1, 0, 1]⟩,
  ⟨2, ![0, 0, 1, 1, 0]⟩,
  ⟨2, ![0, 0, 1, 1, 1]⟩,
  ⟨1, ![0, 0, 2, 0, 0]⟩,
  ⟨1, ![0, 0, 2, 0, 1]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 1]⟩,
  ⟨2, ![1, 0, 0, 1, 0]⟩,
  ⟨2, ![1, 0, 0, 1, 1]⟩,
  ⟨1, ![1, 0, 0, 2, 0]⟩,
  ⟨1, ![1, 0, 0, 2, 1]⟩,
  ⟨2, ![1, 0, 1, 0, 0]⟩,
  ⟨2, ![1, 0, 1, 0, 1]⟩,
  ⟨1, ![1, 0, 1, 1, 0]⟩,
  ⟨1, ![1, 0, 1, 1, 1]⟩,
  ⟨-1, ![1, 0, 1, 2, 0]⟩,
  ⟨-1, ![1, 0, 1, 2, 1]⟩,
  ⟨1, ![1, 0, 2, 0, 0]⟩,
  ⟨1, ![1, 0, 2, 0, 1]⟩,
  ⟨-1, ![1, 0, 2, 1, 0]⟩,
  ⟨-1, ![1, 0, 2, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 1, 0]⟩,
  ⟨-1, ![2, 0, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 2, 0]⟩,
  ⟨-2, ![2, 0, 0, 2, 1]⟩,
  ⟨1, ![2, 0, 1, 0, 1]⟩,
  ⟨1, ![2, 0, 1, 1, 0]⟩,
  ⟨-1, ![2, 0, 1, 1, 1]⟩,
  ⟨1, ![2, 0, 1, 2, 1]⟩]

private def gen16 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨2, ![0, 0, 0, 1, 0]⟩,
  ⟨1, ![0, 0, 0, 2, 0]⟩,
  ⟨2, ![0, 0, 1, 0, 0]⟩,
  ⟨2, ![0, 0, 1, 1, 0]⟩,
  ⟨1, ![0, 0, 2, 0, 0]⟩,
  ⟨2, ![0, 1, 0, 0, 0]⟩,
  ⟨2, ![0, 1, 0, 1, 0]⟩,
  ⟨4, ![0, 1, 1, 0, 0]⟩,
  ⟨1, ![0, 1, 1, 1, 0]⟩,
  ⟨-1, ![0, 1, 1, 2, 0]⟩,
  ⟨2, ![0, 1, 2, 0, 0]⟩,
  ⟨-1, ![0, 1, 2, 1, 0]⟩,
  ⟨1, ![0, 2, 0, 0, 0]⟩,
  ⟨2, ![0, 2, 1, 0, 0]⟩,
  ⟨-1, ![0, 2, 1, 1, 0]⟩,
  ⟨1, ![0, 2, 2, 0, 0]⟩,
  ⟨-1, ![0, 2, 2, 1, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨2, ![1, 0, 0, 1, 0]⟩,
  ⟨1, ![1, 0, 0, 2, 0]⟩,
  ⟨2, ![1, 0, 1, 0, 0]⟩,
  ⟨1, ![1, 0, 1, 1, 0]⟩,
  ⟨-1, ![1, 0, 1, 2, 0]⟩,
  ⟨1, ![1, 0, 2, 0, 0]⟩,
  ⟨-1, ![1, 0, 2, 1, 0]⟩,
  ⟨2, ![1, 1, 0, 0, 0]⟩,
  ⟨1, ![1, 1, 0, 1, 0]⟩,
  ⟨-1, ![1, 1, 0, 2, 0]⟩,
  ⟨3, ![1, 1, 1, 0, 0]⟩,
  ⟨1, ![1, 1, 1, 2, 0]⟩,
  ⟨1, ![1, 1, 2, 0, 0]⟩,
  ⟨-1, ![1, 1, 2, 1, 0]⟩,
  ⟨1, ![1, 2, 0, 0, 0]⟩,
  ⟨-1, ![1, 2, 0, 1, 0]⟩,
  ⟨1, ![1, 2, 1, 0, 0]⟩,
  ⟨-1, ![1, 2, 1, 1, 0]⟩,
  ⟨1, ![2, 0, 0, 1, 0]⟩,
  ⟨1, ![2, 0, 0, 2, 0]⟩,
  ⟨1, ![2, 0, 1, 1, 0]⟩,
  ⟨1, ![2, 1, 0, 1, 0]⟩,
  ⟨1, ![2, 1, 1, 1, 0]⟩,
  ⟨-1, ![2, 1, 1, 2, 0]⟩]

private def gen17 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 0, 1]⟩,
  ⟨2, ![0, 0, 0, 1, 0]⟩,
  ⟨2, ![0, 0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 0, 2, 0]⟩,
  ⟨1, ![0, 0, 0, 2, 1]⟩,
  ⟨2, ![0, 0, 1, 0, 0]⟩,
  ⟨2, ![0, 0, 1, 0, 1]⟩,
  ⟨2, ![0, 0, 1, 1, 0]⟩,
  ⟨2, ![0, 0, 1, 1, 1]⟩,
  ⟨1, ![0, 0, 2, 0, 0]⟩,
  ⟨1, ![0, 0, 2, 0, 1]⟩,
  ⟨2, ![0, 1, 0, 0, 0]⟩,
  ⟨2, ![0, 1, 0, 0, 1]⟩,
  ⟨2, ![0, 1, 0, 1, 0]⟩,
  ⟨2, ![0, 1, 0, 1, 1]⟩,
  ⟨4, ![0, 1, 1, 0, 0]⟩,
  ⟨4, ![0, 1, 1, 0, 1]⟩,
  ⟨1, ![0, 1, 1, 1, 0]⟩,
  ⟨1, ![0, 1, 1, 1, 1]⟩,
  ⟨-1, ![0, 1, 1, 2, 0]⟩,
  ⟨-1, ![0, 1, 1, 2, 1]⟩,
  ⟨2, ![0, 1, 2, 0, 0]⟩,
  ⟨2, ![0, 1, 2, 0, 1]⟩,
  ⟨-1, ![0, 1, 2, 1, 0]⟩,
  ⟨-1, ![0, 1, 2, 1, 1]⟩,
  ⟨1, ![0, 2, 0, 0, 0]⟩,
  ⟨1, ![0, 2, 0, 0, 1]⟩,
  ⟨2, ![0, 2, 1, 0, 0]⟩,
  ⟨2, ![0, 2, 1, 0, 1]⟩,
  ⟨-1, ![0, 2, 1, 1, 0]⟩,
  ⟨-1, ![0, 2, 1, 1, 1]⟩,
  ⟨1, ![0, 2, 2, 0, 0]⟩,
  ⟨1, ![0, 2, 2, 0, 1]⟩,
  ⟨-1, ![0, 2, 2, 1, 0]⟩,
  ⟨-1, ![0, 2, 2, 1, 1]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 1]⟩,
  ⟨2, ![1, 0, 0, 1, 0]⟩,
  ⟨2, ![1, 0, 0, 1, 1]⟩,
  ⟨1, ![1, 0, 0, 2, 0]⟩,
  ⟨1, ![1, 0, 0, 2, 1]⟩,
  ⟨2, ![1, 0, 1, 0, 0]⟩,
  ⟨2, ![1, 0, 1, 0, 1]⟩,
  ⟨1, ![1, 0, 1, 1, 0]⟩,
  ⟨1, ![1, 0, 1, 1, 1]⟩,
  ⟨-1, ![1, 0, 1, 2, 0]⟩,
  ⟨-1, ![1, 0, 1, 2, 1]⟩,
  ⟨1, ![1, 0, 2, 0, 0]⟩,
  ⟨1, ![1, 0, 2, 0, 1]⟩,
  ⟨-1, ![1, 0, 2, 1, 0]⟩,
  ⟨-1, ![1, 0, 2, 1, 1]⟩,
  ⟨2, ![1, 1, 0, 0, 0]⟩,
  ⟨2, ![1, 1, 0, 0, 1]⟩,
  ⟨1, ![1, 1, 0, 1, 0]⟩,
  ⟨1, ![1, 1, 0, 1, 1]⟩,
  ⟨-1, ![1, 1, 0, 2, 0]⟩,
  ⟨-1, ![1, 1, 0, 2, 1]⟩,
  ⟨3, ![1, 1, 1, 0, 0]⟩,
  ⟨3, ![1, 1, 1, 0, 1]⟩,
  ⟨1, ![1, 1, 1, 2, 0]⟩,
  ⟨1, ![1, 1, 1, 2, 1]⟩,
  ⟨1, ![1, 1, 2, 0, 0]⟩,
  ⟨1, ![1, 1, 2, 0, 1]⟩,
  ⟨-1, ![1, 1, 2, 1, 0]⟩,
  ⟨-1, ![1, 1, 2, 1, 1]⟩,
  ⟨1, ![1, 2, 0, 0, 0]⟩,
  ⟨1, ![1, 2, 0, 0, 1]⟩,
  ⟨-1, ![1, 2, 0, 1, 0]⟩,
  ⟨-1, ![1, 2, 0, 1, 1]⟩,
  ⟨1, ![1, 2, 1, 0, 0]⟩,
  ⟨1, ![1, 2, 1, 0, 1]⟩,
  ⟨-1, ![1, 2, 1, 1, 0]⟩,
  ⟨-1, ![1, 2, 1, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 1, 0]⟩,
  ⟨-1, ![2, 0, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 2, 0]⟩,
  ⟨-2, ![2, 0, 0, 2, 1]⟩,
  ⟨1, ![2, 0, 1, 0, 1]⟩,
  ⟨1, ![2, 0, 1, 1, 0]⟩,
  ⟨-1, ![2, 0, 1, 1, 1]⟩,
  ⟨1, ![2, 0, 1, 2, 1]⟩,
  ⟨1, ![2, 1, 0, 0, 1]⟩,
  ⟨1, ![2, 1, 0, 1, 0]⟩,
  ⟨-1, ![2, 1, 0, 1, 1]⟩,
  ⟨1, ![2, 1, 0, 2, 1]⟩,
  ⟨1, ![2, 1, 1, 0, 1]⟩,
  ⟨1, ![2, 1, 1, 1, 0]⟩,
  ⟨-1, ![2, 1, 1, 1, 1]⟩,
  ⟨-1, ![2, 1, 1, 2, 0]⟩]

private def gen18 : List (Term 5) := [
  ⟨3, ![0, 0, 0, 0, 0]⟩,
  ⟨2, ![0, 0, 0, 0, 1]⟩,
  ⟨4, ![0, 0, 0, 1, 0]⟩,
  ⟨2, ![0, 0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 0, 2, 0]⟩,
  ⟨7, ![0, 1, 0, 0, 0]⟩,
  ⟨4, ![0, 1, 0, 0, 1]⟩,
  ⟨6, ![0, 1, 0, 1, 0]⟩,
  ⟨2, ![0, 1, 0, 1, 1]⟩,
  ⟨1, ![0, 1, 0, 2, 0]⟩,
  ⟨5, ![0, 2, 0, 0, 0]⟩,
  ⟨2, ![0, 2, 0, 0, 1]⟩,
  ⟨2, ![0, 2, 0, 1, 0]⟩,
  ⟨1, ![0, 3, 0, 0, 0]⟩,
  ⟨9, ![1, 0, 0, 0, 0]⟩,
  ⟨6, ![1, 0, 0, 0, 1]⟩,
  ⟨11, ![1, 0, 0, 1, 0]⟩,
  ⟨7, ![1, 0, 0, 1, 1]⟩,
  ⟨3, ![1, 0, 0, 2, 0]⟩,
  ⟨2, ![1, 0, 0, 2, 1]⟩,
  ⟨19, ![1, 1, 0, 0, 0]⟩,
  ⟨11, ![1, 1, 0, 0, 1]⟩,
  ⟨13, ![1, 1, 0, 1, 0]⟩,
  ⟨6, ![1, 1, 0, 1, 1]⟩,
  ⟨1, ![1, 1, 0, 2, 0]⟩,
  ⟨12, ![1, 2, 0, 0, 0]⟩,
  ⟨5, ![1, 2, 0, 0, 1]⟩,
  ⟨3, ![1, 2, 0, 1, 0]⟩,
  ⟨2, ![1, 3, 0, 0, 0]⟩,
  ⟨6, ![2, 0, 0, 0, 0]⟩,
  ⟨9, ![2, 0, 0, 0, 1]⟩,
  ⟨12, ![2, 0, 0, 1, 0]⟩,
  ⟨6, ![2, 0, 0, 1, 1]⟩,
  ⟨5, ![2, 0, 0, 2, 0]⟩,
  ⟨12, ![2, 1, 0, 0, 0]⟩,
  ⟨13, ![2, 1, 0, 0, 1]⟩,
  ⟨11, ![2, 1, 0, 1, 0]⟩,
  ⟨2, ![2, 1, 0, 1, 1]⟩,
  ⟨1, ![2, 1, 0, 2, 0]⟩,
  ⟨7, ![2, 2, 0, 0, 0]⟩,
  ⟨4, ![2, 2, 0, 0, 1]⟩,
  ⟨1, ![2, 2, 0, 1, 0]⟩,
  ⟨1, ![2, 3, 0, 0, 0]⟩,
  ⟨6, ![3, 0, 0, 0, 1]⟩,
  ⟨6, ![3, 0, 0, 1, 0]⟩,
  ⟨-3, ![3, 0, 0, 1, 1]⟩,
  ⟨3, ![3, 0, 0, 2, 0]⟩,
  ⟨-2, ![3, 0, 0, 2, 1]⟩,
  ⟨6, ![3, 1, 0, 0, 1]⟩,
  ⟨6, ![3, 1, 0, 1, 0]⟩,
  ⟨-2, ![3, 1, 0, 1, 1]⟩,
  ⟨1, ![3, 1, 0, 2, 0]⟩,
  ⟨1, ![3, 2, 0, 0, 1]⟩,
  ⟨1, ![3, 2, 0, 1, 0]⟩]

private def gen19 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 0, 1]⟩,
  ⟨2, ![0, 0, 0, 1, 0]⟩,
  ⟨2, ![0, 0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 0, 2, 0]⟩,
  ⟨1, ![0, 0, 0, 2, 1]⟩,
  ⟨3, ![0, 1, 0, 0, 0]⟩,
  ⟨3, ![0, 1, 0, 0, 1]⟩,
  ⟨4, ![0, 1, 0, 1, 0]⟩,
  ⟨4, ![0, 1, 0, 1, 1]⟩,
  ⟨1, ![0, 1, 0, 2, 0]⟩,
  ⟨1, ![0, 1, 0, 2, 1]⟩,
  ⟨3, ![0, 2, 0, 0, 0]⟩,
  ⟨3, ![0, 2, 0, 0, 1]⟩,
  ⟨2, ![0, 2, 0, 1, 0]⟩,
  ⟨2, ![0, 2, 0, 1, 1]⟩,
  ⟨1, ![0, 3, 0, 0, 0]⟩,
  ⟨1, ![0, 3, 0, 0, 1]⟩,
  ⟨5, ![1, 0, 0, 0, 0]⟩,
  ⟨4, ![1, 0, 0, 0, 1]⟩,
  ⟨8, ![1, 0, 0, 1, 0]⟩,
  ⟨6, ![1, 0, 0, 1, 1]⟩,
  ⟨3, ![1, 0, 0, 2, 0]⟩,
  ⟨2, ![1, 0, 0, 2, 1]⟩,
  ⟨13, ![1, 1, 0, 0, 0]⟩,
  ⟨10, ![1, 1, 0, 0, 1]⟩,
  ⟨13, ![1, 1, 0, 1, 0]⟩,
  ⟨9, ![1, 1, 0, 1, 1]⟩,
  ⟨2, ![1, 1, 0, 2, 0]⟩,
  ⟨1, ![1, 1, 0, 2, 1]⟩,
  ⟨11, ![1, 2, 0, 0, 0]⟩,
  ⟨8, ![1, 2, 0, 0, 1]⟩,
  ⟨5, ![1, 2, 0, 1, 0]⟩,
  ⟨3, ![1, 2, 0, 1, 1]⟩,
  ⟨3, ![1, 3, 0, 0, 0]⟩,
  ⟨2, ![1, 3, 0, 0, 1]⟩,
  ⟨4, ![2, 0, 0, 0, 0]⟩,
  ⟨5, ![2, 0, 0, 0, 1]⟩,
  ⟨8, ![2, 0, 0, 1, 0]⟩,
  ⟨6, ![2, 0, 0, 1, 1]⟩,
  ⟨4, ![2, 0, 0, 2, 0]⟩,
  ⟨1, ![2, 0, 0, 2, 1]⟩,
  ⟨10, ![2, 1, 0, 0, 0]⟩,
  ⟨11, ![2, 1, 0, 0, 1]⟩,
  ⟨10, ![2, 1, 0, 1, 0]⟩,
  ⟨5, ![2, 1, 0, 1, 1]⟩,
  ⟨1, ![2, 1, 0, 2, 0]⟩,
  ⟨-1, ![2, 1, 0, 2, 1]⟩,
  ⟨8, ![2, 2, 0, 0, 0]⟩,
  ⟨7, ![2, 2, 0, 0, 1]⟩,
  ⟨1, ![2, 2, 0, 1, 0]⟩,
  ⟨-1, ![2, 2, 0, 1, 1]⟩,
  ⟨-1, ![2, 2, 0, 2, 0]⟩,
  ⟨2, ![2, 3, 0, 0, 0]⟩,
  ⟨1, ![2, 3, 0, 0, 1]⟩,
  ⟨-1, ![2, 3, 0, 1, 0]⟩,
  ⟨4, ![3, 0, 0, 0, 1]⟩,
  ⟨4, ![3, 0, 0, 1, 0]⟩,
  ⟨-3, ![3, 0, 0, 1, 1]⟩,
  ⟨3, ![3, 0, 0, 2, 0]⟩,
  ⟨-4, ![3, 0, 0, 2, 1]⟩,
  ⟨6, ![3, 1, 0, 0, 1]⟩,
  ⟨6, ![3, 1, 0, 1, 0]⟩,
  ⟨-4, ![3, 1, 0, 1, 1]⟩,
  ⟨2, ![3, 1, 0, 2, 0]⟩,
  ⟨-1, ![3, 1, 0, 2, 1]⟩,
  ⟨2, ![3, 2, 0, 0, 1]⟩,
  ⟨2, ![3, 2, 0, 1, 0]⟩,
  ⟨-1, ![3, 2, 0, 1, 1]⟩]

private def gen20 : List (Term 5) := [
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 1]⟩,
  ⟨2, ![1, 0, 0, 1, 0]⟩,
  ⟨2, ![1, 0, 0, 1, 1]⟩,
  ⟨1, ![1, 0, 0, 2, 0]⟩,
  ⟨1, ![1, 0, 0, 2, 1]⟩,
  ⟨3, ![1, 1, 0, 0, 0]⟩,
  ⟨3, ![1, 1, 0, 0, 1]⟩,
  ⟨4, ![1, 1, 0, 1, 0]⟩,
  ⟨4, ![1, 1, 0, 1, 1]⟩,
  ⟨1, ![1, 1, 0, 2, 0]⟩,
  ⟨1, ![1, 1, 0, 2, 1]⟩,
  ⟨3, ![1, 2, 0, 0, 0]⟩,
  ⟨3, ![1, 2, 0, 0, 1]⟩,
  ⟨2, ![1, 2, 0, 1, 0]⟩,
  ⟨2, ![1, 2, 0, 1, 1]⟩,
  ⟨1, ![1, 3, 0, 0, 0]⟩,
  ⟨1, ![1, 3, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 0]⟩,
  ⟨1, ![2, 0, 0, 0, 1]⟩,
  ⟨2, ![2, 0, 0, 1, 0]⟩,
  ⟨2, ![2, 0, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 2, 0]⟩,
  ⟨1, ![2, 0, 0, 2, 1]⟩,
  ⟨3, ![2, 1, 0, 0, 0]⟩,
  ⟨3, ![2, 1, 0, 0, 1]⟩,
  ⟨3, ![2, 1, 0, 1, 0]⟩,
  ⟨3, ![2, 1, 0, 1, 1]⟩,
  ⟨3, ![2, 2, 0, 0, 0]⟩,
  ⟨3, ![2, 2, 0, 0, 1]⟩,
  ⟨-1, ![2, 2, 0, 2, 0]⟩,
  ⟨-1, ![2, 2, 0, 2, 1]⟩,
  ⟨1, ![2, 3, 0, 0, 0]⟩,
  ⟨1, ![2, 3, 0, 0, 1]⟩,
  ⟨-1, ![2, 3, 0, 1, 0]⟩,
  ⟨-1, ![2, 3, 0, 1, 1]⟩,
  ⟨1, ![3, 0, 0, 0, 1]⟩,
  ⟨1, ![3, 0, 0, 1, 0]⟩,
  ⟨-1, ![3, 0, 0, 1, 1]⟩,
  ⟨1, ![3, 0, 0, 2, 0]⟩,
  ⟨-2, ![3, 0, 0, 2, 1]⟩,
  ⟨2, ![3, 1, 0, 0, 1]⟩,
  ⟨2, ![3, 1, 0, 1, 0]⟩,
  ⟨-2, ![3, 1, 0, 1, 1]⟩,
  ⟨1, ![3, 1, 0, 2, 0]⟩,
  ⟨-1, ![3, 1, 0, 2, 1]⟩,
  ⟨1, ![3, 2, 0, 0, 1]⟩,
  ⟨1, ![3, 2, 0, 1, 0]⟩,
  ⟨-1, ![3, 2, 0, 1, 1]⟩,
  ⟨1, ![3, 2, 0, 2, 1]⟩]

private def gen21 : List (Term 5) := [
  ⟨3, ![0, 0, 0, 0, 0]⟩,
  ⟨2, ![0, 0, 0, 0, 1]⟩,
  ⟨4, ![0, 0, 0, 1, 0]⟩,
  ⟨2, ![0, 0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 0, 2, 0]⟩,
  ⟨7, ![0, 0, 1, 0, 0]⟩,
  ⟨4, ![0, 0, 1, 0, 1]⟩,
  ⟨6, ![0, 0, 1, 1, 0]⟩,
  ⟨2, ![0, 0, 1, 1, 1]⟩,
  ⟨1, ![0, 0, 1, 2, 0]⟩,
  ⟨5, ![0, 0, 2, 0, 0]⟩,
  ⟨2, ![0, 0, 2, 0, 1]⟩,
  ⟨2, ![0, 0, 2, 1, 0]⟩,
  ⟨1, ![0, 0, 3, 0, 0]⟩,
  ⟨9, ![1, 0, 0, 0, 0]⟩,
  ⟨6, ![1, 0, 0, 0, 1]⟩,
  ⟨11, ![1, 0, 0, 1, 0]⟩,
  ⟨7, ![1, 0, 0, 1, 1]⟩,
  ⟨3, ![1, 0, 0, 2, 0]⟩,
  ⟨2, ![1, 0, 0, 2, 1]⟩,
  ⟨19, ![1, 0, 1, 0, 0]⟩,
  ⟨11, ![1, 0, 1, 0, 1]⟩,
  ⟨13, ![1, 0, 1, 1, 0]⟩,
  ⟨6, ![1, 0, 1, 1, 1]⟩,
  ⟨1, ![1, 0, 1, 2, 0]⟩,
  ⟨12, ![1, 0, 2, 0, 0]⟩,
  ⟨5, ![1, 0, 2, 0, 1]⟩,
  ⟨3, ![1, 0, 2, 1, 0]⟩,
  ⟨2, ![1, 0, 3, 0, 0]⟩,
  ⟨6, ![2, 0, 0, 0, 0]⟩,
  ⟨9, ![2, 0, 0, 0, 1]⟩,
  ⟨12, ![2, 0, 0, 1, 0]⟩,
  ⟨6, ![2, 0, 0, 1, 1]⟩,
  ⟨5, ![2, 0, 0, 2, 0]⟩,
  ⟨12, ![2, 0, 1, 0, 0]⟩,
  ⟨13, ![2, 0, 1, 0, 1]⟩,
  ⟨11, ![2, 0, 1, 1, 0]⟩,
  ⟨2, ![2, 0, 1, 1, 1]⟩,
  ⟨1, ![2, 0, 1, 2, 0]⟩,
  ⟨7, ![2, 0, 2, 0, 0]⟩,
  ⟨4, ![2, 0, 2, 0, 1]⟩,
  ⟨1, ![2, 0, 2, 1, 0]⟩,
  ⟨1, ![2, 0, 3, 0, 0]⟩,
  ⟨6, ![3, 0, 0, 0, 1]⟩,
  ⟨6, ![3, 0, 0, 1, 0]⟩,
  ⟨-3, ![3, 0, 0, 1, 1]⟩,
  ⟨3, ![3, 0, 0, 2, 0]⟩,
  ⟨-2, ![3, 0, 0, 2, 1]⟩,
  ⟨6, ![3, 0, 1, 0, 1]⟩,
  ⟨6, ![3, 0, 1, 1, 0]⟩,
  ⟨-2, ![3, 0, 1, 1, 1]⟩,
  ⟨1, ![3, 0, 1, 2, 0]⟩,
  ⟨1, ![3, 0, 2, 0, 1]⟩,
  ⟨1, ![3, 0, 2, 1, 0]⟩]

private def gen22 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 0, 1]⟩,
  ⟨2, ![0, 0, 0, 1, 0]⟩,
  ⟨2, ![0, 0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 0, 2, 0]⟩,
  ⟨1, ![0, 0, 0, 2, 1]⟩,
  ⟨3, ![0, 0, 1, 0, 0]⟩,
  ⟨3, ![0, 0, 1, 0, 1]⟩,
  ⟨4, ![0, 0, 1, 1, 0]⟩,
  ⟨4, ![0, 0, 1, 1, 1]⟩,
  ⟨1, ![0, 0, 1, 2, 0]⟩,
  ⟨1, ![0, 0, 1, 2, 1]⟩,
  ⟨3, ![0, 0, 2, 0, 0]⟩,
  ⟨3, ![0, 0, 2, 0, 1]⟩,
  ⟨2, ![0, 0, 2, 1, 0]⟩,
  ⟨2, ![0, 0, 2, 1, 1]⟩,
  ⟨1, ![0, 0, 3, 0, 0]⟩,
  ⟨1, ![0, 0, 3, 0, 1]⟩,
  ⟨5, ![1, 0, 0, 0, 0]⟩,
  ⟨4, ![1, 0, 0, 0, 1]⟩,
  ⟨8, ![1, 0, 0, 1, 0]⟩,
  ⟨6, ![1, 0, 0, 1, 1]⟩,
  ⟨3, ![1, 0, 0, 2, 0]⟩,
  ⟨2, ![1, 0, 0, 2, 1]⟩,
  ⟨13, ![1, 0, 1, 0, 0]⟩,
  ⟨10, ![1, 0, 1, 0, 1]⟩,
  ⟨13, ![1, 0, 1, 1, 0]⟩,
  ⟨9, ![1, 0, 1, 1, 1]⟩,
  ⟨2, ![1, 0, 1, 2, 0]⟩,
  ⟨1, ![1, 0, 1, 2, 1]⟩,
  ⟨11, ![1, 0, 2, 0, 0]⟩,
  ⟨8, ![1, 0, 2, 0, 1]⟩,
  ⟨5, ![1, 0, 2, 1, 0]⟩,
  ⟨3, ![1, 0, 2, 1, 1]⟩,
  ⟨3, ![1, 0, 3, 0, 0]⟩,
  ⟨2, ![1, 0, 3, 0, 1]⟩,
  ⟨4, ![2, 0, 0, 0, 0]⟩,
  ⟨5, ![2, 0, 0, 0, 1]⟩,
  ⟨8, ![2, 0, 0, 1, 0]⟩,
  ⟨6, ![2, 0, 0, 1, 1]⟩,
  ⟨4, ![2, 0, 0, 2, 0]⟩,
  ⟨1, ![2, 0, 0, 2, 1]⟩,
  ⟨10, ![2, 0, 1, 0, 0]⟩,
  ⟨11, ![2, 0, 1, 0, 1]⟩,
  ⟨10, ![2, 0, 1, 1, 0]⟩,
  ⟨5, ![2, 0, 1, 1, 1]⟩,
  ⟨1, ![2, 0, 1, 2, 0]⟩,
  ⟨-1, ![2, 0, 1, 2, 1]⟩,
  ⟨8, ![2, 0, 2, 0, 0]⟩,
  ⟨7, ![2, 0, 2, 0, 1]⟩,
  ⟨1, ![2, 0, 2, 1, 0]⟩,
  ⟨-1, ![2, 0, 2, 1, 1]⟩,
  ⟨-1, ![2, 0, 2, 2, 0]⟩,
  ⟨2, ![2, 0, 3, 0, 0]⟩,
  ⟨1, ![2, 0, 3, 0, 1]⟩,
  ⟨-1, ![2, 0, 3, 1, 0]⟩,
  ⟨4, ![3, 0, 0, 0, 1]⟩,
  ⟨4, ![3, 0, 0, 1, 0]⟩,
  ⟨-3, ![3, 0, 0, 1, 1]⟩,
  ⟨3, ![3, 0, 0, 2, 0]⟩,
  ⟨-4, ![3, 0, 0, 2, 1]⟩,
  ⟨6, ![3, 0, 1, 0, 1]⟩,
  ⟨6, ![3, 0, 1, 1, 0]⟩,
  ⟨-4, ![3, 0, 1, 1, 1]⟩,
  ⟨2, ![3, 0, 1, 2, 0]⟩,
  ⟨-1, ![3, 0, 1, 2, 1]⟩,
  ⟨2, ![3, 0, 2, 0, 1]⟩,
  ⟨2, ![3, 0, 2, 1, 0]⟩,
  ⟨-1, ![3, 0, 2, 1, 1]⟩]

private def gen23 : List (Term 5) := [
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 1]⟩,
  ⟨2, ![1, 0, 0, 1, 0]⟩,
  ⟨2, ![1, 0, 0, 1, 1]⟩,
  ⟨1, ![1, 0, 0, 2, 0]⟩,
  ⟨1, ![1, 0, 0, 2, 1]⟩,
  ⟨3, ![1, 0, 1, 0, 0]⟩,
  ⟨3, ![1, 0, 1, 0, 1]⟩,
  ⟨4, ![1, 0, 1, 1, 0]⟩,
  ⟨4, ![1, 0, 1, 1, 1]⟩,
  ⟨1, ![1, 0, 1, 2, 0]⟩,
  ⟨1, ![1, 0, 1, 2, 1]⟩,
  ⟨3, ![1, 0, 2, 0, 0]⟩,
  ⟨3, ![1, 0, 2, 0, 1]⟩,
  ⟨2, ![1, 0, 2, 1, 0]⟩,
  ⟨2, ![1, 0, 2, 1, 1]⟩,
  ⟨1, ![1, 0, 3, 0, 0]⟩,
  ⟨1, ![1, 0, 3, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 0]⟩,
  ⟨1, ![2, 0, 0, 0, 1]⟩,
  ⟨2, ![2, 0, 0, 1, 0]⟩,
  ⟨2, ![2, 0, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 2, 0]⟩,
  ⟨1, ![2, 0, 0, 2, 1]⟩,
  ⟨3, ![2, 0, 1, 0, 0]⟩,
  ⟨3, ![2, 0, 1, 0, 1]⟩,
  ⟨3, ![2, 0, 1, 1, 0]⟩,
  ⟨3, ![2, 0, 1, 1, 1]⟩,
  ⟨3, ![2, 0, 2, 0, 0]⟩,
  ⟨3, ![2, 0, 2, 0, 1]⟩,
  ⟨-1, ![2, 0, 2, 2, 0]⟩,
  ⟨-1, ![2, 0, 2, 2, 1]⟩,
  ⟨1, ![2, 0, 3, 0, 0]⟩,
  ⟨1, ![2, 0, 3, 0, 1]⟩,
  ⟨-1, ![2, 0, 3, 1, 0]⟩,
  ⟨-1, ![2, 0, 3, 1, 1]⟩,
  ⟨1, ![3, 0, 0, 0, 1]⟩,
  ⟨1, ![3, 0, 0, 1, 0]⟩,
  ⟨-1, ![3, 0, 0, 1, 1]⟩,
  ⟨1, ![3, 0, 0, 2, 0]⟩,
  ⟨-2, ![3, 0, 0, 2, 1]⟩,
  ⟨2, ![3, 0, 1, 0, 1]⟩,
  ⟨2, ![3, 0, 1, 1, 0]⟩,
  ⟨-2, ![3, 0, 1, 1, 1]⟩,
  ⟨1, ![3, 0, 1, 2, 0]⟩,
  ⟨-1, ![3, 0, 1, 2, 1]⟩,
  ⟨1, ![3, 0, 2, 0, 1]⟩,
  ⟨1, ![3, 0, 2, 1, 0]⟩,
  ⟨-1, ![3, 0, 2, 1, 1]⟩,
  ⟨1, ![3, 0, 2, 2, 1]⟩]

def generatorTerms : Fin 24 → List (Term 5) := ![
  gen0, gen1, gen2, gen3, gen4, gen5, gen6, gen7,
  gen8, gen9, gen10, gen11, gen12, gen13, gen14, gen15,
  gen16, gen17, gen18, gen19, gen20, gen21, gen22, gen23]

def divisor13 : List (Term 3) := [
  ⟨1, ![0, 0, 0]⟩,
  ⟨1, ![0, 0, 1]⟩,
  ⟨1, ![0, 1, 0]⟩,
  ⟨1, ![1, 0, 0]⟩,
  ⟨1, ![1, 0, 1]⟩,
  ⟨1, ![1, 1, 0]⟩,
  ⟨-1, ![1, 1, 1]⟩,
  ⟨1, ![2, 0, 1]⟩]

def cofactor13 : List (Term 3) := [
  ⟨1, ![0, 0, 0]⟩,
  ⟨1, ![0, 0, 1]⟩,
  ⟨2, ![0, 1, 0]⟩,
  ⟨1, ![0, 1, 1]⟩,
  ⟨1, ![0, 2, 0]⟩]

def divisor14 : List (Term 4) := [
  ⟨1, ![0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 1]⟩,
  ⟨2, ![0, 0, 1, 0]⟩,
  ⟨2, ![0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 2, 0]⟩,
  ⟨1, ![0, 0, 2, 1]⟩,
  ⟨2, ![0, 1, 0, 0]⟩,
  ⟨2, ![0, 1, 0, 1]⟩,
  ⟨2, ![0, 1, 1, 0]⟩,
  ⟨2, ![0, 1, 1, 1]⟩,
  ⟨1, ![0, 2, 0, 0]⟩,
  ⟨1, ![0, 2, 0, 1]⟩,
  ⟨1, ![1, 0, 0, 0]⟩,
  ⟨1, ![1, 0, 0, 1]⟩,
  ⟨2, ![1, 0, 1, 0]⟩,
  ⟨2, ![1, 0, 1, 1]⟩,
  ⟨1, ![1, 0, 2, 0]⟩,
  ⟨1, ![1, 0, 2, 1]⟩,
  ⟨2, ![1, 1, 0, 0]⟩,
  ⟨2, ![1, 1, 0, 1]⟩,
  ⟨1, ![1, 1, 1, 0]⟩,
  ⟨1, ![1, 1, 1, 1]⟩,
  ⟨-1, ![1, 1, 2, 0]⟩,
  ⟨-1, ![1, 1, 2, 1]⟩,
  ⟨1, ![1, 2, 0, 0]⟩,
  ⟨1, ![1, 2, 0, 1]⟩,
  ⟨-1, ![1, 2, 1, 0]⟩,
  ⟨-1, ![1, 2, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 1, 0]⟩,
  ⟨-1, ![2, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 2, 0]⟩,
  ⟨-2, ![2, 0, 2, 1]⟩,
  ⟨1, ![2, 1, 0, 1]⟩,
  ⟨1, ![2, 1, 1, 0]⟩,
  ⟨-1, ![2, 1, 1, 1]⟩,
  ⟨1, ![2, 1, 2, 1]⟩]

def cofactor14 : List (Term 4) := [
  ⟨1, ![0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 1]⟩,
  ⟨1, ![0, 1, 0, 0]⟩,
  ⟨1, ![0, 1, 0, 1]⟩]

def divisor16 : List (Term 4) := [
  ⟨1, ![0, 0, 0, 0]⟩,
  ⟨2, ![0, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 0, 2]⟩,
  ⟨2, ![0, 0, 1, 0]⟩,
  ⟨2, ![0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 2, 0]⟩,
  ⟨2, ![0, 1, 0, 0]⟩,
  ⟨2, ![0, 1, 0, 1]⟩,
  ⟨4, ![0, 1, 1, 0]⟩,
  ⟨1, ![0, 1, 1, 1]⟩,
  ⟨-1, ![0, 1, 1, 2]⟩,
  ⟨2, ![0, 1, 2, 0]⟩,
  ⟨-1, ![0, 1, 2, 1]⟩,
  ⟨1, ![0, 2, 0, 0]⟩,
  ⟨2, ![0, 2, 1, 0]⟩,
  ⟨-1, ![0, 2, 1, 1]⟩,
  ⟨1, ![0, 2, 2, 0]⟩,
  ⟨-1, ![0, 2, 2, 1]⟩,
  ⟨1, ![1, 0, 0, 0]⟩,
  ⟨2, ![1, 0, 0, 1]⟩,
  ⟨1, ![1, 0, 0, 2]⟩,
  ⟨2, ![1, 0, 1, 0]⟩,
  ⟨1, ![1, 0, 1, 1]⟩,
  ⟨-1, ![1, 0, 1, 2]⟩,
  ⟨1, ![1, 0, 2, 0]⟩,
  ⟨-1, ![1, 0, 2, 1]⟩,
  ⟨2, ![1, 1, 0, 0]⟩,
  ⟨1, ![1, 1, 0, 1]⟩,
  ⟨-1, ![1, 1, 0, 2]⟩,
  ⟨3, ![1, 1, 1, 0]⟩,
  ⟨1, ![1, 1, 1, 2]⟩,
  ⟨1, ![1, 1, 2, 0]⟩,
  ⟨-1, ![1, 1, 2, 1]⟩,
  ⟨1, ![1, 2, 0, 0]⟩,
  ⟨-1, ![1, 2, 0, 1]⟩,
  ⟨1, ![1, 2, 1, 0]⟩,
  ⟨-1, ![1, 2, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 2]⟩,
  ⟨1, ![2, 0, 1, 1]⟩,
  ⟨1, ![2, 1, 0, 1]⟩,
  ⟨1, ![2, 1, 1, 1]⟩,
  ⟨-1, ![2, 1, 1, 2]⟩]

def cofactor16 : List (Term 4) := [
  ⟨1, ![0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 1, 0]⟩,
  ⟨1, ![0, 1, 0, 0]⟩,
  ⟨1, ![0, 1, 1, 0]⟩]

def divisor17 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 0, 1]⟩,
  ⟨2, ![0, 0, 0, 1, 0]⟩,
  ⟨2, ![0, 0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 0, 2, 0]⟩,
  ⟨1, ![0, 0, 0, 2, 1]⟩,
  ⟨2, ![0, 0, 1, 0, 0]⟩,
  ⟨2, ![0, 0, 1, 0, 1]⟩,
  ⟨2, ![0, 0, 1, 1, 0]⟩,
  ⟨2, ![0, 0, 1, 1, 1]⟩,
  ⟨1, ![0, 0, 2, 0, 0]⟩,
  ⟨1, ![0, 0, 2, 0, 1]⟩,
  ⟨2, ![0, 1, 0, 0, 0]⟩,
  ⟨2, ![0, 1, 0, 0, 1]⟩,
  ⟨2, ![0, 1, 0, 1, 0]⟩,
  ⟨2, ![0, 1, 0, 1, 1]⟩,
  ⟨4, ![0, 1, 1, 0, 0]⟩,
  ⟨4, ![0, 1, 1, 0, 1]⟩,
  ⟨1, ![0, 1, 1, 1, 0]⟩,
  ⟨1, ![0, 1, 1, 1, 1]⟩,
  ⟨-1, ![0, 1, 1, 2, 0]⟩,
  ⟨-1, ![0, 1, 1, 2, 1]⟩,
  ⟨2, ![0, 1, 2, 0, 0]⟩,
  ⟨2, ![0, 1, 2, 0, 1]⟩,
  ⟨-1, ![0, 1, 2, 1, 0]⟩,
  ⟨-1, ![0, 1, 2, 1, 1]⟩,
  ⟨1, ![0, 2, 0, 0, 0]⟩,
  ⟨1, ![0, 2, 0, 0, 1]⟩,
  ⟨2, ![0, 2, 1, 0, 0]⟩,
  ⟨2, ![0, 2, 1, 0, 1]⟩,
  ⟨-1, ![0, 2, 1, 1, 0]⟩,
  ⟨-1, ![0, 2, 1, 1, 1]⟩,
  ⟨1, ![0, 2, 2, 0, 0]⟩,
  ⟨1, ![0, 2, 2, 0, 1]⟩,
  ⟨-1, ![0, 2, 2, 1, 0]⟩,
  ⟨-1, ![0, 2, 2, 1, 1]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨1, ![1, 0, 0, 0, 1]⟩,
  ⟨2, ![1, 0, 0, 1, 0]⟩,
  ⟨2, ![1, 0, 0, 1, 1]⟩,
  ⟨1, ![1, 0, 0, 2, 0]⟩,
  ⟨1, ![1, 0, 0, 2, 1]⟩,
  ⟨2, ![1, 0, 1, 0, 0]⟩,
  ⟨2, ![1, 0, 1, 0, 1]⟩,
  ⟨1, ![1, 0, 1, 1, 0]⟩,
  ⟨1, ![1, 0, 1, 1, 1]⟩,
  ⟨-1, ![1, 0, 1, 2, 0]⟩,
  ⟨-1, ![1, 0, 1, 2, 1]⟩,
  ⟨1, ![1, 0, 2, 0, 0]⟩,
  ⟨1, ![1, 0, 2, 0, 1]⟩,
  ⟨-1, ![1, 0, 2, 1, 0]⟩,
  ⟨-1, ![1, 0, 2, 1, 1]⟩,
  ⟨2, ![1, 1, 0, 0, 0]⟩,
  ⟨2, ![1, 1, 0, 0, 1]⟩,
  ⟨1, ![1, 1, 0, 1, 0]⟩,
  ⟨1, ![1, 1, 0, 1, 1]⟩,
  ⟨-1, ![1, 1, 0, 2, 0]⟩,
  ⟨-1, ![1, 1, 0, 2, 1]⟩,
  ⟨3, ![1, 1, 1, 0, 0]⟩,
  ⟨3, ![1, 1, 1, 0, 1]⟩,
  ⟨1, ![1, 1, 1, 2, 0]⟩,
  ⟨1, ![1, 1, 1, 2, 1]⟩,
  ⟨1, ![1, 1, 2, 0, 0]⟩,
  ⟨1, ![1, 1, 2, 0, 1]⟩,
  ⟨-1, ![1, 1, 2, 1, 0]⟩,
  ⟨-1, ![1, 1, 2, 1, 1]⟩,
  ⟨1, ![1, 2, 0, 0, 0]⟩,
  ⟨1, ![1, 2, 0, 0, 1]⟩,
  ⟨-1, ![1, 2, 0, 1, 0]⟩,
  ⟨-1, ![1, 2, 0, 1, 1]⟩,
  ⟨1, ![1, 2, 1, 0, 0]⟩,
  ⟨1, ![1, 2, 1, 0, 1]⟩,
  ⟨-1, ![1, 2, 1, 1, 0]⟩,
  ⟨-1, ![1, 2, 1, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 1, 0]⟩,
  ⟨-1, ![2, 0, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 0, 2, 0]⟩,
  ⟨-2, ![2, 0, 0, 2, 1]⟩,
  ⟨1, ![2, 0, 1, 0, 1]⟩,
  ⟨1, ![2, 0, 1, 1, 0]⟩,
  ⟨-1, ![2, 0, 1, 1, 1]⟩,
  ⟨1, ![2, 0, 1, 2, 1]⟩,
  ⟨1, ![2, 1, 0, 0, 1]⟩,
  ⟨1, ![2, 1, 0, 1, 0]⟩,
  ⟨-1, ![2, 1, 0, 1, 1]⟩,
  ⟨1, ![2, 1, 0, 2, 1]⟩,
  ⟨1, ![2, 1, 1, 0, 1]⟩,
  ⟨1, ![2, 1, 1, 1, 0]⟩,
  ⟨-1, ![2, 1, 1, 1, 1]⟩,
  ⟨-1, ![2, 1, 1, 2, 0]⟩]

def cofactor17 : List (Term 5) := [
  ⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 1, 0, 0]⟩,
  ⟨1, ![0, 0, 1, 0, 1]⟩,
  ⟨1, ![0, 1, 0, 0, 0]⟩,
  ⟨1, ![0, 1, 0, 0, 1]⟩,
  ⟨1, ![0, 1, 1, 0, 0]⟩,
  ⟨1, ![0, 1, 1, 0, 1]⟩]

def donor2 : List (Term 4) := [
  ⟨3, ![0, 0, 0, 0]⟩,
  ⟨2, ![0, 0, 0, 1]⟩,
  ⟨4, ![0, 0, 1, 0]⟩,
  ⟨2, ![0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 2, 0]⟩,
  ⟨7, ![0, 1, 0, 0]⟩,
  ⟨4, ![0, 1, 0, 1]⟩,
  ⟨6, ![0, 1, 1, 0]⟩,
  ⟨2, ![0, 1, 1, 1]⟩,
  ⟨1, ![0, 1, 2, 0]⟩,
  ⟨5, ![0, 2, 0, 0]⟩,
  ⟨2, ![0, 2, 0, 1]⟩,
  ⟨2, ![0, 2, 1, 0]⟩,
  ⟨1, ![0, 3, 0, 0]⟩,
  ⟨9, ![1, 0, 0, 0]⟩,
  ⟨6, ![1, 0, 0, 1]⟩,
  ⟨11, ![1, 0, 1, 0]⟩,
  ⟨7, ![1, 0, 1, 1]⟩,
  ⟨3, ![1, 0, 2, 0]⟩,
  ⟨2, ![1, 0, 2, 1]⟩,
  ⟨19, ![1, 1, 0, 0]⟩,
  ⟨11, ![1, 1, 0, 1]⟩,
  ⟨13, ![1, 1, 1, 0]⟩,
  ⟨6, ![1, 1, 1, 1]⟩,
  ⟨1, ![1, 1, 2, 0]⟩,
  ⟨12, ![1, 2, 0, 0]⟩,
  ⟨5, ![1, 2, 0, 1]⟩,
  ⟨3, ![1, 2, 1, 0]⟩,
  ⟨2, ![1, 3, 0, 0]⟩,
  ⟨6, ![2, 0, 0, 0]⟩,
  ⟨9, ![2, 0, 0, 1]⟩,
  ⟨12, ![2, 0, 1, 0]⟩,
  ⟨6, ![2, 0, 1, 1]⟩,
  ⟨5, ![2, 0, 2, 0]⟩,
  ⟨12, ![2, 1, 0, 0]⟩,
  ⟨13, ![2, 1, 0, 1]⟩,
  ⟨11, ![2, 1, 1, 0]⟩,
  ⟨2, ![2, 1, 1, 1]⟩,
  ⟨1, ![2, 1, 2, 0]⟩,
  ⟨7, ![2, 2, 0, 0]⟩,
  ⟨4, ![2, 2, 0, 1]⟩,
  ⟨1, ![2, 2, 1, 0]⟩,
  ⟨1, ![2, 3, 0, 0]⟩,
  ⟨6, ![3, 0, 0, 1]⟩,
  ⟨6, ![3, 0, 1, 0]⟩,
  ⟨-3, ![3, 0, 1, 1]⟩,
  ⟨3, ![3, 0, 2, 0]⟩,
  ⟨-2, ![3, 0, 2, 1]⟩,
  ⟨6, ![3, 1, 0, 1]⟩,
  ⟨6, ![3, 1, 1, 0]⟩,
  ⟨-2, ![3, 1, 1, 1]⟩,
  ⟨1, ![3, 1, 2, 0]⟩,
  ⟨1, ![3, 2, 0, 1]⟩,
  ⟨1, ![3, 2, 1, 0]⟩]

def donor3 : List (Term 4) := [
  ⟨1, ![0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 1]⟩,
  ⟨2, ![0, 0, 1, 0]⟩,
  ⟨2, ![0, 0, 1, 1]⟩,
  ⟨1, ![0, 0, 2, 0]⟩,
  ⟨1, ![0, 0, 2, 1]⟩,
  ⟨3, ![0, 1, 0, 0]⟩,
  ⟨3, ![0, 1, 0, 1]⟩,
  ⟨4, ![0, 1, 1, 0]⟩,
  ⟨4, ![0, 1, 1, 1]⟩,
  ⟨1, ![0, 1, 2, 0]⟩,
  ⟨1, ![0, 1, 2, 1]⟩,
  ⟨3, ![0, 2, 0, 0]⟩,
  ⟨3, ![0, 2, 0, 1]⟩,
  ⟨2, ![0, 2, 1, 0]⟩,
  ⟨2, ![0, 2, 1, 1]⟩,
  ⟨1, ![0, 3, 0, 0]⟩,
  ⟨1, ![0, 3, 0, 1]⟩,
  ⟨5, ![1, 0, 0, 0]⟩,
  ⟨4, ![1, 0, 0, 1]⟩,
  ⟨8, ![1, 0, 1, 0]⟩,
  ⟨6, ![1, 0, 1, 1]⟩,
  ⟨3, ![1, 0, 2, 0]⟩,
  ⟨2, ![1, 0, 2, 1]⟩,
  ⟨13, ![1, 1, 0, 0]⟩,
  ⟨10, ![1, 1, 0, 1]⟩,
  ⟨13, ![1, 1, 1, 0]⟩,
  ⟨9, ![1, 1, 1, 1]⟩,
  ⟨2, ![1, 1, 2, 0]⟩,
  ⟨1, ![1, 1, 2, 1]⟩,
  ⟨11, ![1, 2, 0, 0]⟩,
  ⟨8, ![1, 2, 0, 1]⟩,
  ⟨5, ![1, 2, 1, 0]⟩,
  ⟨3, ![1, 2, 1, 1]⟩,
  ⟨3, ![1, 3, 0, 0]⟩,
  ⟨2, ![1, 3, 0, 1]⟩,
  ⟨4, ![2, 0, 0, 0]⟩,
  ⟨5, ![2, 0, 0, 1]⟩,
  ⟨8, ![2, 0, 1, 0]⟩,
  ⟨6, ![2, 0, 1, 1]⟩,
  ⟨4, ![2, 0, 2, 0]⟩,
  ⟨1, ![2, 0, 2, 1]⟩,
  ⟨10, ![2, 1, 0, 0]⟩,
  ⟨11, ![2, 1, 0, 1]⟩,
  ⟨10, ![2, 1, 1, 0]⟩,
  ⟨5, ![2, 1, 1, 1]⟩,
  ⟨1, ![2, 1, 2, 0]⟩,
  ⟨-1, ![2, 1, 2, 1]⟩,
  ⟨8, ![2, 2, 0, 0]⟩,
  ⟨7, ![2, 2, 0, 1]⟩,
  ⟨1, ![2, 2, 1, 0]⟩,
  ⟨-1, ![2, 2, 1, 1]⟩,
  ⟨-1, ![2, 2, 2, 0]⟩,
  ⟨2, ![2, 3, 0, 0]⟩,
  ⟨1, ![2, 3, 0, 1]⟩,
  ⟨-1, ![2, 3, 1, 0]⟩,
  ⟨4, ![3, 0, 0, 1]⟩,
  ⟨4, ![3, 0, 1, 0]⟩,
  ⟨-3, ![3, 0, 1, 1]⟩,
  ⟨3, ![3, 0, 2, 0]⟩,
  ⟨-4, ![3, 0, 2, 1]⟩,
  ⟨6, ![3, 1, 0, 1]⟩,
  ⟨6, ![3, 1, 1, 0]⟩,
  ⟨-4, ![3, 1, 1, 1]⟩,
  ⟨2, ![3, 1, 2, 0]⟩,
  ⟨-1, ![3, 1, 2, 1]⟩,
  ⟨2, ![3, 2, 0, 1]⟩,
  ⟨2, ![3, 2, 1, 0]⟩,
  ⟨-1, ![3, 2, 1, 1]⟩]

def donor4 : List (Term 4) := [
  ⟨1, ![1, 0, 0, 0]⟩,
  ⟨1, ![1, 0, 0, 1]⟩,
  ⟨2, ![1, 0, 1, 0]⟩,
  ⟨2, ![1, 0, 1, 1]⟩,
  ⟨1, ![1, 0, 2, 0]⟩,
  ⟨1, ![1, 0, 2, 1]⟩,
  ⟨3, ![1, 1, 0, 0]⟩,
  ⟨3, ![1, 1, 0, 1]⟩,
  ⟨4, ![1, 1, 1, 0]⟩,
  ⟨4, ![1, 1, 1, 1]⟩,
  ⟨1, ![1, 1, 2, 0]⟩,
  ⟨1, ![1, 1, 2, 1]⟩,
  ⟨3, ![1, 2, 0, 0]⟩,
  ⟨3, ![1, 2, 0, 1]⟩,
  ⟨2, ![1, 2, 1, 0]⟩,
  ⟨2, ![1, 2, 1, 1]⟩,
  ⟨1, ![1, 3, 0, 0]⟩,
  ⟨1, ![1, 3, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 0]⟩,
  ⟨1, ![2, 0, 0, 1]⟩,
  ⟨2, ![2, 0, 1, 0]⟩,
  ⟨2, ![2, 0, 1, 1]⟩,
  ⟨1, ![2, 0, 2, 0]⟩,
  ⟨1, ![2, 0, 2, 1]⟩,
  ⟨3, ![2, 1, 0, 0]⟩,
  ⟨3, ![2, 1, 0, 1]⟩,
  ⟨3, ![2, 1, 1, 0]⟩,
  ⟨3, ![2, 1, 1, 1]⟩,
  ⟨3, ![2, 2, 0, 0]⟩,
  ⟨3, ![2, 2, 0, 1]⟩,
  ⟨-1, ![2, 2, 2, 0]⟩,
  ⟨-1, ![2, 2, 2, 1]⟩,
  ⟨1, ![2, 3, 0, 0]⟩,
  ⟨1, ![2, 3, 0, 1]⟩,
  ⟨-1, ![2, 3, 1, 0]⟩,
  ⟨-1, ![2, 3, 1, 1]⟩,
  ⟨1, ![3, 0, 0, 1]⟩,
  ⟨1, ![3, 0, 1, 0]⟩,
  ⟨-1, ![3, 0, 1, 1]⟩,
  ⟨1, ![3, 0, 2, 0]⟩,
  ⟨-2, ![3, 0, 2, 1]⟩,
  ⟨2, ![3, 1, 0, 1]⟩,
  ⟨2, ![3, 1, 1, 0]⟩,
  ⟨-2, ![3, 1, 1, 1]⟩,
  ⟨1, ![3, 1, 2, 0]⟩,
  ⟨-1, ![3, 1, 2, 1]⟩,
  ⟨1, ![3, 2, 0, 1]⟩,
  ⟨1, ![3, 2, 1, 0]⟩,
  ⟨-1, ![3, 2, 1, 1]⟩,
  ⟨1, ![3, 2, 2, 1]⟩]

end OMA.MDO4.SixTwoSingletonData

namespace OMA.MDO4.SparseSpecialSingletonGenerators

open scoped BigOperators

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost expectation exceptional)

open SectionPolynomial (Term value)

open SectionExpression (Expr)

open SectionFactorBudget (PositiveOnBudget positive_factor)

open SectionEmbedding (liftTable restrict_budget value_lift)

open FiveChamberCertificate (constant coordinate sub scale)

open FiveChamberCoordinates (power)

open FiveChamberGenerators (differenceSquare differenceSquare_nonneg lift_pos)

open BudgetSymmetry (stabilizerUnitary)

open SixTwoSingletonCosts (shifted_dff_pos)

open SixTwoSingletonData

abbrev normalizedAxes : Fin 5 ↪ Fin 13 := FiveSectionData.axes 37

private def mergedMap : Fin 4 ↪ Fin 5 := ⟨![0,1,2,3], by decide +kernel⟩

private def tripleMap : Fin 3 ↪ Fin 5 := ⟨![0,1,3], by decide +kernel⟩

private def lowerMap : Fin 4 ↪ Fin 5 := ⟨![0,1,3,4], by decide +kernel⟩

private def otherMap : Fin 4 ↪ Fin 5 := ⟨![0,2,3,4], by decide +kernel⟩

private def shifted (first second : Bool) : Expr 5 :=
  .add (.add (coordinate 4) (if first then coordinate 1 else constant 0))
    (if second then coordinate 2 else constant 0)

private def delta (first second : Bool) : Expr 5 :=
  let H := shifted first second
  let a := coordinate 0
  let f := coordinate 3
  let one := constant 1
  .add (.mul (.add one f) (.add one H)) (.mul a (sub one (.mul f H)))

private def psi (first second : Bool) : Expr 5 :=
  let H := shifted first second
  let a := coordinate 0
  let f := coordinate 3
  let one := constant 1
  let a2 := power a 2
  .add (.add (.mul (.add (.add a2 a) one) (.add f H)) (.add one a))
    (.mul (.mul (sub (.add one a) (scale 2 a2)) f) H)

private theorem shifted_pos (U : Unitary4) (first second : Bool) (x : Fin 5 → ℝ)
    (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (normalizedAxes i)) <
      -expectation (weight U) exceptional) :
    0 < (delta first second).value x ∧ 0 < (psi first second).value x := by
  have hcost : let m := ordinaryCost (weight U)
      x 0*m 0+x 1*m 3+x 2*m 4+x 3*m 9+x 4*m 10 < -expectation (weight U) exceptional := by
    rw [Fin.sum_univ_five] at hc
    exact hc
  have h := shifted_dff_pos U first second (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) hcost
  cases first <;> cases second <;> simpa [delta, psi, shifted, Expr.value, add_assoc] using h

private theorem face13 : PositiveOnBudget (TripleSectionData.axes 8) divisor13 :=
  positive_factor _ (TripleSectionData.terms 8) _ cofactor13
    (fun U x hx hc => SparseSpecialFour.triple8 U x hx hc) (by decide +kernel) (by decide +kernel)

private theorem face14 : PositiveOnBudget (FourSectionData.axes 28) divisor14 :=
  positive_factor _ (FourSectionData.terms 28) _ cofactor14
    (fun U x hx hc => SparseSpecialFour.row28 U x hx hc) (by decide +kernel) (by decide +kernel)

private theorem face16 : PositiveOnBudget (FourSectionData.axes 14) divisor16 :=
  positive_factor _ (FourSectionData.terms 14) _ cofactor16
    (fun U x hx hc => SparseSpecialFour.row14 U x hx hc) (by decide +kernel) (by decide +kernel)

theorem face17 : PositiveOnBudget normalizedAxes divisor17 :=
  positive_factor _ (FiveSectionData.terms 37) _ cofactor17 CompactFiveFractional.evaluate_pos
    (by decide +kernel) (by decide +kernel)

private def donors : Fin 3 → List (Term 4) := ![donor2,donor3,donor4]

private theorem donor_identity (j : Fin 3) (v : Fin 4 → ℝ) :
    (FivePrincipalBernstein.bernsteinDonor j).value v = 12*value v (donors j) := by
  have h : ∀ i : Fin 3, SectionExpression.check 3 (FivePrincipalBernstein.bernsteinDonor i)
      (scale 12 (.table (donors i))) = true := by decide +kernel
  simpa [Expr.value] using SectionExpression.value_eq_of_check 3 _ _ (h j) v

private theorem donor_nonneg (U : Unitary4) (r : Fin 24) (f : Fin 4 ↪ Fin 5)
    (haxes : ∀ i, ContactOrbitData.axis r (FourSectionData.axes 28 i) = normalizedAxes (f i))
    (j : Fin 3) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (normalizedAxes i)) <
      -expectation (weight U) exceptional) :
    0 ≤ (Expr.table (liftTable f (donors j))).value x := by
  let V := stabilizerUnitary r U
  let v : Fin 4 → ℝ := x ∘ f
  have hpart := restrict_budget U r (FourSectionData.axes 28) normalizedAxes f haxes x hx hc
  rw [Fin.sum_univ_four] at hpart
  have hp := FivePrincipalBernstein.bernsteinRow_nonneg V ⟨j.val+2, by omega⟩
    (hx (f 0)) (hx (f 1)) (hx (f 2)) (hx (f 3)) hpart
  have hv : (![v 0,v 1,v 2,v 3] : Fin 4 → ℝ) = v := by
    funext i
    fin_cases i <;> rfl
  have hid := FivePrincipalBernstein.bernsteinDonor_value j (v 0) (v 1) (v 2) (v 3)
  rw [hv, donor_identity] at hid
  change 0 ≤ FivePrincipalBernstein.bernsteinRow ⟨j.val+2, by omega⟩ (v 0) (v 1) (v 2) (v 3) at hp
  rw [← hid] at hp
  simp only [Expr.value, value_lift f f.injective]
  linarith only [hp]

def generator (j : Fin 24) : Expr 5 := .table (generatorTerms j)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem generator_nonneg (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (normalizedAxes i)) <
      -expectation (weight U) exceptional) (j : Fin 24) : 0 ≤ (generator j).value x := by
  have hgen (i : Fin 24) (e : Expr 5) (he : SectionExpression.check 3 (generator i) e = true)
      (h : 0 ≤ e.value x) : 0 ≤ (generator i).value x :=
    (SectionExpression.value_eq_of_check 3 _ _ he x).symm ▸ h
  have hlabels : ∀ i, ContactOrbitData.axis 0 (SixChamberMergedCosts.labels i) =
      normalizedAxes (mergedMap i) := by decide +kernel
  have hface14 (r : Fin 24) (f : Fin 4 ↪ Fin 5)
      (haxes : ∀ i, ContactOrbitData.axis r (FourSectionData.axes 28 i) = normalizedAxes (f i)) :=
    (lift_pos U r (FourSectionData.axes 28) normalizedAxes f f.injective haxes _ face14 x hx hc).le
  have hdonor (r : Fin 24) (f : Fin 4 ↪ Fin 5)
      (haxes : ∀ i, ContactOrbitData.axis r (FourSectionData.axes 28 i) = normalizedAxes (f i))
      (i : Fin 3) := donor_nonneg U r f haxes i x hx hc
  have hmap : ∀ i, ContactOrbitData.axis 0 (FourSectionData.axes 28 i) = normalizedAxes (lowerMap i) :=
    by decide +kernel
  have hother : ∀ i, ContactOrbitData.axis 7 (FourSectionData.axes 28 i) = normalizedAxes (otherMap i) :=
    by decide +kernel
  fin_cases j
  · exact hgen 0 _ (by decide +kernel)
      (SixChamberMergedCosts.merged_nonneg U normalizedAxes 0 mergedMap hlabels x hx hc)
  · exact hgen 1 _ (by decide +kernel)
      (SixChamberMergedCosts.shifted_pos U true normalizedAxes 0 mergedMap hlabels x hx hc).le
  · exact hgen 2 _ (by decide +kernel)
      (SixChamberMergedCosts.shifted_pos U false normalizedAxes 0 mergedMap hlabels x hx hc).le
  · refine hgen 3 (power (sub (constant 1) (coordinate 0)) 2) (by decide +kernel) ?_
    simp only [FiveChamberCoordinates.power_value, FiveChamberCertificate.sub_value,
      FiveChamberCertificate.constant_value, FiveChamberCertificate.coordinate_value, Int.cast_one]
    exact sq_nonneg _
  · exact hgen 4 _ (by decide +kernel) (differenceSquare_nonneg x 0 2 1 1)
  · exact hgen 5 _ (by decide +kernel) (differenceSquare_nonneg x 1 2 1 1)
  · exact hgen 6 _ (by decide +kernel) (shifted_pos U false false x hx hc).1.le
  · exact hgen 7 _ (by decide +kernel) (shifted_pos U true false x hx hc).1.le
  · exact hgen 8 _ (by decide +kernel) (shifted_pos U false true x hx hc).1.le
  · exact hgen 9 _ (by decide +kernel) (shifted_pos U true true x hx hc).1.le
  · exact hgen 10 _ (by decide +kernel) (shifted_pos U false false x hx hc).2.le
  · exact hgen 11 _ (by decide +kernel) (shifted_pos U false true x hx hc).2.le
  · exact hgen 12 _ (by decide +kernel) (shifted_pos U true true x hx hc).2.le
  · exact hgen 13 _ (by decide +kernel)
      (lift_pos U 0 (TripleSectionData.axes 8) normalizedAxes tripleMap tripleMap.injective
        (by decide +kernel) _ face13 x hx hc).le
  · exact hgen 14 _ (by decide +kernel) (hface14 0 lowerMap hmap)
  · exact hgen 15 _ (by decide +kernel) (hface14 7 otherMap hother)
  · exact hgen 16 _ (by decide +kernel)
      (lift_pos U 0 (FourSectionData.axes 14) normalizedAxes mergedMap mergedMap.injective
        (by decide +kernel) _ face16 x hx hc).le
  · exact hgen 17 (.table divisor17) (by decide +kernel)
      (by simpa only [Expr.value, SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
        using (face17 U x hx hc).le)
  · exact hgen 18 _ (by decide +kernel) (hdonor 0 lowerMap hmap 0)
  · exact hgen 19 _ (by decide +kernel) (hdonor 0 lowerMap hmap 1)
  · exact hgen 20 _ (by decide +kernel) (hdonor 0 lowerMap hmap 2)
  · exact hgen 21 _ (by decide +kernel) (hdonor 7 otherMap hother 0)
  · exact hgen 22 _ (by decide +kernel) (hdonor 7 otherMap hother 1)
  · exact hgen 23 _ (by decide +kernel) (hdonor 7 otherMap hother 2)

end OMA.MDO4.SparseSpecialSingletonGenerators

namespace OMA.MDO4.SparseSpecialSingletonMiddle

open scoped Matrix

open SectionPolynomial (value)

open SixTwoSingletonData (row)

open SparseSpecialSingletonGenerators (generator)

open CompactChamberTable (Certificate constTable)

set_option maxRecDepth 140000 in
set_option maxHeartbeats 160000000 in
private def certificate1 : Certificate 5 24 :=
  ⟨row 1, constTable 2,
   ![[],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [⟨1, ![1, 0, 0, 0, 0]⟩],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   []],
   [], 12, ![3, 3, 3, 2, 1], 10⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 160000000 in
private def certificate2 : Certificate 5 24 :=
  ⟨row 2, constTable 2,
   ![[],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [⟨3, ![1, 0, 0, 0, 0]⟩,
    ⟨2, ![1, 0, 1, 0, 0]⟩],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [⟨2, ![0, 0, 0, 0, 0]⟩],
   [],
   [],
   [],
   [],
   []],
   [], 24, ![3, 3, 3, 2, 1], 12⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 160000000 in
private def certificate3 : Certificate 5 24 :=
  ⟨row 3, constTable 8,
   ![[⟨8, ![1, 1, 0, 1, 0]⟩,
    ⟨1, ![2, 0, 1, 1, 0]⟩,
    ⟨8, ![2, 1, 0, 0, 1]⟩,
    ⟨1, ![2, 1, 0, 1, 0]⟩],
   [],
   [],
   [],
   [],
   [⟨1, ![3, 0, 0, 2, 0]⟩],
   [⟨4, ![1, 2, 0, 1, 0]⟩],
   [],
   [⟨4, ![0, 1, 0, 1, 0]⟩],
   [⟨4, ![1, 2, 0, 0, 0]⟩],
   [⟨12, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 1, 0, 0]⟩,
    ⟨33, ![1, 1, 0, 0, 0]⟩,
    ⟨8, ![1, 1, 1, 0, 0]⟩],
   [],
   [],
   [⟨4, ![1, 2, 0, 0, 0]⟩],
   [⟨4, ![0, 1, 0, 0, 0]⟩],
   [],
   [],
   [],
   [⟨1, ![0, 0, 0, 0, 0]⟩],
   [],
   [],
   [⟨23, ![0, 0, 0, 0, 0]⟩,
    ⟨4, ![0, 1, 0, 0, 0]⟩],
   [⟨8, ![0, 0, 0, 0, 0]⟩],
   []],
   [], 80, ![3, 3, 3, 2, 1], 16⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 160000000 in
private def certificate4 : Certificate 5 24 :=
  ⟨row 4, constTable 462,
   ![[⟨208, ![1, 1, 1, 1, 0]⟩,
    ⟨716, ![2, 0, 1, 0, 1]⟩,
    ⟨716, ![2, 1, 0, 0, 1]⟩,
    ⟨404, ![2, 1, 1, 0, 1]⟩],
   [],
   [],
   [⟨336, ![1, 0, 0, 2, 1]⟩,
    ⟨276, ![1, 1, 1, 2, 1]⟩],
   [],
   [],
   [],
   [⟨208, ![0, 0, 1, 1, 0]⟩],
   [⟨300, ![0, 1, 0, 1, 0]⟩],
   [⟨254, ![1, 1, 1, 1, 0]⟩],
   [⟨254, ![0, 0, 1, 1, 0]⟩,
    ⟨162, ![0, 1, 0, 1, 0]⟩,
    ⟨720, ![1, 0, 0, 0, 0]⟩,
    ⟨1235, ![1, 0, 1, 0, 0]⟩,
    ⟨1695, ![1, 1, 0, 0, 0]⟩,
    ⟨1122, ![1, 1, 1, 0, 0]⟩,
    ⟨133, ![1, 1, 2, 0, 0]⟩,
    ⟨133, ![1, 2, 1, 0, 0]⟩],
   [],
   [],
   [],
   [⟨208, ![1, 0, 1, 0, 0]⟩,
    ⟨368, ![1, 1, 0, 0, 0]⟩],
   [⟨368, ![1, 0, 1, 0, 0]⟩,
    ⟨24, ![1, 1, 0, 0, 0]⟩],
   [⟨116, ![1, 0, 0, 0, 0]⟩,
    ⟨716, ![1, 0, 1, 0, 0]⟩,
    ⟨716, ![1, 1, 0, 0, 0]⟩],
   [⟨46, ![0, 0, 0, 0, 0]⟩,
    ⟨1084, ![1, 0, 0, 0, 0]⟩],
   [⟨96, ![0, 0, 0, 0, 0]⟩],
   [⟨670, ![0, 0, 0, 0, 0]⟩,
    ⟨254, ![0, 0, 1, 0, 0]⟩],
   [⟨94, ![0, 0, 0, 0, 0]⟩],
   [⟨740, ![0, 0, 0, 0, 0]⟩,
    ⟨184, ![0, 1, 0, 0, 0]⟩],
   [⟨670, ![0, 0, 0, 0, 0]⟩,
    ⟨254, ![0, 1, 0, 0, 0]⟩],
   [⟨94, ![0, 0, 0, 0, 0]⟩]],
   [], 3036, ![3, 3, 3, 2, 1], 22⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 160000000 in
private def certificate5 : Certificate 5 24 :=
  ⟨row 5, constTable 1404,
   ![[⟨40, ![0, 1, 1, 1, 0]⟩,
    ⟨532, ![1, 1, 1, 1, 0]⟩,
    ⟨3834, ![2, 0, 0, 0, 1]⟩,
    ⟨2268, ![2, 0, 1, 0, 1]⟩,
    ⟨2268, ![2, 1, 0, 0, 1]⟩,
    ⟨720, ![2, 1, 1, 0, 1]⟩],
   [⟨304, ![0, 1, 0, 1, 0]⟩,
    ⟨108, ![2, 1, 0, 1, 0]⟩],
   [⟨304, ![0, 0, 1, 1, 0]⟩,
    ⟨108, ![2, 0, 1, 1, 0]⟩],
   [⟨1152, ![1, 0, 0, 2, 1]⟩,
    ⟨1872, ![1, 1, 1, 2, 1]⟩,
    ⟨804, ![1, 1, 2, 2, 1]⟩,
    ⟨804, ![1, 2, 1, 2, 1]⟩],
   [],
   [],
   [⟨184, ![0, 1, 0, 1, 0]⟩],
   [⟨612, ![0, 0, 1, 1, 0]⟩],
   [⟨428, ![0, 1, 0, 1, 0]⟩],
   [⟨324, ![0, 0, 0, 1, 0]⟩],
   [⟨432, ![0, 0, 1, 1, 0]⟩,
    ⟨56, ![0, 1, 1, 1, 0]⟩,
    ⟨1278, ![1, 0, 0, 0, 0]⟩,
    ⟨873, ![1, 0, 1, 0, 0]⟩,
    ⟨873, ![1, 1, 0, 0, 0]⟩,
    ⟨2736, ![1, 1, 1, 0, 0]⟩,
    ⟨1596, ![1, 1, 2, 0, 0]⟩,
    ⟨240, ![1, 1, 2, 1, 0]⟩,
    ⟨1596, ![1, 2, 1, 0, 0]⟩,
    ⟨240, ![1, 2, 1, 1, 0]⟩,
    ⟨702, ![1, 2, 2, 0, 0]⟩],
   [⟨432, ![0, 1, 0, 1, 0]⟩],
   [⟨304, ![0, 1, 1, 1, 0]⟩],
   [],
   [⟨1764, ![1, 1, 0, 0, 0]⟩,
    ⟨1080, ![1, 1, 1, 0, 0]⟩],
   [⟨1764, ![1, 0, 1, 0, 0]⟩,
    ⟨1080, ![1, 1, 1, 0, 0]⟩],
   [⟨108, ![0, 0, 0, 0, 0]⟩,
    ⟨1404, ![1, 0, 0, 0, 0]⟩,
    ⟨2268, ![1, 0, 1, 0, 0]⟩,
    ⟨2268, ![1, 1, 0, 0, 0]⟩,
    ⟨1404, ![1, 1, 1, 0, 0]⟩],
   [⟨6840, ![1, 0, 0, 0, 0]⟩,
    ⟨2448, ![1, 0, 1, 0, 0]⟩,
    ⟨2448, ![1, 1, 0, 0, 0]⟩],
   [],
   [⟨1944, ![0, 0, 0, 0, 0]⟩,
    ⟨1224, ![0, 0, 1, 0, 0]⟩],
   [],
   [],
   [⟨1944, ![0, 0, 0, 0, 0]⟩,
    ⟨1224, ![0, 1, 0, 0, 0]⟩],
   []],
   [], 4428, ![3, 3, 3, 2, 1], 24⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 160000000 in
private def certificate6 : Certificate 5 24 :=
  ⟨row 6, constTable 1029692,
   ![[⟨435755, ![0, 0, 0, 1, 0]⟩,
    ⟨93604, ![0, 1, 1, 1, 0]⟩,
    ⟨606755, ![2, 0, 0, 0, 1]⟩,
    ⟨823768, ![2, 0, 1, 0, 1]⟩,
    ⟨666318, ![2, 1, 0, 0, 1]⟩,
    ⟨74310, ![2, 1, 1, 1, 0]⟩],
   [⟨93604, ![0, 0, 0, 1, 0]⟩,
    ⟨12670, ![1, 0, 1, 1, 0]⟩,
    ⟨183607, ![2, 0, 0, 1, 0]⟩,
    ⟨12670, ![2, 0, 1, 1, 0]⟩],
   [⟨229578, ![0, 0, 1, 1, 0]⟩,
    ⟨12670, ![1, 1, 0, 1, 0]⟩,
    ⟨277211, ![2, 0, 0, 1, 0]⟩,
    ⟨12670, ![2, 1, 0, 1, 0]⟩],
   [⟨52627, ![0, 0, 0, 2, 0]⟩,
    ⟨581986, ![0, 0, 0, 2, 1]⟩,
    ⟨36997, ![0, 0, 1, 2, 0]⟩,
    ⟨266575, ![0, 0, 1, 2, 1]⟩,
    ⟨54075, ![0, 1, 0, 2, 0]⟩,
    ⟨54075, ![0, 1, 0, 2, 1]⟩,
    ⟨705812, ![1, 0, 0, 2, 1]⟩,
    ⟨3312, ![1, 0, 2, 2, 1]⟩,
    ⟨86980, ![1, 1, 2, 2, 1]⟩,
    ⟨3312, ![1, 2, 0, 2, 1]⟩,
    ⟨86980, ![1, 2, 1, 2, 1]⟩],
   [⟨229578, ![0, 1, 0, 2, 0]⟩],
   [⟨3312, ![1, 0, 0, 2, 0]⟩],
   [⟨79561, ![0, 0, 1, 1, 0]⟩,
    ⟨445113, ![0, 1, 0, 1, 0]⟩],
   [],
   [],
   [],
   [⟨220786, ![0, 0, 1, 1, 0]⟩,
    ⟨105980, ![0, 1, 0, 1, 0]⟩,
    ⟨1134946, ![0, 1, 1, 1, 0]⟩,
    ⟨15982, ![0, 1, 2, 1, 0]⟩,
    ⟨15982, ![0, 2, 1, 1, 0]⟩,
    ⟨167167, ![1, 0, 0, 0, 0]⟩,
    ⟨246636, ![1, 0, 1, 0, 0]⟩,
    ⟨106230, ![1, 1, 0, 0, 0]⟩,
    ⟨358790, ![1, 1, 1, 0, 0]⟩,
    ⟨830673, ![1, 1, 2, 0, 0]⟩,
    ⟨183037, ![1, 1, 2, 1, 0]⟩,
    ⟨78725, ![1, 2, 0, 0, 0]⟩,
    ⟨945129, ![1, 2, 1, 0, 0]⟩,
    ⟨68581, ![1, 2, 1, 1, 0]⟩,
    ⟨514846, ![1, 2, 2, 0, 0]⟩],
   [],
   [],
   [],
   [⟨275562, ![0, 0, 1, 0, 0]⟩,
    ⟨12670, ![1, 0, 2, 0, 0]⟩,
    ⟨406545, ![1, 1, 0, 0, 0]⟩,
    ⟨25131, ![1, 1, 1, 0, 0]⟩],
   [⟨237316, ![0, 1, 0, 0, 0]⟩,
    ⟨479297, ![1, 0, 1, 0, 0]⟩,
    ⟨160439, ![1, 1, 1, 0, 0]⟩,
    ⟨12670, ![1, 2, 0, 0, 0]⟩],
   [⟨334334, ![1, 0, 0, 0, 0]⟩,
    ⟨836438, ![1, 0, 1, 0, 0]⟩,
    ⟨836438, ![1, 1, 0, 0, 0]⟩,
    ⟨1029692, ![1, 1, 1, 0, 0]⟩],
   [⟨105254, ![0, 0, 0, 0, 0]⟩,
    ⟨15982, ![0, 0, 1, 0, 0]⟩,
    ⟨15982, ![0, 1, 0, 0, 0]⟩,
    ⟨4088370, ![1, 0, 0, 0, 0]⟩,
    ⟨2361365, ![1, 0, 1, 0, 0]⟩,
    ⟨2246909, ![1, 1, 0, 0, 0]⟩,
    ⟨1029692, ![1, 1, 1, 0, 0]⟩],
   [],
   [⟨171226, ![0, 0, 0, 0, 0]⟩],
   [⟨457650, ![0, 0, 0, 0, 0]⟩,
    ⟨1042073, ![0, 0, 1, 0, 0]⟩],
   [],
   [⟨171226, ![0, 0, 0, 0, 0]⟩],
   [⟨270442, ![0, 0, 0, 0, 0]⟩,
    ⟨1135677, ![0, 1, 0, 0, 0]⟩]],
   [], 581986, ![3, 3, 3, 2, 1], 32⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 160000000 in
private def certificate : Fin 6 → Certificate 5 24 :=
  ![certificate1, certificate2, certificate3, certificate4, certificate5, certificate6]

set_option maxRecDepth 140000 in
set_option maxHeartbeats 160000000 in
private theorem checked (j : Fin 6) : CompactChamberTable.check generator (fun _ => false)
    (certificate j) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 140000 in
set_option maxHeartbeats 160000000 in
theorem middle_pos (j : Fin 6) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : ∀ i, 0 ≤ (generator i).value x) : 0 < value x (row ⟨j.val+1, by omega⟩) := by
  have hj : (certificate j).sectionTable = row ⟨j.val+1, by omega⟩ := by fin_cases j <;> rfl
  rw [← hj]
  exact CompactChamberTable.section_pos _ _ _ (checked j) x hx h (by simp)

end OMA.MDO4.SparseSpecialSingletonMiddle

namespace OMA.MDO4.SparseSpecialSingleton

open scoped BigOperators

open SpectralOrbit (Unitary4)

open BlockGapCoordinates (ordinaryCost expectation exceptional)

open BudgetSymmetry (ordinaryCost_stabilizer exceptional_stabilizer)

open SectionPolynomial (Term value value_nonneg)

open SectionExpression (Expr)

open SectionEmbedding (liftTable restrict_budget value_lift)

open SectionFactorBudget (PositiveOnBudget)

open FiveChamberCertificate (constant coordinate sub)

open FiveChamberCoordinates (power power_value)

open FiveChamberGenerators (lift_pos)

open SixSectionData (axes)

open SixChamberProjection (projected projected_budget)

open SixTwoSingletonData (row stripped divisor17)

open SparseSpecialSingletonMiddle (middle_pos)

open SparseSpecialSingletonGenerators (normalizedAxes generator generator_nonneg)

private def surviving : Fin 5 ↪ Fin 6 := ⟨![0,2,3,4,5], by decide +kernel⟩

private def top : Expr 5 :=
  .mul (coordinate 0) (.mul (.add (constant 1) (coordinate 1))
    (.mul (.add (constant 1) (coordinate 2)) (.table divisor17)))

set_option maxRecDepth 24000 in
private theorem top_pos (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i) (ha : 0 < x 0)
    (hc : (∑ i, x i*ordinaryCost (weight U) (normalizedAxes i)) < -expectation (weight U) exceptional) :
    0 < value x (row 7) := by
  have hp := SparseSpecialSingletonGenerators.face17 U x hx hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] at hp
  change 0 < (Expr.table (row 7)).value x
  rw [SectionExpression.value_eq_of_check 3 (.table (row 7)) top (by decide +kernel) x]
  simp only [top, Expr.value, FiveChamberCertificate.coordinate_value,
    FiveChamberCertificate.constant_value, Int.cast_one]
  exact mul_pos ha (mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (hx 1))
    (mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (hx 2)) hp))

private theorem rows_nonneg (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : ∀ i, 0 ≤ (generator i).value x) (ht : 0 < value x (row 7)) (j : Fin 8) :
    0 ≤ value x (row j) := by
  fin_cases j
  · apply value_nonneg x hx
    change ∀ t ∈ row 0, 0 ≤ t.coefficient
    have hn : (row 0).all (fun t => decide (0 ≤ t.coefficient)) = true := by decide +kernel
    simpa only [List.all_eq_true,decide_eq_true_eq] using hn
  · exact (middle_pos 0 x hx h).le
  · exact (middle_pos 1 x hx h).le
  · exact (middle_pos 2 x hx h).le
  · exact (middle_pos 3 x hx h).le
  · exact (middle_pos 4 x hx h).le
  · exact (middle_pos 5 x hx h).le
  · exact ht.le

private def oneMinus : Expr 6 := sub (constant 1) (coordinate 1)

private def freeDegree (t : Term 6) : ℕ := t.powers 2+t.powers 3+t.powers 4+t.powers 5

private def numeratorTerm (t : Term 6) : Expr 6 :=
  .mul (.table [⟨t.coefficient,
    ![1+t.powers 0-t.powers 1,freeDegree t,t.powers 2,t.powers 3,t.powers 4,t.powers 5]⟩])
    (power oneMinus (t.powers 1))

private def numerator : List (Term 6) → Expr 6
  | [] => constant 0
  | t :: ts => .add (numeratorTerm t) (numerator ts)

private def piece (j : Fin 8) : Expr 6 :=
  .mul (.mul (power (coordinate 1) j.val) (power oneMinus (7-j.val)))
    (.table (liftTable surviving (row j)))

private def sumPieces : List (Fin 8) → Expr 6
  | [] => constant 0
  | j :: js => .add (piece j) (sumPieces js)

private def bernstein : Expr 6 :=
  .mul (coordinate 1) (.add (piece 7) (sumPieces [0,1,2,3,4,5,6]))

private theorem literal_six {T : Type*} (a b c d f g : T) :
    let v : Fin 6 → T := ![a,b,c,d,f,g]
    v 0 = a ∧ v 1 = b ∧ v 2 = c ∧ v 3 = d ∧ v 4 = f ∧ v 5 = g :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem prod_six {T : Type*} [CommMonoid T] (f : Fin 6 → T) :
    (∏ i, f i) = f 0*(f 1*f 2*f 3*f 4*f 5) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_five]
  rfl

private noncomputable def augmented (x : Fin 6 → ℝ) (u : ℝ) : Fin 6 → ℝ :=
  ![x 0,u,x 2/u,x 3/u,x 4/u,x 5/u]

private theorem numeratorTerm_value (x : Fin 6 → ℝ) (u : ℝ) (hu : 0 < u)
    (hab : 1-u = x 0*x 1) (t : Term 6) (ht : t.powers 1 ≤ 1+t.powers 0) :
    (numeratorTerm t).value (augmented x u) = x 0*value x [t] := by
  have ha : x 0^(1+t.powers 0-t.powers 1)*(1-u)^t.powers 1 =
      x 0*x 0^t.powers 0*x 1^t.powers 1 := by
    rw [hab,mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel ht,pow_add,pow_one]
  have hscale (z : ℝ) : u*(z/u) = z := by field_simp [hu.ne']
  have htail : u^freeDegree t*((x 2/u)^t.powers 2*(x 3/u)^t.powers 3*
      (x 4/u)^t.powers 4*(x 5/u)^t.powers 5) =
      x 2^t.powers 2*x 3^t.powers 3*x 4^t.powers 4*x 5^t.powers 5 := by
    calc
      _ = (u*(x 2/u))^t.powers 2*(u*(x 3/u))^t.powers 3*
          (u*(x 4/u))^t.powers 4*(u*(x 5/u))^t.powers 5 := by
        simp only [freeDegree,pow_add,mul_pow]
        ring
      _ = _ := by simp only [hscale]
  simp only [numeratorTerm,Expr.value,oneMinus,power_value,FiveChamberCertificate.sub_value,
    FiveChamberCertificate.coordinate_value,FiveChamberCertificate.constant_value,Int.cast_one,
    value,add_zero,prod_six,augmented,literal_six]
  calc
    _ = (t.coefficient : ℝ)*
        (x 0^(1+t.powers 0-t.powers 1)*(1-u)^t.powers 1)*
        (u^freeDegree t*((x 2/u)^t.powers 2*(x 3/u)^t.powers 3*(x 4/u)^t.powers 4*(x 5/u)^t.powers 5)) := by ring
    _ = _ := by rw [ha,htail]; ring

private theorem numerator_value (x : Fin 6 → ℝ) (u : ℝ) (hu : 0 < u) (hab : 1-u = x 0*x 1)
    (l : List (Term 6)) (hl : ∀ t ∈ l, t.powers 1 ≤ 1+t.powers 0) :
    (numerator l).value (augmented x u) = x 0*value x l := by
  induction l with
  | nil => simp [numerator,value]
  | cons t l ih =>
    have ht := numeratorTerm_value x u hu hab t (hl t List.mem_cons_self)
    simp only [value,add_zero] at ht
    rw [numerator,Expr.value,ht,ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)),value,mul_add]

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
private theorem cleared_identity (z : Fin 6 → ℝ) : (numerator stripped).value z = bernstein.value z :=
  SectionExpression.value_eq_of_checkMixedSlices ![3,8,3,3,2,1] 18 _ _ (by decide +kernel) z

private theorem piece_value (j : Fin 8) (z : Fin 6 → ℝ) :
    (piece j).value z = (z 1^j.val*(1-z 1)^(7-j.val))*value (z ∘ surviving) (row j) := by
  simp only [piece,Expr.value,power_value,FiveChamberCertificate.coordinate_value,oneMinus,
    FiveChamberCertificate.sub_value,FiveChamberCertificate.constant_value,Int.cast_one,
    value_lift surviving surviving.injective]

private theorem sumPieces_nonneg (z : Fin 6 → ℝ) (hu : 0 ≤ z 1) (hv : 0 ≤ 1-z 1)
    (hrows : ∀ j, 0 ≤ value (z ∘ surviving) (row j)) (js : List (Fin 8)) :
    0 ≤ (sumPieces js).value z := by
  induction js with
  | nil => simp [sumPieces]
  | cons j js ih =>
    rw [sumPieces,Expr.value,piece_value]
    exact add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hu _) (pow_nonneg hv _)) (hrows j)) ih

private theorem projected_augmented (x : Fin 6 → ℝ) (u : ℝ) (i : Fin 5) :
    projected (axes 21) 1 x u (surviving i) = augmented x u (surviving i) := by
  fin_cases i <;> rfl

private theorem normalized_budget (U : Unitary4) (x : Fin 6 → ℝ) (u : ℝ)
    (hx : ∀ i, 0 ≤ projected (axes 21) 1 x u i)
    (hc : (∑ i, projected (axes 21) 1 x u i*ordinaryCost (weight U) (axes 21 i)) <
      -expectation (weight U) exceptional) :
    let y := augmented x u ∘ surviving
    (∀ i, 0 ≤ y i) ∧ (∑ i, y i*ordinaryCost (weight U) (normalizedAxes i)) <
      -expectation (weight U) exceptional := by
  have hmap : ∀ i, ContactOrbitData.axis 0 (normalizedAxes i) = axes 21 (surviving i) :=
    by decide +kernel
  have hzero : ∀ i : Fin 13, ContactOrbitData.axis 0 i = i := by decide +kernel
  have h := restrict_budget U 0 normalizedAxes (axes 21) surviving hmap
    (projected (axes 21) 1 x u) hx hc
  simp only [ordinaryCost_stabilizer, exceptional_stabilizer, hzero,
    Function.comp_apply, projected_augmented] at h
  refine ⟨fun i => ?_, h⟩
  change 0 ≤ augmented x u (surviving i)
  rw [← projected_augmented]
  exact hx (surviving i)

set_option maxRecDepth 24000 in
private theorem stripped_pos (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (axes 21 i)) < -expectation (weight U) exceptional)
    (ha : 0 < x 0) : 0 < value x stripped := by
  let u := 1-x 0*x 1
  let z := augmented x u
  let y := z ∘ surviving
  obtain ⟨hu,hpx,hpc⟩ := projected_budget U (axes 21) 0 1 (by decide) (by decide +kernel) x hx hc
  have hu' : 0 < u := hu
  obtain ⟨hy,hyc⟩ := normalized_budget U x u hpx hpc
  have hav : 0 < y 0 := ha
  have ht := top_pos U y hy hav hyc
  have hrows := rows_nonneg y hy (generator_nonneg U y hy hyc) ht
  have hneg : 0 ≤ 1-z 1 := by
    change 0 ≤ 1-(1-x 0*x 1)
    linarith only [mul_nonneg (hx 0) (hx 1)]
  have huz : 0 < z 1 := hu'
  have hp7 : 0 < (piece 7).value z := by
    rw [piece_value]
    simp only [show (7:Fin 8).val=7 from rfl, Nat.sub_self, pow_zero, mul_one]
    exact mul_pos (pow_pos huz _) ht
  have hb : 0 < bernstein.value z := by
    simp only [bernstein,Expr.value,FiveChamberCertificate.coordinate_value]
    exact mul_pos huz (add_pos_of_pos_of_nonneg hp7 (sumPieces_nonneg z huz.le hneg hrows _))
  have ht' : ∀ t ∈ stripped, t.powers 1 ≤ 1+t.powers 0 := by
    have ht' : stripped.all (fun t => decide (t.powers 1 ≤ 1+t.powers 0)) = true := by decide +kernel
    simpa only [List.all_eq_true,decide_eq_true_eq] using ht'
  rw [← cleared_identity, numerator_value x u hu' (by dsimp [u]; ring) stripped ht'] at hb
  exact (mul_pos_iff_of_pos_left ha).1 hb

theorem divisor_pos (U : Unitary4) (x : Fin 6 → ℝ) (hpos : ∀ i, 0 < x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (axes 21 i)) < -expectation (weight U) exceptional) :
    0 < value x stripped := stripped_pos U x (fun i => (hpos i).le) hc (hpos 0)

end OMA.MDO4.SparseSpecialSingleton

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

namespace OMA.MDO4.SparseSectionSplit21

open scoped BigOperators

open SectionPolynomial (Term value)

private def addresses : List ℕ := (0x104100134d00136d0000000073cf00ffff00fff300000001efae03e3be02efbe0000000030c30033cf0033ff0030c30c33cf0cf3cf0cf3c000f3cf3ff3f33cf3cf3f33ff0000000000000000000000000c30c30cf3cf0cffff0cffff3cf3c33fffcf3ff3ff0cffff : ℕ).bitIndices

private def digits (i : Fin 363) : ℕ := (0x2121420421242144225422651244226512417702424512442242451244222444215542444215507724155424424155142442211221111001111221111221122445544447744884455554488557744444444554444224411552244224444118822aa2266115522aa77bb6666224422666666445544446666446655cc77cc55666677cc44bbcc4477664455664477664455442244116622664411662211cc2255cc556622662255ccaacc447766445566447766445544 >>> (4*i.val))%16

private def indexed (ks : List ℕ) (i : Fin 363) : Term 6 :=
  let k := ks[i.val]!
  let c := digits i
  ⟨if c=0 then -4 else (c : ℤ)-3, ![k/288%3,k/96%3,k/24%4,k/6%4,k/2%3,k%2]⟩

noncomputable def packedValue (y : Fin 6 → ℝ) :=
  ∑ i : Fin 363, let k := addresses[i.val]!; let c := digits i
    (if c=0 then -4 else (c : ℤ)-3) • y 0^(k/288%3)*y 1^(k/96%3)*y 2^(k/24%4)*y 3^(k/6%4)*y 4^(k/2%3)*y 5^(k%2)

private theorem indexed_value (y : Fin 6 → ℝ) (i : Fin 363) :
    ((indexed addresses i).coefficient : ℝ)*(∏ a, y a^(indexed addresses i).powers a) =
      (let k := addresses[i.val]!; let c := digits i
        (if c=0 then -4 else (c : ℤ)-3) • y 0^(k/288%3)*y 1^(k/96%3)*y 2^(k/24%4)*y 3^(k/6%4)*y 4^(k/2%3)*y 5^(k%2)) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_five]
  simp only [indexed, zsmul_eq_mul]
  generalize addresses[i.val]! = k
  let c : ℝ := (if digits i = 0 then -4 else (digits i : ℤ)-3 : ℤ)
  change c*(y 0^(k/288%3)*(y 1^(k/96%3)*y 2^(k/24%4)*y 3^(k/6%4)*y 4^(k/2%3)*y 5^(k%2))) = _
  ring

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
private theorem decoded : List.ofFn (indexed addresses) = SixTwoSingletonData.stripped := by
  have h : addresses = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,18,19,24,25,26,27,28,29,30,31,32,33,36,37,38,39,40,41,42,43,44,45,48,49,50,51,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,72,73,78,79,80,81,84,85,86,87,90,91,92,93,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,114,115,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,138,139,144,145,146,147,150,151,152,153,156,157,158,159,162,163,168,169,174,175,180,181,186,187,288,289,290,291,292,293,294,295,296,297,300,301,304,305,306,307,308,309,312,313,314,315,318,319,320,321,324,325,326,327,330,331,332,333,336,337,340,341,342,343,344,345,348,349,350,351,352,353,354,355,356,357,360,361,362,363,366,367,368,369,372,373,374,375,390,391,392,393,396,397,398,399,402,403,408,409,410,411,414,415,416,417,420,421,422,423,426,427,432,433,434,435,438,439,440,441,444,445,450,451,456,457,462,463,468,469,480,481,482,483,484,485,486,487,488,489,492,493,504,505,506,507,510,511,512,513,516,517,528,529,534,535,540,541,577,578,579,580,581,583,584,585,586,587,589,590,591,593,601,602,603,604,605,607,608,609,613,614,615,616,617,625,626,627,629,631,632,633,634,635,637,638,639,640,672,673,676,677,678,679,680,681,682,683,684,685,686,687,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,720,721,722,723,726,727,728,729,732,733,734,768,770,771,773,774,776,777,780,792,794,795,798,800,801,804,816,822,828] := by decide +kernel
  rw [h]
  exact SparseTermEncoding.eq_of_same _ _ (by decide +kernel)

theorem value_eq (y : Fin 6 → ℝ) : packedValue y = value y (SixTwoSingletonData.stripped) := by
  rw [← decoded, SparseSectionSplitCommon.value_eq_sum, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl (fun j _ => (indexed_value y j).symm)

end OMA.MDO4.SparseSectionSplit21

namespace OMA.MDO4.SparseSectionSplitClaims

open scoped BigOperators Matrix

open BlockGapRelabel (Mat)

open BlockGapCoordinates (expectation exceptional ordinaryCost)

open SpectralOrbit (Unitary4 Perm)

open SectionPolynomial (value)

open SixSectionData (axes)

open CanonicalContactNormalization (ray mean_ray)

theorem sign21 (V : Unitary4) (y : Fin 6 → ℝ) (hy : ∀ i, 0 < y i)
    (hcost : (∑ i, y i*ordinaryCost (weight V) (axes 21 i)) < -(∑ s, ray s * weight V s)) :
    0 < SparseSectionSplit21.packedValue y := by
  have hcost' : (∑ i, y i*ordinaryCost (weight V) (axes 21 i)) < -expectation (weight V) exceptional :=
    (mean_ray V).symm ▸ hcost
  rw [SparseSectionSplit21.value_eq]
  exact SparseSpecialSingleton.divisor_pos V y hy hcost'

end OMA.MDO4.SparseSectionSplitClaims


theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := OMA.MDO4.SparseSectionSplitClaims.sign21
