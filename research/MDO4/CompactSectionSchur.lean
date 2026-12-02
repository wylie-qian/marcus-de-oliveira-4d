import MDO4.ExactDeterminant

/-! Fraction-free Schur elimination before inserting a supported trailing update. -/
namespace OMA.MDO4.CompactSectionSchur

open Matrix
open scoped Matrix

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
private abbrev Entries (n : ℕ) := Vector (Vector ℤ n) n

private def entry {n : ℕ} (A : Entries n) (i j : Fin n) : ℤ := (A[i.val]'i.isLt)[j.val]'j.isLt

private def pack {n : ℕ} (A : Mat n) : Entries n := Vector.ofFn fun i => Vector.ofFn fun j => A i j

private def unpack {n : ℕ} (A : Entries n) : Mat n := Matrix.of (entry A)

private theorem unpack_pack {n : ℕ} (A : Mat n) : unpack (pack A) = A := by
  ext i j
  simp [unpack,pack,entry]

/-- Column scalings are one and the update has zero rows and columns in the leading block. -/
def Supported {n : ℕ} (m : ℕ) (S : Mat n) (l : Fin n → ℤ) : Prop :=
  (∀ i j, i.val < m ∨ j.val < m → S i j = 0) ∧ ∀ j, j.val < m → l j = 1

/-- Apply the column scaling and insert the trailing update with multiplier c. -/
def shifted {n : ℕ} (c : ℤ) (A S : Mat n) (l : Fin n → ℤ) : Mat n :=
  Matrix.of fun i j => A i j*l j+c*S i j

private def drop {n : ℕ} (A : Mat (n+1)) : Mat n := A.submatrix Fin.succ Fin.succ

private def movePivot {n : ℕ} (A : Entries (n+1)) (r : Fin (n+1)) : Entries (n+1) :=
  A.swap 0 r.val (Nat.zero_lt_succ _) r.isLt

private theorem unpack_movePivot {n : ℕ} (A : Entries (n+1)) (r : Fin (n+1)) :
    unpack (movePivot A r) = (unpack A).submatrix (Equiv.swap 0 r) id := by
  ext i j
  by_cases h0 : i = 0
  · subst i
    simp only [unpack,Matrix.of_apply,Matrix.submatrix_apply,id_eq,entry,movePivot,
      Fin.val_zero,Vector.getElem_swap_left,Equiv.swap_apply_left]
  · by_cases hr : i = r
    · subst i
      simp only [unpack,Matrix.of_apply,Matrix.submatrix_apply,id_eq,entry,movePivot,
        Equiv.swap_apply_right,Vector.getElem_swap_right,Fin.val_zero]
    · have hv : i.val ≠ 0 := Fin.val_ne_of_ne h0
      simp only [unpack,Matrix.of_apply,Matrix.submatrix_apply,id_eq,entry,movePivot,
        Equiv.swap_apply_of_ne_of_ne h0 hr,Vector.getElem_swap_of_ne hv (Fin.val_ne_of_ne hr)]

private def selection {n : ℕ} (m : ℕ) (A : Entries (n+1)) (i : Fin (n+1)) : Bool :=
  decide (i.val < m) && (entry A i 0 != 0)

private def pivot {n : ℕ} (m : ℕ) (A : Entries (n+1)) : Option (Fin (n+1)) :=
  (List.finRange (n+1)).find? (selection m A)

private def numerator {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => A 0 0*A i.succ j.succ-A i.succ 0*A 0 j.succ

private def adjStep {n : ℕ} (A : Entries (n+1)) : Entries n :=
  let p := entry A 0 0
  Vector.ofFn fun i => Vector.ofFn fun j => p*entry A i.succ j.succ-entry A i.succ 0*entry A 0 j.succ

private theorem unpack_adjStep {n : ℕ} (A : Entries (n+1)) :
    unpack (adjStep A) = numerator (unpack A) := by
  ext i j
  simp [unpack,adjStep,numerator,entry]

private def divisible {n : ℕ} (d : ℤ) (A : Entries n) : Bool :=
  A.all fun row => row.all fun a => a % d == 0

private def divide {n : ℕ} (d : ℤ) (A : Entries n) : Entries n :=
  if d == 1 then A else A.map (fun row => row.map fun a => a/d)

private theorem divide_correct {n : ℕ} (d : ℤ) (A : Entries n) (h : divisible d A = true) :
    d • unpack (divide d A) = unpack A := by
  by_cases hd : d = 1
  · simp [hd,divide]
  · ext i j
    have hi := Vector.all_eq_true.mp h i.val i.isLt
    have hj := Vector.all_eq_true.mp hi j.val j.isLt
    have he : entry A i j % d = 0 := beq_iff_eq.mp hj
    change d * entry (divide d A) i j = entry A i j
    simp only [divide,beq_iff_eq,if_neg hd,entry,Vector.getElem_map]
    exact Int.mul_ediv_cancel_of_emod_eq_zero he

private def splitFirst (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl ()) Sum.inr
  left_inv := by
    rintro (u | i)
    · cases u
      rfl
    · exact Fin.cases_succ i
  right_inv i := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem det_numerator {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (A : Matrix (Fin (n+2)) (Fin (n+2)) R) (hp : A 0 0 ≠ 0) :
    (numerator A).det = (A 0 0)^n * A.det := by
  let p := A 0 0
  let top : Matrix Unit Unit R := Matrix.of fun _ _ => p
  let B : Matrix Unit (Fin (n+1)) R := Matrix.of fun _ j => A 0 j.succ
  let C : Matrix (Fin (n+1)) Unit R := Matrix.of fun i _ => A i.succ 0
  let D : Matrix (Fin (n+1)) (Fin (n+1)) R := A.submatrix Fin.succ Fin.succ
  let L := fromBlocks (1 : Matrix Unit Unit R) 0 (-C)
    (p • (1 : Matrix (Fin (n+1)) (Fin (n+1)) R))
  have hA : A.submatrix (splitFirst (n+1)) (splitFirst (n+1)) = fromBlocks top B C D := by
    ext (i | i) (j | j) <;> rfl
  have hC : C * top = p • C := by
    ext i j
    simp [C, top, Matrix.mul_apply, smul_eq_mul, mul_comm]
  have hNum : numerator A = p • D - C * B := by
    ext i j
    simp [numerator, C, B, D, p, Matrix.mul_apply, smul_eq_mul]
  have hProd : L * A.submatrix (splitFirst (n+1)) (splitFirst (n+1)) =
      fromBlocks top B 0 (numerator A) := by
    rw [hA, show L = fromBlocks (1 : Matrix Unit Unit R) 0 (-C)
      (p • (1 : Matrix (Fin (n+1)) (Fin (n+1)) R)) from rfl,
      Matrix.fromBlocks_multiply, hNum]
    simp [hC, sub_eq_add_neg, add_comm]
  have hL : L.det = p^(n+1) := by
    simp [L, Matrix.det_fromBlocks_zero₁₂]
  have hTop : top.det = p := Matrix.det_unique top
  have h := congrArg Matrix.det hProd
  rw [Matrix.det_mul, Matrix.det_submatrix_equiv_self, hL, Matrix.det_fromBlocks_zero₂₁, hTop] at h
  apply mul_left_cancel₀ hp
  change p * (numerator A).det = p * (p^n * A.det)
  rw [← h, pow_succ]
  ring

private theorem supported_drop {n m : ℕ} (S : Mat (n+1)) (l : Fin (n+1) → ℤ)
    (h : Supported (m+1) S l) : Supported m (drop S) (l ∘ Fin.succ) where
  left := by
    intro i j hij
    exact h.1 i.succ j.succ (by simpa only [Fin.val_succ,Nat.add_lt_add_iff_right] using hij)
  right := by
    intro j hj
    exact h.2 j.succ (by simpa only [Fin.val_succ,Nat.add_lt_add_iff_right] using hj)

private theorem shifted_swap {n m : ℕ} (d : ℤ) (A S : Mat (n+1)) (l : Fin (n+1) → ℤ)
    (h : Supported (m+1) S l) (r : Fin (n+1)) (hr : r.val < m+1) :
    shifted d (A.submatrix (Equiv.swap 0 r) id) S l = (shifted d A S l).submatrix (Equiv.swap 0 r) id := by
  ext i j
  simp only [shifted,Matrix.of_apply,Matrix.submatrix_apply,id_eq]
  have hS : S i j = S (Equiv.swap 0 r i) j := by
    by_cases h₀ : i = 0
    · subst i
      rw [Equiv.swap_apply_left,h.1 _ _ (Or.inl (Nat.zero_lt_succ _)),h.1 _ _ (Or.inl hr)]
    · by_cases h₁ : i = r
      · subst i
        rw [Equiv.swap_apply_right,h.1 _ _ (Or.inl hr),h.1 _ _ (Or.inl (Nat.zero_lt_succ _))]
      · rw [Equiv.swap_apply_of_ne_of_ne h₀ h₁]
  rw [hS]

private theorem numerator_shifted {n m : ℕ} (d : ℤ) (A S : Mat (n+1)) (l : Fin (n+1) → ℤ)
    (h : Supported (m+1) S l) (C : Mat n) (hC : d • C = numerator A) :
    numerator (shifted d A S l) = d • shifted (A 0 0) C (drop S) (l ∘ Fin.succ) := by
  ext i j
  have he := congrArg (fun M : Mat n => M i j) hC
  change d * C i j = A 0 0*A i.succ j.succ-A i.succ 0*A 0 j.succ at he
  have h0 := h.2 0 (Nat.zero_lt_succ m)
  have hL (i : Fin (n+1)) := h.1 i 0 (Or.inr (Nat.zero_lt_succ m))
  have hT (i : Fin (n+1)) := h.1 0 i (Or.inl (Nat.zero_lt_succ m))
  simp only [numerator,shifted,Matrix.of_apply,drop,Matrix.submatrix_apply,Function.comp_apply,
    Matrix.smul_apply,smul_eq_mul,h0,hL,hT,mul_zero,mul_one,add_zero]
  conv_rhs => rw [mul_add,← mul_assoc d (C i j),he]
  ring

private def finish {n : ℕ} (d : ℤ) (A : Entries n) (S : Mat n) (l : Fin n → ℤ) : Option ℤ :=
  let z := ExactDeterminant.evaluateFast (shifted d (unpack A) S l)
  let b := d^(n-1)
  if z % b == 0 then some (z/b) else none

private theorem finish_sound {n : ℕ} (d : ℤ) (A : Entries n) (S : Mat n) (l : Fin n → ℤ) (z : ℤ)
    (h : finish d A S l = some z) : (shifted d (unpack A) S l).det = d^(n-1)*z := by
  let v := ExactDeterminant.evaluateFast (shifted d (unpack A) S l)
  let b := d^(n-1)
  change (if v % b == 0 then some (v/b) else none) = some z at h
  split at h
  · rename_i hv
    have he := Option.some.inj h
    have hh : b*(v/b) = v := Int.mul_ediv_cancel_of_emod_eq_zero (beq_iff_eq.mp hv)
    rw [he] at hh
    change d^(n-1)*z = ExactDeterminant.evaluateFast (shifted d (unpack A) S l) at hh
    rw [ExactDeterminant.evaluateFast_eq_det] at hh
    exact hh.symm
  · contradiction

private def eliminateLeading (d : ℤ) : (n m : ℕ) → Entries n → Mat n → (Fin n → ℤ) → Option ℤ
  | 0, _, A, S, l => finish d A S l
  | 1, _, A, S, l => finish d A S l
  | _n+2, 0, A, S, l => finish d A S l
  | n+2, m+1, A, S, l =>
    match pivot (m+1) A with
    | none => finish d A S l
    | some r =>
      let T := movePivot A r
      let B := adjStep T
      if divisible d B then
        (eliminateLeading (entry T 0 0) (n+1) m (divide d B) (drop S) (l ∘ Fin.succ)).map
          fun z => if r = 0 then z else -z
      else finish d A S l
termination_by structural n => n

private theorem eliminateLeading_sound (d : ℤ) :
    (n m : ℕ) → (A : Entries n) → (S : Mat n) → (l : Fin n → ℤ) → (z : ℤ) →
      Supported m S l → eliminateLeading d n m A S l = some z → (shifted d (unpack A) S l).det = d^(n-1)*z
  | 0, _, A, S, l, z, _, h => finish_sound _ A S l z h
  | 1, _, A, S, l, z, _, h => finish_sound _ A S l z h
  | n+2, 0, A, S, l, z, _, h => finish_sound _ A S l z h
  | n+2, m+1, A, S, l, z, hs, h => by
    rw [eliminateLeading] at h
    cases hpivot : pivot (m+1) A with
    | none =>
      rw [hpivot] at h
      exact finish_sound d A S l z h
    | some r =>
      rw [hpivot] at h
      let T := movePivot A r
      let p := entry T 0 0
      let B := adjStep T
      let C := divide d B
      change (if divisible d B then (eliminateLeading p (n+1) m C (drop S) (l ∘ Fin.succ)).map
        (fun a => if r = 0 then a else -a) else finish d A S l) = some z at h
      split at h
      · rename_i hb
        have hsel := List.find?_some hpivot
        simp only [selection,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hsel
        have hr := hsel.1
        have hp : p ≠ 0 := by
          change unpack T 0 0 ≠ 0
          rw [show unpack T = (unpack A).submatrix (Equiv.swap 0 r) id from unpack_movePivot A r]
          simpa [unpack] using hsel.2
        cases hrec : eliminateLeading p (n+1) m C (drop S) (l ∘ Fin.succ) with
        | none => simp [hrec] at h
        | some y =>
          have hz : (if r = 0 then y else -y) = z := by simpa [hrec] using h
          have hn : (shifted d (unpack T) S l) 0 0 = p := by
            simp only [shifted,Matrix.of_apply,hs.2 0 (Nat.zero_lt_succ m),
              hs.1 0 0 (Or.inl (Nat.zero_lt_succ m)),mul_one,mul_zero,add_zero]
            rfl
          have hC : d • unpack C = numerator (unpack T) :=
            (divide_correct _ _ hb).trans (unpack_adjStep T)
          have hN := det_numerator (shifted d (unpack T) S l) (hn ▸ hp)
          rw [numerator_shifted d (unpack T) S l hs (unpack C) hC,hn,Matrix.det_smul,Fintype.card_fin] at hN
          change d^(n+1)*(shifted p (unpack C) (drop S) (l ∘ Fin.succ)).det =
            p^n*(shifted d (unpack T) S l).det at hN
          have hTail := eliminateLeading_sound p (n+1) m C (drop S) (l ∘ Fin.succ) y (supported_drop S l hs) hrec
          have he : (shifted d (unpack T) S l).det = d^(n+1)*y := by
            apply mul_left_cancel₀ (pow_ne_zero n hp)
            rw [← hN,hTail]
            simp only [Nat.add_sub_cancel]
            ring
          have hperm : (shifted d (unpack T) S l).det =
              if r = 0 then (shifted d (unpack A) S l).det else -(shifted d (unpack A) S l).det := by
            rw [show unpack T = (unpack A).submatrix (Equiv.swap 0 r) id from unpack_movePivot A r,
              shifted_swap d _ _ _ hs r hr,Matrix.det_permute,Equiv.Perm.sign_swap']
            by_cases h : r = 0 <;> simp [h,eq_comm]
          change (shifted d (unpack A) S l).det = d^(n+1)*z
          rw [← hz]
          by_cases h : r = 0
          · rw [if_pos h] at hperm ⊢
            rw [← hperm,he]
          · rw [if_neg h] at hperm ⊢
            rw [← neg_neg ((shifted d (unpack A) S l).det),← hperm,he,mul_neg]
      · exact finish_sound d A S l z h
termination_by structural n => n

/-- Evaluate only the small matrix entries during elimination of the covered leading block. -/
def evaluate {n : ℕ} (m : ℕ) (A S : Mat n) (l : Fin n → ℤ) : ℤ :=
  match eliminateLeading 1 n m (pack A) S l with
  | some z => z
  | none => ExactDeterminant.evaluateFast (shifted 1 A S l)

/-- Every successful delayed computation gives the ordinary determinant. -/
theorem evaluate_eq_det {n : ℕ} (m : ℕ) (A S : Mat n) (l : Fin n → ℤ) (h : Supported m S l) :
    evaluate m A S l = (shifted 1 A S l).det := by
  unfold evaluate
  cases hd : eliminateLeading 1 n m (pack A) S l with
  | none => exact ExactDeterminant.evaluateFast_eq_det _
  | some z =>
    have he := eliminateLeading_sound 1 n m (pack A) S l z h hd
    simpa only [unpack_pack,one_pow,one_mul] using he.symm

end OMA.MDO4.CompactSectionSchur
