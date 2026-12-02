import MDO4.MatchingDetCertificate

/-! Kernel-evaluable fraction-free elimination over the integers. -/

namespace OMA.MDO4.ExactDeterminant

open scoped Matrix
open Matrix SpectralCubic SpectralMatching MatchingDetCertificate

private abbrev Square (n : ℕ) := Vector (Vector ℤ n) n

private def entry {n : ℕ} (A : Square n) (i j : Fin n) : ℤ := (A[i.val]'i.isLt)[j.val]'j.isLt

private def pack {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Square n :=
  Vector.ofFn fun i => Vector.ofFn fun j => A i j

private def unpack {n : ℕ} (A : Square n) : Matrix (Fin n) (Fin n) ℤ := Matrix.of (entry A)

private theorem unpack_pack {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : unpack (pack A) = A := by
  ext i j
  simp [unpack, pack, entry]

private def movePivot {n : ℕ} (A : Square (n+1)) (r : Fin (n+1)) : Square (n+1) :=
  A.swap 0 r.val (Nat.zero_lt_succ _) r.isLt

private theorem unpack_movePivot {n : ℕ} (A : Square (n+1)) (r : Fin (n+1)) :
    unpack (movePivot A r) = (unpack A).submatrix (Equiv.swap 0 r) id := by
  ext i j
  by_cases h0 : i = 0
  · subst i
    simp only [unpack, Matrix.of_apply, Matrix.submatrix_apply, id_eq, entry, movePivot,
      Fin.val_zero, Vector.getElem_swap_left, Equiv.swap_apply_left]
  · by_cases hr : i = r
    · subst i
      simp only [unpack, Matrix.of_apply, Matrix.submatrix_apply, id_eq, entry, movePivot,
        Vector.getElem_swap_right, Equiv.swap_apply_right, Fin.val_zero]
    · have hv : i.val ≠ 0 := Fin.val_ne_of_ne h0
      simp only [unpack, Matrix.of_apply, Matrix.submatrix_apply, id_eq, entry, movePivot,
        Equiv.swap_apply_of_ne_of_ne h0 hr, Vector.getElem_swap_of_ne hv (Fin.val_ne_of_ne hr)]

private def numeratorMatrix {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ

private def adjStep {n : ℕ} (A : Square (n+1)) : Square n :=
  let p := entry A 0 0
  Vector.ofFn fun i => Vector.ofFn fun j => p * entry A i.succ j.succ - entry A i.succ 0 * entry A 0 j.succ

private theorem unpack_adjStep {n : ℕ} (A : Square (n+1)) :
    unpack (adjStep A) = numeratorMatrix (unpack A) := by
  ext i j
  simp [unpack, adjStep, numeratorMatrix, entry]

private def allDivisible {n : ℕ} (d : ℤ) (A : Square n) : Bool :=
  A.all fun row => row.all fun b => b % d == 0

private def divisor {n : ℕ} (previous : ℤ) (A : Square n) : ℤ :=
  if previous != 0 && allDivisible previous A then previous else 1

private def divideEntries {n : ℕ} (d : ℤ) (A : Square n) : Square n :=
  if d == 1 then A else A.map (fun row => row.map fun b => b / d)

private theorem divisor_exact {n : ℕ} (previous : ℤ) (A : Square n) (i j : Fin n) :
    entry A i j % divisor previous A = 0 := by
  unfold divisor
  split
  · rename_i h
    have hA := (Bool.and_eq_true_iff.mp h).2
    have hi := Vector.all_eq_true.mp hA i.val i.isLt
    have hj := Vector.all_eq_true.mp hi j.val j.isLt
    simpa [entry] using hj
  · simp

private theorem divideEntries_exact {n : ℕ} (previous : ℤ) (A : Square n) :
    divisor previous A • unpack (divideEntries (divisor previous A) A) = unpack A := by
  let d := divisor previous A
  change d • unpack (divideEntries d A) = unpack A
  by_cases hd : d = 1
  · simp [hd, divideEntries]
  · ext i j
    have he := Int.mul_ediv_cancel_of_emod_eq_zero (divisor_exact previous A i j)
    change d * entry (divideEntries d A) i j = entry A i j
    simp only [divideEntries, beq_iff_eq, if_neg hd, entry, Vector.getElem_map]
    exact he

private def pivot {n : ℕ} (A : Square (n+1)) : Option (Fin (n+1)) :=
  (List.finRange (n+1)).find? fun i => entry A i 0 != 0

private def evaluateAux (previous : ℤ) : (n : ℕ) → Square n → ℤ
  | 0, _ => 1
  | 1, A => entry A 0 0
  | n + 2, A =>
    match pivot A with
    | none => 0
    | some r =>
      let T := movePivot A r
      let p := entry T 0 0
      let B := adjStep T
      let d := divisor previous B
      let C := divideEntries d B
      let z := (d^(n+1) * evaluateAux p (n+1) C) / p^n
      if r = 0 then z else -z
termination_by structural n => n

/-- Evaluate an integer determinant by pivoted fraction-free elimination. -/
def evaluate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℤ := evaluateAux 1 n (pack A)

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

private theorem det_numeratorMatrix {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (A : Matrix (Fin (n+2)) (Fin (n+2)) R) (hp : A 0 0 ≠ 0) :
    (numeratorMatrix A).det = (A 0 0)^n * A.det := by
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
  have hNum : numeratorMatrix A = p • D - C * B := by
    ext i j
    simp [numeratorMatrix, C, B, D, p, Matrix.mul_apply, smul_eq_mul]
  have hProd : L * A.submatrix (splitFirst (n+1)) (splitFirst (n+1)) =
      fromBlocks top B 0 (numeratorMatrix A) := by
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
  change p * (numeratorMatrix A).det = p * (p^n * A.det)
  rw [← h, pow_succ]
  ring

private theorem evaluateAux_eq_det (previous : ℤ) : (n : ℕ) → (A : Square n) →
    evaluateAux previous n A = (unpack A).det
  | 0, A => by simp [evaluateAux]
  | 1, A => by rw [evaluateAux, Matrix.det_fin_one]; rfl
  | n + 2, A => by
    rw [evaluateAux]
    cases hpivot : pivot A with
    | none =>
      have hcol (i : Fin (n+2)) : unpack A i 0 = 0 := by
        have hi := List.find?_eq_none.mp hpivot i (List.mem_finRange i)
        simpa [unpack] using hi
      exact (Matrix.det_eq_zero_of_column_eq_zero 0 hcol).symm
    | some r =>
      let T := movePivot A r
      let p := entry T 0 0
      let B := adjStep T
      let d := divisor previous B
      let C := divideEntries d B
      have hp : p ≠ 0 := by
        have hi := List.find?_some hpivot
        change unpack T 0 0 ≠ 0
        rw [show unpack T = (unpack A).submatrix (Equiv.swap 0 r) id from unpack_movePivot A r]
        simpa [unpack] using hi
      have hs : d^(n+1) * (unpack C).det = (unpack B).det := by
        have hc := congrArg Matrix.det (divideEntries_exact previous B)
        rwa [Matrix.det_smul, Fintype.card_fin] at hc
      have hn : (unpack B).det = p^n * (unpack T).det := by
        change (unpack (adjStep T)).det = _
        rw [unpack_adjStep]
        exact det_numeratorMatrix (unpack T) hp
      have hr : (unpack T).det = if r = 0 then (unpack A).det else -(unpack A).det := by
        rw [show unpack T = (unpack A).submatrix (Equiv.swap 0 r) id from unpack_movePivot A r,
          Matrix.det_permute, Equiv.Perm.sign_swap']
        by_cases h : r = 0 <;> simp [h, eq_comm]
      let value := (d^(n+1) * evaluateAux p (n+1) C) / p^n
      change (if r = 0 then value else -value) = _
      have hv : value = (unpack T).det := by
        dsimp only [value]
        rw [evaluateAux_eq_det p (n+1) C, hs, hn, Int.mul_ediv_cancel_left _ (pow_ne_zero _ hp)]
      rw [hv, hr]
      split <;> simp_all
termination_by structural n => n

/-- The executable evaluator gives the Mathlib determinant of every integer matrix. -/
theorem evaluate_eq_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : evaluate A = A.det := by
  unfold evaluate
  rw [evaluateAux_eq_det, unpack_pack]

private def finalPivot (previous : ℤ) : (n : ℕ) → Square n → Option ℤ
  | 0, _ => some 1
  | 1, A => some (entry A 0 0)
  | n + 2, A =>
    match pivot A with
    | none => some 0
    | some r =>
      let T := movePivot A r
      let p := entry T 0 0
      let B := adjStep T
      if divisor previous B = previous then
        (finalPivot p (n+1) (divideEntries previous B)).map fun z => if r = 0 then z else -z
      else none
termination_by structural n => n

private theorem finalPivot_sound (previous : ℤ) : (n : ℕ) → (A : Square n) → (z : ℤ) →
    finalPivot previous n A = some z → (unpack A).det = previous^(n-1) * z
  | 0, A, z, hz => by simpa [finalPivot] using hz
  | 1, A, z, hz => by simpa [finalPivot, Matrix.det_fin_one, unpack] using hz
  | n + 2, A, z, hresult => by
    rw [finalPivot] at hresult
    cases hpivot : pivot A with
    | none =>
      have hz : 0 = z := by simpa [hpivot] using hresult
      have hcol (i : Fin (n+2)) : unpack A i 0 = 0 := by
        have hi := List.find?_eq_none.mp hpivot i (List.mem_finRange i)
        simpa [unpack] using hi
      rw [← hz, mul_zero, Matrix.det_eq_zero_of_column_eq_zero 0 hcol]
    | some r =>
      let T := movePivot A r
      let p := entry T 0 0
      let B := adjStep T
      let C := divideEntries previous B
      simp only [hpivot] at hresult
      change (if divisor previous B = previous then
        (finalPivot p (n+1) C).map (fun y => if r = 0 then y else -y) else none) = some z at hresult
      split at hresult
      next hd =>
        cases hrec : finalPivot p (n+1) C with
        | none => simp [hrec] at hresult
        | some y =>
          have hz : (if r = 0 then y else -y) = z := by simpa [hrec] using hresult
          have hp : p ≠ 0 := by
            have hi := List.find?_some hpivot
            change unpack T 0 0 ≠ 0
            rw [show unpack T = (unpack A).submatrix (Equiv.swap 0 r) id from unpack_movePivot A r]
            simpa [unpack] using hi
          have hC : (unpack C).det = p^n * y :=
            finalPivot_sound p (n+1) C y hrec
          have hB : previous^(n+1) * (unpack C).det = (unpack B).det := by
            have hs := congrArg Matrix.det (divideEntries_exact previous B)
            rwa [hd, Matrix.det_smul, Fintype.card_fin] at hs
          have hn : (unpack B).det = p^n * (unpack T).det := by
            change (unpack (adjStep T)).det = _
            rw [unpack_adjStep]
            exact det_numeratorMatrix (unpack T) hp
          have ht : (unpack T).det = previous^(n+1)*y := by
            apply mul_left_cancel₀ (pow_ne_zero n hp)
            rw [← hn, ← hB, hC]
            ring
          have hr : (unpack T).det = if r = 0 then (unpack A).det else -(unpack A).det := by
            rw [show unpack T = (unpack A).submatrix (Equiv.swap 0 r) id from unpack_movePivot A r,
              Matrix.det_permute, Equiv.Perm.sign_swap']
            by_cases h : r = 0 <;> simp [h, eq_comm]
          change (unpack A).det = previous^(n+1) * z
          rw [← hz]
          by_cases h : r = 0
          · rw [if_pos h] at hr ⊢
            rw [← hr, ht]
          · rw [if_neg h] at hr ⊢
            rw [← neg_neg ((unpack A).det), ← hr, ht, mul_neg]
      next hd => simp at hresult
termination_by structural n => n

/-- Use the final signed Bareiss pivot whenever every division was exact. -/
def evaluateFast {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  match finalPivot 1 n (pack A) with
  | some z => z
  | none => evaluate A

/-- The final-pivot implementation gives the Mathlib determinant. -/
theorem evaluateFast_eq_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : evaluateFast A = A.det := by
  unfold evaluateFast
  cases h : finalPivot 1 n (pack A) with
  | none => rw [evaluate_eq_det]
  | some z => simpa [unpack_pack] using (finalPivot_sound 1 n (pack A) z h).symm

/-- An integer determinant can be evaluated before mapping the entries into a coefficient ring. -/
theorem map_evaluate_eq_det {R : Type*} [CommRing R] {n : ℕ} (f : ℤ →+* R)
    (A : Matrix (Fin n) (Fin n) ℤ) : f (evaluate A) = (A.map f).det :=
  (congrArg f (evaluate_eq_det A)).trans (f.map_det A)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
/-- Direct kernel evaluation of the reference matching Hessian. -/
theorem evaluate_reference : evaluate (hessian ((ones : Fin 14 → ℤ) - referenceGap)) = -4 := by
  decide +kernel

private def sampleGap : Fin 14 → ℤ := fun i =>
  referenceGap i + BlockGapCoordinates.ordinaryInt 0 (basisIndex i) +
    2 * BlockGapCoordinates.ordinaryInt 3 (basisIndex i) +
    3 * BlockGapCoordinates.ordinaryInt 9 (basisIndex i)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
/-- The evaluated cleared Hessian at the integer three-axis sample `(1, 2, 3)`. -/
theorem evaluate_sample :
    evaluate (cubic sampleGap • hessian ones - (3 * quadratic sampleGap) • hessian sampleGap) =
      -8226356490141696 := by
  have hc : cubic sampleGap = 36 := by decide +kernel
  have hk : quadratic sampleGap = 2 := by decide +kernel
  rw [hc, hk]
  decide +kernel

end OMA.MDO4.ExactDeterminant
