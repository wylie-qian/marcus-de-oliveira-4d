import MDO4.OrdinaryPairBudget
import MDO4.MatchingDetCertificate

/-! A nonsingular matching pencil for the canonical `2143, 4312` pair. -/

namespace OMA.MDO4.BudgetPrincipalCross

open scoped BigOperators Matrix
open Matrix SpectralMatching SpectralCubic
open MatchingDetCertificate (map_hessian referenceGap)
open OrdinaryPairBudget (pairGap budgetOn_of_pair_nonsingular)
open BudgetSymmetry (BudgetOn budgetOn_map_iff)

private abbrev IntMat := Matrix (Fin 14) (Fin 14) ℤ
private abbrev RealMat := Matrix (Fin 14) (Fin 14) ℝ

private def axis {R : Type*} [Ring R] (j : Fin 13) (i : Fin 14) : R :=
  BlockGapCoordinates.ordinaryInt j (basisIndex i)

private abbrev gap := pairGap 0 9

private def K (x y : ℝ) : ℝ := 1 + y - x*y
private def P (y : ℝ) : ℝ := 1 + y
private def Q (x y : ℝ) : ℝ := x^2*y + x*y + x + y + 1

private def referenceEntries : Fin 14 → ℤ := ![2, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0]
private def principalEntries : Fin 14 → ℤ := ![1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0]
private def crossedEntries : Fin 14 → ℤ := ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem basis_entries : ∀ i : Fin 14,
    (referenceGap : Fin 14 → ℤ) i = referenceEntries i ∧
    (axis 0 : Fin 14 → ℤ) i = principalEntries i ∧
    (axis 9 : Fin 14 → ℤ) i = crossedEntries i := by
  decide +kernel

private theorem gap_entries (x y : ℝ) :
    gap x y = ![2+x, 1+x+y, 1, 1+y, 0, 1+x, x, 0, 0, 0, 1, 0, 0, 0] := by
  funext i
  obtain ⟨he, hp, hc⟩ := basis_entries i
  change ((referenceGap : Fin 14 → ℤ) i : ℝ) + x * ((axis 0 : Fin 14 → ℤ) i : ℝ) +
    y * ((axis 9 : Fin 14 → ℤ) i : ℝ) = _
  rw [he, hp, hc]
  fin_cases i <;> norm_num [referenceEntries, principalEntries, crossedEntries]

/-- The two matching invariants on the principal and crossed ordinary axes. -/
theorem matching_invariants (x y : ℝ) :
    quadratic (pairGap 0 9 x y) = 2*(1+y-x*y) ∧ cubic (pairGap 0 9 x y) = 6*(1+y) := by
  change quadratic (gap x y) = _ ∧ cubic (gap x y) = _
  constructor
  · simp [gap_entries, quadratic, polar, hessian, mulVec, dotProduct, sum14, ones]
    ring
  · simp [gap_entries, cubic, polar, hessian, mulVec, dotProduct, sum14]
    ring

private def cleared (x y : ℝ) : RealMat := P y • hessian ones - K x y • hessian (gap x y)

private abbrev size (i : Fin 4) : ℕ :=
  match i.val with
  | 0 => 5
  | 1 => 2
  | 2 => 6
  | _ => 1
private def offset : Fin 4 → ℕ := ![0, 5, 7, 13]
private abbrev Parts := (i : Fin 4) × Fin (size i)
private abbrev Blocks (R : Type*) := (i : Fin 4) → Matrix (Fin (size i)) (Fin (size i)) R

private def locate (p : Parts) : Fin 14 :=
  ⟨offset p.1 + p.2.val, by
    rcases p with ⟨i, p⟩
    have h := p.isLt
    fin_cases i
    · change p.val < 5 at h
      change 0 + p.val < 14
      omega
    · change p.val < 2 at h
      change 5 + p.val < 14
      omega
    · change p.val < 6 at h
      change 7 + p.val < 14
      omega
    · change p.val < 1 at h
      change 13 + p.val < 14
      omega⟩

private noncomputable def split : Parts ≃ Fin 14 := Equiv.ofBijective locate (by decide +kernel)

private def blocks {R : Type*} [CommRing R] (a : R) (B : Matrix (Fin 2) (Fin 2) R)
    (C : Matrix (Fin 6) (Fin 6) R) (d : R) : Blocks R :=
  Fin.cases (motive := fun i => Matrix (Fin (size i)) (Fin (size i)) R)
    (a • (1 : Matrix (Fin 5) (Fin 5) R)) (Fin.cases B (Fin.cases C (fun _ => !![d])))

@[simp] private theorem blocks_at_zero {R : Type*} [CommRing R] (a B C d) :
    blocks a B C d 0 = a • (1 : Matrix (Fin 5) (Fin 5) R) := rfl

@[simp] private theorem blocks_at_one {R : Type*} [CommRing R] (a B C d) :
    blocks (R := R) a B C d 1 = B := rfl

@[simp] private theorem blocks_at_two {R : Type*} [CommRing R] (a B C d) :
    blocks (R := R) a B C d 2 = C := rfl

@[simp] private theorem blocks_at_three {R : Type*} [CommRing R] (a B C d) :
    blocks (R := R) a B C d 3 = !![d] := rfl

private def blockLowerPart {R : Type*} [CommRing R] :
    Matrix (Fin 14) (Fin 14) R →ₗ[R] Matrix Parts Parts R where
  toFun A := Matrix.of fun i j => if j.1 ≤ i.1 then A (locate i) (locate j) else 0
  map_add' _ _ := Matrix.ext fun i j => by
    by_cases hij : j.1 ≤ i.1 <;> simp [hij]
  map_smul' _ _ := Matrix.ext fun i j => by
    by_cases hij : j.1 ≤ i.1 <;> simp [hij]

private theorem blockLowerPart_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin 14) (Fin 14) R) : (blockLowerPart A).map f = blockLowerPart (A.map f) := by
  ext i j
  by_cases hij : j.1 ≤ i.1 <;> simp [blockLowerPart, hij]

private def blockEquiv (b : Fin 4) : Fin (size b) ≃ {p : Parts // p.1 = b} where
  toFun i := ⟨⟨b,i⟩,rfl⟩
  invFun p := p.property ▸ p.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨k,i⟩,h⟩
    cases h
    rfl

private theorem det_of_blockLowerPart {R : Type*} [CommRing R] (A : Matrix (Fin 14) (Fin 14) R)
    (D : Blocks R) (h : blockLowerPart A = blockDiagonal' D) : A.det = ∏ i, (D i).det := by
  let T := A.submatrix split split
  have hd : (blockDiagonal' D).BlockTriangular Sigma.fst := blockTriangular_blockDiagonal' D
  have he (i j : Parts) (hle : j.1 ≤ i.1) : T i j = blockDiagonal' D i j := by
    change A (locate i) (locate j) = _
    simpa [blockLowerPart, hle] using congrArg (fun M : Matrix Parts Parts R => M i j) h
  have ht : T.BlockTriangular Sigma.fst := fun i j hij => (he i j hij.le).trans (hd hij)
  rw [← Matrix.det_submatrix_equiv_self split A]
  change T.det = _
  rw [ht.det_fintype]
  apply Finset.prod_congr rfl
  intro b _
  rw [← Matrix.det_submatrix_equiv_self (blockEquiv b)]
  congr 1
  ext i j
  change T ⟨b,i⟩ ⟨b,j⟩ = D b i j
  exact (he ⟨b,i⟩ ⟨b,j⟩ le_rfl).trans (Matrix.blockDiagonal'_apply_eq D b i j)

private def left : IntMat :=
  !![0, 0, 0, 0, 0, -4, 0, 0, 0, 0, -4, 0, 0, 0;
    0, 0, 0, 2, -2, 0, 0, 2, 2, -2, -2, 2, 0, -2;
    0, 0, 4, 2, 2, 0, 0, 2, 2, 2, 2, -2, 0, 2;
    0, 0, 0, 2, -2, 0, 0, -2, 2, -2, 2, 2, 0, 2;
    0, 0, 0, 2, 2, 0, 0, -2, -2, 2, 2, 2, 4, 2;
    0, 0, -1, 0, 0, 0, 0, 0, -1, 1, 0, 1, 2, -1;
    -2, 0, -1, 2, 0, 0, 2, 0, 3, 1, 2, 1, 0, 3;
    -4, -4, 0, -2, -2, -4, -4, 0, -2, -2, 0, -2, -2, -2;
    0, 0, 2, 0, 0, -4, -4, 0, -2, -2, 0, -2, 0, -2;
    -2, -4, 4, -2, 0, 0, -2, 6, 0, 0, 4, 0, 0, 0;
    2, 4, -4, 0, 2, 4, 6, -4, 2, 2, -2, 2, 0, 2;
    8, 4, 4, 0, 4, 8, 8, 4, 4, 4, 4, 4, 4, 4;
    4, 4, -4, 0, 0, 4, 4, -4, 0, 0, -4, 0, 0, 0;
    0, 0, -4, 0, 0, 0, 0, -4, 0, 0, -4, 0, 0, 0]

private def right : IntMat :=
  !![1, 0, 1, 1, 0, 2, 0, 1, 1, 2, 1, 0, 2, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 1, -1, 1, 1, 2, 2, 1, 0, 2, 0;
    0, 1, 0, -1, 1, -2, 0, 1, 1, 0, 1, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 1;
    0, 0, -1, -1, 0, -2, 0, 1, -1, -2, -1, 1, -1, 0;
    0, 0, -1, 0, 1, -2, 0, 0, 1, 1, 1, 0, 0, 0;
    0, 0, -1, -1, 1, -4, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0;
    0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def shiftBlocks : Blocks ℤ :=
  blocks 0
    !![0, 0;
    4, 4]
    !![0, 0, 0, 0, 0, -2;
    0, 0, 0, 0, 0, 0;
    -4, 0, 0, 0, 0, -4;
    0, 0, 0, 0, 0, 2;
    0, 0, -4, -4, 4, 0;
    0, 0, 0, 0, 0, 4]
    0

private def principalBlocks : Blocks ℤ :=
  blocks 0
    !![-4, 4;
    0, 0]
    !![0, 0, 0, 0, 0, -2;
    0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0;
    0, -4, 0, -4, 0, 2;
    0, 0, 4, -4, 0, 8;
    0, 0, 0, 0, 0, 0]
    0

private def crossedBlocks : Blocks ℤ :=
  blocks 0
    0
    !![0, 0, 0, -4, 2, 0;
    -4, 0, 0, -4, 0, 0;
    0, 0, 0, 0, 0, 0;
    0, 0, 0, 4, -2, 0;
    0, 0, 0, 8, -4, 0;
    0, 0, -4, 4, 0, -4]
    (-4)

private def referenceBlocks : Blocks ℤ := blocks 4 (4 • 1) (4 • 1) 4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem reference_flag :
    blockLowerPart (left * hessian ((ones : Fin 14 → ℤ) - referenceGap) * right) =
      blockDiagonal' referenceBlocks := by
  rw [← Matrix.mulᵣ_eq, ← Matrix.mulᵣ_eq]
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem shift_flag :
    blockLowerPart (left * hessian (ones : Fin 14 → ℤ) * right) = blockDiagonal' shiftBlocks := by
  rw [← Matrix.mulᵣ_eq, ← Matrix.mulᵣ_eq]
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem principal_flag :
    blockLowerPart (left * hessian (axis 0 : Fin 14 → ℤ) * right) = blockDiagonal' principalBlocks := by
  rw [← Matrix.mulᵣ_eq, ← Matrix.mulᵣ_eq]
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem crossed_flag :
    blockLowerPart (left * hessian (axis 9 : Fin 14 → ℤ) * right) = blockDiagonal' crossedBlocks := by
  rw [← Matrix.mulᵣ_eq, ← Matrix.mulᵣ_eq]
  decide +kernel

private def toReal : ℤ →+* ℝ := Int.castRingHom ℝ

private theorem real_flag (v : Fin 14 → ℤ) (D : Blocks ℤ)
    (h : blockLowerPart (left * hessian v * right) = blockDiagonal' D) :
    blockLowerPart (left.map toReal * hessian (toReal ∘ v) * right.map toReal) =
      blockDiagonal' (fun i => (D i).map toReal) := by
  rw [← map_hessian, ← Matrix.map_mul, ← Matrix.map_mul, ← blockLowerPart_map, h,
    Matrix.blockDiagonal'_map _ _ (map_zero toReal)]

private theorem hessian_sub (v w : Fin 14 → ℝ) : hessian (v - w) = hessian v - hessian w := by
  rw [sub_eq_add_neg, hessian_add, ← neg_one_smul ℝ w, hessian_smul, neg_one_smul, sub_eq_add_neg]

private def transformedBlocks (x y : ℝ) : Blocks ℝ :=
  K x y • (fun i => (referenceBlocks i).map toReal) +
    (P y - K x y) • (fun i => (shiftBlocks i).map toReal) -
    (K x y*x) • (fun i => (principalBlocks i).map toReal) -
    (K x y*y) • (fun i => (crossedBlocks i).map toReal)

private theorem transformedBlocks_entry (x y : ℝ) (b : Fin 4) (i j : Fin (size b)) :
    transformedBlocks x y b i j = K x y * (referenceBlocks b i j : ℝ) +
      (P y - K x y) * (shiftBlocks b i j : ℝ) -
      (K x y*x) * (principalBlocks b i j : ℝ) -
      (K x y*y) * (crossedBlocks b i j : ℝ) := rfl

private theorem transform_flag (x y : ℝ) :
    blockLowerPart (left.map toReal * cleared x y * right.map toReal) =
      blockDiagonal' (transformedBlocks x y) := by
  let k := K x y
  let p := P y
  have hg : gap x y = referenceGap + x • axis 0 + y • axis 9 := by
    funext i
    rfl
  have hA : cleared x y = k • hessian ((ones : Fin 14 → ℝ) - referenceGap) +
      (p-k) • hessian ones - (k*x) • hessian (axis 0) - (k*y) • hessian (axis 9) := by
    change p • hessian ones - k • hessian (gap x y) = _
    rw [hg, hessian_add, hessian_add, hessian_smul, hessian_smul, hessian_sub]
    module
  have href : toReal ∘ ((ones : Fin 14 → ℤ) - referenceGap) = (ones : Fin 14 → ℝ) - referenceGap := by
    funext i
    simp [toReal, ones, referenceGap, Pi.sub_apply]
  have hone : toReal ∘ (ones : Fin 14 → ℤ) = (ones : Fin 14 → ℝ) := by
    funext i
    simp [ones]
  have hAxis (i : Fin 13) : toReal ∘ (axis i : Fin 14 → ℤ) = (axis i : Fin 14 → ℝ) := by
    funext j
    simp [toReal, axis]
  have h₀ := real_flag _ _ reference_flag
  have h₁ := real_flag _ _ shift_flag
  have h₂ := real_flag _ _ principal_flag
  have h₃ := real_flag _ _ crossed_flag
  rw [href] at h₀
  rw [hone] at h₁
  rw [hAxis] at h₂ h₃
  rw [hA]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.mul_smul, map_add, map_sub, map_smul, h₀, h₁, h₂, h₃, transformedBlocks,
    Matrix.blockDiagonal'_smul, Matrix.blockDiagonal'_add, Matrix.blockDiagonal'_sub, k, p]

private def small (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let k := K x y
  !![4*(x+1)*k, -4*x*k; 4*x*y, 4*P y]

private def core (x y : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let k := K x y
  let p := P y
  !![4*k, 0, 0, 4*y*k, -2*y*k, 2*x*(k-y);
    4*y*k, 4*k, 0, 4*y*k, 0, 0;
    -4*x*y, 0, 4*k, 0, 0, -4*x*y;
    0, 4*x*k, 0, 4*(x-y+1)*k, 2*y*k, -2*x*(k-y);
    0, 0, -4*x*(k+y), 4*(x*(k-y)-2*y*k), 4*(k*y+p), -8*x*k;
    0, 0, 4*y*k, -4*y*k, 0, 4*(k*y+p)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem blocks_form (x y : ℝ) : transformedBlocks x y =
    blocks (4*K x y) (small x y) (core x y) (4*P y*K x y) := by
  funext i
  fin_cases i
  · change transformedBlocks x y 0 = (4*K x y) • (1 : Matrix (Fin 5) (Fin 5) ℝ)
    refine Matrix.ext fun (a b : Fin 5) => ?_
    refine (transformedBlocks_entry x y 0 a b).trans ?_
    by_cases h : a = b
    all_goals
      norm_num [referenceBlocks, shiftBlocks, principalBlocks, crossedBlocks,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, h]
    all_goals ring
  · change transformedBlocks x y 1 = small x y
    refine Matrix.ext fun (a b : Fin 2) => ?_
    refine (transformedBlocks_entry x y 1 a b).trans ?_
    fin_cases a <;> fin_cases b <;>
      norm_num [referenceBlocks, shiftBlocks, principalBlocks, crossedBlocks,
        small, Matrix.one_apply, Matrix.ofNat_apply, Matrix.smul_apply, smul_eq_mul, K, P] <;> ring
  · change transformedBlocks x y 2 = core x y
    refine Matrix.ext fun (a b : Fin 6) => ?_
    refine (transformedBlocks_entry x y 2 a b).trans ?_
    fin_cases a <;> fin_cases b <;>
      norm_num [referenceBlocks, shiftBlocks, principalBlocks, crossedBlocks,
        core, Matrix.one_apply, Matrix.ofNat_apply, Matrix.smul_apply, smul_eq_mul, K, P] <;> ring
  · change transformedBlocks x y 3 = !![4*P y*K x y]
    refine Matrix.ext fun (a b : Fin 1) => ?_
    refine (transformedBlocks_entry x y 3 a b).trans ?_
    fin_cases a
    fin_cases b
    norm_num [referenceBlocks, shiftBlocks, principalBlocks, crossedBlocks, K, P]
    ring

private theorem det_small (x y : ℝ) : (small x y).det = 4^2 * K x y * Q x y := by
  simp [small, K, P, Q]
  ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem det_core (x y : ℝ) : (core x y).det = 4^6 * P y * (K x y)^5 * Q x y := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_submatrix,
    Matrix.submatrix_apply, core, Fin.succAbove, Fin.castSucc, Fin.succ]
  unfold K P Q
  ring

private theorem det_cleared_ne_zero (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hk : K x y ≠ 0) : (cleared x y).det ≠ 0 := by
  have hp : 0 < P y := by unfold P; positivity
  have hq : 0 < Q x y := by unfold Q; positivity
  have h := det_of_blockLowerPart _ _ (transform_flag x y)
  rw [blocks_form, Fin.prod_univ_four] at h
  have h₀ : (blocks (4*K x y) (small x y) (core x y) (4*P y*K x y) 0).det = (4*K x y)^5 := by
    change ((4*K x y) • (1 : Matrix (Fin 5) (Fin 5) ℝ)).det = _
    simp
  have h₃ : (blocks (4*K x y) (small x y) (core x y) (4*P y*K x y) 3).det = 4*P y*K x y := by
    exact Matrix.det_fin_one_of (4*P y*K x y)
  change _ = _ * (small x y).det * (core x y).det * _ at h
  rw [h₀, h₃, det_small, det_core] at h
  intro hz
  rw [Matrix.det_mul, Matrix.det_mul, hz, mul_zero, zero_mul] at h
  exact (by positivity : (4*K x y)^5 * (4^2*K x y*Q x y) *
    (4^6*P y*(K x y)^5*Q x y) * (4*P y*K x y) ≠ 0) h.symm

/-- The principal and crossed slice has nonsingular Hessian at its forced height. -/
theorem nonsingular_at_forced_height (x y m : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hheight : 3*m*quadratic (pairGap 0 9 x y) = cubic (pairGap 0 9 x y)) :
    (hessian (m • ones - pairGap 0 9 x y)).det ≠ 0 := by
  have ⟨hq, hc⟩ := matching_invariants x y
  have hmk : K x y * m = P y := by
    rw [hq, hc] at hheight
    unfold K P
    nlinarith only [hheight]
  have hk : K x y ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hmk
    exact (by unfold P; positivity : 0 < P y).ne' hmk.symm
  have hs : K x y • hessian (m • ones - gap x y) = cleared x y := by
    rw [hessian_sub, hessian_smul, smul_sub, smul_smul, hmk]
    rfl
  intro hz
  apply det_cleared_ne_zero x y hx hy hk
  rw [← hs, Matrix.det_smul, hz, mul_zero]

/-- Every subset of the `2143, 4312` axes passes the actual unitary budget test. -/
theorem budgetOn_of_subset {S : Finset (Fin 13)} (hs : S ⊆ ({0,9} : Finset (Fin 13))) : BudgetOn S :=
  budgetOn_of_pair_nonsingular (by decide) nonsingular_at_forced_height hs

/-- Physical stabilizer translates of the same support pass the budget test. -/
theorem budgetOn_of_mapped_subset (S : Finset (Fin 13)) (r : Fin 24)
    (hs : S.map (ContactOrbitData.axis r).toEmbedding ⊆ ({0,9} : Finset (Fin 13))) : BudgetOn S :=
  (budgetOn_map_iff r S).mp (budgetOn_of_subset hs)

end OMA.MDO4.BudgetPrincipalCross
