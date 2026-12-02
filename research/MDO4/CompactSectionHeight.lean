import MDO4.CompactSectionSchur
import MDO4.EliminantAxisDegree
import MDO4.ReducedHeightValue

/-! Delay the largest ordinary axis and the height on their common kernel. -/
namespace OMA.MDO4.CompactSectionHeight

open Matrix
open scoped Matrix BigOperators
open SpectralCubic
open TripleKroneckerValue (gap)
open CompactSectionSchur (Supported shifted)
open BlockGapCoordinates (exceptionalInt ordinaryInt)
open SpectralMatching (basisIndex hessian)
open EliminantAxisDegree (direction hessian_direction_mul_direction quadratic_direction)

private abbrev Mat := Matrix (Fin 14) (Fin 14) ℤ

private def lowGap {s : ℕ} (axes : Fin (s+1) → Fin 13) (x : Fin (s+1) → ℤ) : Fin 14 → ℤ :=
  fun i => exceptionalInt (basisIndex i) +
    ∑ j : Fin s, x j.castSucc*ordinaryInt (axes j.castSucc) (basisIndex i)

/-- Both height invariants are affine in the largest ordinary coordinate. -/
def invariants {s : ℕ} (axes : Fin (s+1) → Fin 13) (x : Fin (s+1) → ℤ) : ℤ × ℤ :=
  let g := lowGap axes x
  let a := direction (R := ℤ) (axes (Fin.last s))
  let t := x (Fin.last s)
  (quadratic g+2*t*polar g ones a,cubic g+3*t*polar g a g)

theorem invariants_eq {s : ℕ} (axes : Fin (s+1) → Fin 13) (x : Fin (s+1) → ℤ) :
    invariants axes x = (quadratic (gap axes x),cubic (gap axes x)) := by
  let g := lowGap axes x
  let i := axes (Fin.last s)
  let u := direction (R := ℤ) i
  let t := x (Fin.last s)
  have hgap : gap axes x = g+t • u := by
    funext j
    simp only [gap,g,lowGap,Fin.sum_univ_castSucc,Pi.add_apply,Pi.smul_apply,smul_eq_mul,u,i,t,direction,
      Int.cast_id,add_assoc]
  have hq₀ : polar u ones u = 0 := quadratic_direction i
  have hv : hessian u *ᵥ u = 0 := hessian_direction_mul_direction i
  have hq₁ : quadratic (g+t • u) =
      polar g ones g+t*(polar g ones u+polar u ones g)+t^2*polar u ones u := by
    simp only [quadratic,polar,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,
      smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  have hcu : polar u g u = 0 := by
    rw [polar_exchange_last,polar_exchange_outer]
    simp [polar,hv]
  have hu : cubic u = 0 := by simp [cubic,polar,hv]
  rw [hgap]
  apply Prod.ext
  · change quadratic g+2*t*polar g ones u = quadratic (g+t • u)
    rw [hq₁,hq₀,polar_exchange_outer u ones g]
    change polar g ones g+2*t*polar g ones u = _
    ring
  · change cubic g+3*t*polar g u g = cubic (g+t • u)
    rw [cubic_add_smul,hcu,hu,mul_zero,add_zero,mul_zero,add_zero]

/-- A common-kernel basis with cached integer direction matrices. -/
structure Basis (a : Fin 13) where
  leading : ℕ
  transform : Mat
  inverse : Mat
  directions : Fin 15 → Mat
  left_inverse : transform * inverse = 1
  leading_le : leading ≤ 10
  band : ∀ i j, (i.val < 10 ∧ 10 ≤ j.val) ∨ (j.val < 10 ∧ 10 ≤ i.val) → transform i j = 0
  directions_eq : ∀ k, directions k = transformᵀ * ReducedHeightData.matrices k * transform
  supported_shift : ∀ i j, i.val < leading ∨ j.val < leading → directions 0 i j = 0
  supported_axis : ∀ i j, i.val < leading ∨ j.val < leading → directions a.succ.succ i j = 0

private def conjugate {a : Fin 13} (P : Basis a) : Mat →ₗ[ℤ] Mat where
  toFun A := P.transformᵀ*A*P.transform
  map_add' A B := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' c A := by
    change P.transformᵀ*(c • A)*P.transform = c • (P.transformᵀ*A*P.transform)
    rw [Matrix.mul_smul,Matrix.smul_mul]

private theorem det_conjugate {a : Fin 13} (P : Basis a) (A : Mat) :
    (conjugate P A).det = A.det := by
  have h := congrArg Matrix.det P.left_inverse
  rw [Matrix.det_mul,Matrix.det_one] at h
  have hs : P.transform.det^2 = 1 := by
    obtain hb | hb := Int.isUnit_eq_one_or (IsUnit.of_mul_eq_one _ h)
    · rw [hb,one_pow]
    · rw [hb]; norm_num
  change (P.transformᵀ*A*P.transform).det = A.det
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  calc
    _ = P.transform.det^2*A.det := by ring
    _ = _ := by rw [hs,one_mul]

private def scalars (k : ℤ) (j : Fin 14) : ℤ := if j.val < 10 then 1 else 3*k

private theorem diag_commute {a : Fin 13} (P : Basis a) (k : ℤ) :
    diagonal (scalars k)*P.transform = P.transform*diagonal (scalars k) := by
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases hi : i.val < 10 <;> by_cases hj : j.val < 10
  · simp [scalars,hi,hj]
  · rw [P.band i j (Or.inl ⟨hi,Nat.le_of_not_gt hj⟩),mul_zero,zero_mul]
  · rw [P.band i j (Or.inr ⟨hj,Nat.le_of_not_gt hi⟩),mul_zero,zero_mul]
  · simp [scalars,hi,hj,mul_comm]

private theorem conjugate_diag {a : Fin 13} (P : Basis a) (A : Mat) (k : ℤ) :
    conjugate P (A*diagonal (scalars k)) = conjugate P A*diagonal (scalars k) := by
  change P.transformᵀ*(A*diagonal (scalars k))*P.transform =
    (P.transformᵀ*A*P.transform)*diagonal (scalars k)
  simp only [Matrix.mul_assoc,diag_commute P k]

private def lowMatrix {s : ℕ} (D : Fin 15 → Mat) (axes : Fin (s+1) → Fin 13) (x : Fin (s+1) → ℤ) : Mat :=
  D 1 + ∑ i : Fin s, x i.castSucc • D (axes i.castSucc).succ.succ

private theorem lowMatrix_eq {a : Fin 13} {s : ℕ} (P : Basis a)
    (axes : Fin (s+1) → Fin 13) (x : Fin (s+1) → ℤ) :
    lowMatrix P.directions axes x = conjugate P (lowMatrix ReducedHeightData.matrices axes x) := by
  have he (k : Fin 15) : P.directions k = conjugate P (ReducedHeightData.matrices k) := P.directions_eq k
  simp only [lowMatrix,map_add,map_sum,map_smul,he]

set_option maxRecDepth 18000 in
private theorem shift_zero (i j : Fin 14) (h : j.val < 10) : ReducedHeightData.matrices 0 i j = 0 := by
  have he : ∀ a b : Fin 14, (if b.val < 10 then ReducedHeightData.matrices 0 a b else 0) = 0 := by
    decide +kernel
  simpa only [if_pos h] using he i j

private theorem raw_matrix {s : ℕ} (axes : Fin (s+1) → Fin 13) (x : Fin (s+1) → ℤ) :
    let k := quadratic (gap axes x)
    let c := cubic (gap axes x)
    let D := ReducedHeightData.matrices
    let T := -(lowMatrix D axes x) - x (Fin.last s) • D (axes (Fin.last s)).succ.succ
    ReducedHeightValue.matrix axes x = T * diagonal (scalars k) + c • D 0 := by
  let k := quadratic (gap axes x)
  let c := cubic (gap axes x)
  let D := ReducedHeightData.matrices
  let G := D 1+∑ i : Fin (s+1), x i • D (axes i).succ.succ
  let H := lowMatrix D axes x
  let T := x (Fin.last s) • D (axes (Fin.last s)).succ.succ
  have hG : G = H+T := by
    simp only [G,H,T,lowMatrix,Fin.sum_univ_castSucc,add_assoc]
  ext i j
  change (if j.val < 10 then -G i j else c*D 0 i j-(3*k)*G i j) =
    ((-H-T)*diagonal (scalars k)+c • D 0) i j
  simp only [hG,Matrix.add_apply,Matrix.mul_diagonal,Matrix.neg_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul]
  by_cases hj : j.val < 10
  · have hz : D 0 i j = 0 := shift_zero i j hj
    simp only [if_pos hj,scalars,mul_one,hz,mul_zero,add_zero]
    ring
  · simp only [if_neg hj,scalars]
    ring

private def tailUpdate {a : Fin 13} (P : Basis a) (x k c : ℤ) : Mat :=
  (-(x • P.directions a.succ.succ))*diagonal (scalars k)+c • P.directions 0

private theorem update_supported {a : Fin 13} (P : Basis a) (x k c : ℤ) :
    Supported P.leading (tailUpdate P x k c) (scalars k) where
  left := by
    intro i j h
    simp only [tailUpdate,Matrix.add_apply,Matrix.mul_diagonal,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,
      P.supported_axis i j h,P.supported_shift i j h,mul_zero,neg_zero,zero_mul,add_zero]
  right := by
    intro i h
    exact if_pos (lt_of_lt_of_le h P.leading_le)

/-- The large last coordinate affects only the trailing Schur complement. -/
def evaluate {a : Fin 13} {s : ℕ} (P : Basis a) (axes : Fin (s+1) → Fin 13) (x : Fin (s+1) → ℤ) : ℤ :=
  let (k,c) := invariants axes x
  CompactSectionSchur.evaluate P.leading (-(lowMatrix P.directions axes x))
    (tailUpdate P (x (Fin.last s)) k c) (scalars k)

private theorem shifted_eq {a : Fin 13} {s : ℕ} (P : Basis a) (axes : Fin (s+1) → Fin 13)
    (x : Fin (s+1) → ℤ) (h : axes (Fin.last s) = a) :
    let g := gap axes x
    let k := quadratic g
    let c := cubic g
    shifted 1 (-(lowMatrix P.directions axes x))
      (tailUpdate P (x (Fin.last s)) k c) (scalars k) = conjugate P (ReducedHeightValue.matrix axes x) := by
  let g := gap axes x
  let k := quadratic g
  let c := cubic g
  let D := ReducedHeightData.matrices
  let H := lowMatrix D axes x
  let T := x (Fin.last s) • D a.succ.succ
  have he (i : Fin 15) : conjugate P (D i) = P.directions i := (P.directions_eq i).symm
  have hL : lowMatrix P.directions axes x = conjugate P H := lowMatrix_eq P axes x
  have hT : conjugate P T = x (Fin.last s) • P.directions a.succ.succ := by
    dsimp only [T]
    rw [map_smul,he]
  have hJ : conjugate P (c • D 0) = c • P.directions 0 := by rw [map_smul,he]
  have hraw := raw_matrix axes x
  rw [h] at hraw
  change ReducedHeightValue.matrix axes x = (-H-T)*diagonal (scalars k)+c • D 0 at hraw
  change shifted 1 (-(lowMatrix P.directions axes x))
    (tailUpdate P (x (Fin.last s)) k c) (scalars k) = _
  rw [hraw,map_add,conjugate_diag,map_sub,map_neg,hT,hJ,hL,sub_eq_add_neg,Matrix.add_mul]
  ext i j
  simp only [shifted,Matrix.of_apply,tailUpdate,Matrix.add_apply,Matrix.mul_diagonal,one_mul]
  ring

/-- The common-kernel evaluator computes the same determinant as the full reduced matrix. -/
theorem evaluate_eq_det {a : Fin 13} {s : ℕ} (P : Basis a) (axes : Fin (s+1) → Fin 13)
    (x : Fin (s+1) → ℤ) (h : axes (Fin.last s) = a) :
    evaluate P axes x = (ReducedHeightValue.matrix axes x).det := by
  rw [evaluate,invariants_eq]
  exact (CompactSectionSchur.evaluate_eq_det _ _ _ _ (update_supported _ _ _ _)).trans
    ((congrArg Matrix.det (shifted_eq P axes x h)).trans (det_conjugate _ _))

end OMA.MDO4.CompactSectionHeight
