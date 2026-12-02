import MDO4.SpectralMatching

/-! Rigidity of the eleven-contact spectral face. A fraction-free elimination
of the Hessian on that face leaves two equations. All row divisions below
are justified by the displayed nonvanishing hypotheses. -/

namespace OMA.MDO4.SpectralFace

open scoped BigOperators Matrix
open Matrix SpectralMatching

set_option maxRecDepth 8000

/-- A constant plus the exceptional ray and the two principal pair indicators,
in the fourteen matching coordinates. -/
noncomputable def faceShape (t m a b : ℝ) : Fin 14 → ℝ :=
  ![b + 2 * m + a + t, m + t, b + m + t, t, m + t, m + t, t, m + t, t, t, t, t, a + t, t]

private theorem face_cubic (t a b : ℝ) :
    let x := faceShape t 1 a b
    x ⬝ᵥ (hessian x *ᵥ x) = 6 * (t * (a*b+1) + 1) := by
  simp [faceShape, dotProduct, mulVec, hessian, sum14]
  ring

private theorem cancel_nonzero {d x : ℝ} (hd : d ≠ 0) (h : d*x = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_left hd

set_option maxHeartbeats 7000000 in
private theorem face_kernel (t a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : t * (a*b+1) + 1 = 0) (hab : a*b ≠ 1) (v : Fin 14 → ℝ)
    (hv : hessian (faceShape t 1 a b) *ᵥ v = 0) : v = 0 := by
  have hp : 0 < a*b+1 := by positivity
  have hA : 0 < a+1 := by positivity
  have hB : 0 < b+1 := by positivity
  have hD : a*b-1 ≠ 0 := sub_ne_zero.mpr hab
  have hpb : b*a+1 ≠ 0 := by simpa only [mul_comm b a] using ne_of_gt hp
  have hdb : b*a-1 ≠ 0 := by simpa only [mul_comm b a] using hD
  have nonzero0 : (b * a + 1 : ℝ) ≠ 0 := by
    exact hpb
  have nonzero1 : (b + 1 : ℝ) ≠ 0 := by
    exact ne_of_gt hB
  have nonzero2 : (b * a - 1 : ℝ) ≠ 0 := by
    exact hdb
  have nonzero3 : (2 : ℝ) ≠ 0 := by
    norm_num
  have nonzero4 : (-(b + 1) * (a + 1) ^ 2 * (b * a - 1) * (b * a + 1) ^ 2 : ℝ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hB)) (pow_ne_zero _ (ne_of_gt hA))) hdb) (pow_ne_zero _ hpb)
  have nonzero5 : (-a - 1 : ℝ) ≠ 0 := by
    linarith
  have nonzero6 : (a + 1 : ℝ) ≠ 0 := by
    exact ne_of_gt hA
  have r0 : (2) * v 0 + (b * a - 1) * v 1 + (-2) * v 2 + v 3 + v 4 + (b * a - 1) * v 5 + (-b * (a) ^ 2 - 2 * b * a - a - 1) * v 6 + v 7 + v 10 + -v 12 = 0 := by
    have h := congrFun hv 0
    simp [faceShape, hessian, mulVec, dotProduct, sum14] at h
    linear_combination (a*b+1) * h - ((-2) * v 0 + (2) * v 1 + (2) * v 2 + -v 3 + -v 4 + (2) * v 5 + -v 6 + -v 7 + -v 10 + v 12) * ht
  have r1 : (b * a - 1) * v 0 + (-2 * b * a) * v 1 + (-b * a + 1) * v 2 + (b * a) * v 3 + (b * a) * v 4 + (-b * a + 1) * v 5 + (b * (a) ^ 2 + 2 * b * a + a + 1) * v 6 + (b * a) * v 7 + (-b * a - 1) * v 8 + -v 10 + (-b * a) * v 12 = 0 := by
    have h := congrFun hv 1
    simp [faceShape, hessian, mulVec, dotProduct, sum14] at h
    linear_combination (a*b+1) * h - ((2) * v 0 + (-2) * v 1 + (-2) * v 2 + v 3 + v 4 + (-2) * v 5 + v 6 + v 7 + v 10 + -v 12) * ht
  have r2 : (-2) * v 0 + (-b * a + 1) * v 1 + (2) * v 2 + -v 3 + -v 4 + (-b * a + 1) * v 5 + (2 * a * (b * a + b + 1)) * v 6 + -v 7 + v 9 + -v 10 + v 11 = 0 := by
    have h := congrFun hv 2
    simp [faceShape, hessian, mulVec, dotProduct, sum14] at h
    linear_combination (a*b+1) * h - ((2) * v 0 + (-2) * v 1 + (-2) * v 2 + v 3 + v 4 + (-2) * v 5 + (2) * v 6 + v 7 + -v 9 + v 10 + -v 11) * ht
  have r3 : v 0 + (b * a) * v 1 + -v 2 + (-b * a) * v 4 + -v 5 + (-a * (b * a + b + 1)) * v 6 + v 7 + -v 9 = 0 := by
    have h := congrFun hv 3
    simp [faceShape, hessian, mulVec, dotProduct, sum14] at h
    linear_combination (a*b+1) * h - (-v 0 + v 1 + v 2 + -v 4 + v 5 + -v 6 + -v 7 + v 9) * ht
  have r4 : v 0 + (b * a) * v 1 + -v 2 + (-b * a) * v 3 + (b * a) * v 5 + (-b * (a) ^ 2 - 2 * b * a - a - 1) * v 6 + (b * a + 1) * v 8 + v 10 + (b * a) * v 11 = 0 := by
    have h := congrFun hv 4
    simp [faceShape, hessian, mulVec, dotProduct, sum14] at h
    linear_combination (a*b+1) * h - (-v 0 + v 1 + v 2 + -v 3 + v 5 + -v 6 + -v 10 + v 11) * ht
  have r5 : (b * a - 1) * v 0 + (-b * a + 1) * v 1 + (-b * a + 1) * v 2 + -v 3 + (b * a) * v 4 + (-2 * b * a) * v 5 + (b * (a) ^ 2 + 2 * b * a + a + 1) * v 6 + (b * a) * v 7 + (b * a) * v 10 + (-b * a) * v 12 + (-b * a - 1) * v 13 = 0 := by
    have h := congrFun hv 5
    simp [faceShape, hessian, mulVec, dotProduct, sum14] at h
    linear_combination (a*b+1) * h - ((2) * v 0 + (-2) * v 1 + (-2) * v 2 + v 3 + v 4 + (-2) * v 5 + v 6 + v 7 + v 10 + -v 12) * ht
  have r6 : (-b * (a) ^ 2 - 2 * b * a - a - 1) * v 0 + (b * (a) ^ 2 + 2 * b * a + a + 1) * v 1 + (2 * a * (b * a + b + 1)) * v 2 + (-a * (b * a + b + 1)) * v 3 + (-b * (a) ^ 2 - 2 * b * a - a - 1) * v 4 + (b * (a) ^ 2 + 2 * b * a + a + 1) * v 5 + (-2 * (a + 1) * (b * a + 1)) * v 6 + (-b * (a) ^ 2 - 2 * b * a - a - 1) * v 7 + ((a + 1) * (b * a + 1)) * v 8 + (-a * (b * a + b + 1)) * v 10 + ((b) ^ 2 * a + b * (a) ^ 2 + 2 * b * a + b + a + 1) * v 12 + ((a + 1) * (b * a + 1)) * v 13 = 0 := by
    have h := congrFun hv 6
    simp [faceShape, hessian, mulVec, dotProduct, sum14] at h
    linear_combination (a*b+1) * h - (-v 0 + v 1 + (2) * v 2 + -v 3 + -v 4 + v 5 + -v 7 + -v 10 + v 12) * ht
  have r7 : v 0 + (b * a) * v 1 + -v 2 + v 3 + (b * a) * v 5 + (-b * (a) ^ 2 - 2 * b * a - a - 1) * v 6 + (-b * a) * v 10 + (b * a) * v 11 + (b * a + 1) * v 13 = 0 := by
    have h := congrFun hv 7
    simp [faceShape, hessian, mulVec, dotProduct, sum14] at h
    linear_combination (a*b+1) * h - (-v 0 + v 1 + v 2 + -v 3 + v 5 + -v 6 + -v 10 + v 11) * ht
  have r8 : -v 1 + v 4 + (a + 1) * v 6 + (-a - 1) * v 13 = 0 := by
    apply cancel_nonzero nonzero0
    have h := congrFun hv 8
    simp [faceShape, hessian, mulVec, dotProduct, sum14] at h
    linear_combination (a*b+1) * h - (0) * ht
  have r9 : v 2 + -v 3 + -v 10 + (-b * (b * a + a + 1)) * v 11 = 0 := by
    have h := congrFun hv 9
    simp [faceShape, hessian, mulVec, dotProduct, sum14] at h
    linear_combination (a*b+1) * h - (-v 2 + v 3 + v 10 + -v 11) * ht
  have r10 : v 0 + -v 1 + -v 2 + v 4 + (b * a) * v 5 + (-a * (b * a + b + 1)) * v 6 + (-b * a) * v 7 + -v 9 = 0 := by
    have h := congrFun hv 10
    simp [faceShape, hessian, mulVec, dotProduct, sum14] at h
    linear_combination (a*b+1) * h - (-v 0 + v 1 + v 2 + -v 4 + v 5 + -v 6 + -v 7 + v 9) * ht
  have r11 : v 2 + (b * a) * v 4 + (b * a) * v 7 + (-b * (b * a + a + 1)) * v 9 = 0 := by
    have h := congrFun hv 11
    simp [faceShape, hessian, mulVec, dotProduct, sum14] at h
    linear_combination (a*b+1) * h - (-v 2 + v 4 + v 7 + -v 9) * ht
  have r12 : -v 0 + (-b * a) * v 1 + (-b * a) * v 5 + ((b) ^ 2 * a + b * (a) ^ 2 + 2 * b * a + b + a + 1) * v 6 = 0 := by
    have h := congrFun hv 12
    simp [faceShape, hessian, mulVec, dotProduct, sum14] at h
    linear_combination (a*b+1) * h - (v 0 + -v 1 + -v 5 + v 6) * ht
  have r13 : -v 5 + (a + 1) * v 6 + v 7 + (-a - 1) * v 8 = 0 := by
    apply cancel_nonzero nonzero0
    have h := congrFun hv 13
    simp [faceShape, hessian, mulVec, dotProduct, sum14] at h
    linear_combination (a*b+1) * h - (0) * ht
  have r14 : -v 0 + (-b * a) * v 1 + v 2 + (-b * a + 1) * v 5 + (b * (a) ^ 2 + 2 * b * a + a + 1) * v 6 + -v 8 + -v 10 = 0 := by
    apply cancel_nonzero nonzero0
    linear_combination (1) * r1 - (b * a) * r0
  have r15 : (b * (a) ^ 2 + a - 1) * v 6 + v 9 + v 11 + -v 12 = 0 := by
    linear_combination (1) * r2 - (-1) * r0
  have r16 : (2 * b * a + 1) * v 0 + ((b) ^ 2 * (a) ^ 2) * v 1 + (-2 * b * a - 1) * v 2 + (b * a) * v 4 + ((b) ^ 2 * (a) ^ 2) * v 5 + (-(b * a + 1) * (b * (a) ^ 2 + 2 * b * a + a + 1)) * v 6 + (b * a) * v 7 + (b * a + 1) * v 8 + (b * a + 1) * v 10 + (b * a) * v 11 + (-b * a) * v 12 = 0 := by
    linear_combination (1) * r4 - (-b * a) * r0
  have r17 : v 0 + -v 2 + v 4 + -v 5 + v 7 + v 10 + -v 12 + -v 13 = 0 := by
    apply cancel_nonzero nonzero0
    linear_combination (1) * r5 - (-1) * r0
  have r18 : (b * (a) ^ 2 + a - 1) * v 0 + ((b) ^ 2 * (a) ^ 3 + (b) ^ 2 * (a) ^ 2 + b * (a) ^ 2 + b * a + 1) * v 1 + (-b * a - 1) * v 4 + ((b) ^ 2 * (a) ^ 3 + (b) ^ 2 * (a) ^ 2 + b * (a) ^ 2 + b * a + 1) * v 5 + (-(b) ^ 2 * (a) ^ 4 - 3 * (b) ^ 2 * (a) ^ 3 - 2 * (b) ^ 2 * (a) ^ 2 - 2 * b * (a) ^ 3 - 6 * b * (a) ^ 2 - 3 * b * a - (a) ^ 2 - 3 * a - 2) * v 6 + (-b * a - 1) * v 7 + ((a + 1) * (b * a + 1)) * v 8 + ((b + 1) * (b * a + 1)) * v 12 + ((a + 1) * (b * a + 1)) * v 13 = 0 := by
    linear_combination (1) * r6 - (-a * (b * a + b + 1)) * r0
  have r19 : -v 0 + v 1 + v 2 + -v 4 + v 5 + -v 7 + (-b * a - 1) * v 10 + (b * a) * v 11 + v 12 + (b * a + 1) * v 13 = 0 := by
    linear_combination (1) * r7 - (1) * r0
  have r20 : (2) * v 0 + (b * a - 1) * v 1 + -v 2 + v 4 + (b * a - 1) * v 5 + (-b * (a) ^ 2 - 2 * b * a - a - 1) * v 6 + v 7 + (-b * (b * a + a + 1)) * v 11 + -v 12 = 0 := by
    linear_combination (1) * r9 - (-1) * r0
  have r21 : (-b * a) * v 0 + (b * a) * v 1 + (b * a) * v 2 + (-b * a) * v 4 + -v 5 + (-b * a) * v 7 + (-b * a) * v 11 + (b * a) * v 12 = 0 := by
    linear_combination (-1) * r16 - (b * a + 1) * r14
  have r22 : (b * a + 2) * v 0 + -v 1 + (-(a + 1) * (b * a + 1)) * v 2 + (b * a + 1) * v 4 + (-b * (a) ^ 2 - b * a - a - 2) * v 5 + (b * (a) ^ 2 + a + 1) * v 6 + (b * a + 1) * v 7 + ((a + 1) * (b * a + 1)) * v 10 + (-(b + 1) * (b * a + 1)) * v 12 + (-(a + 1) * (b * a + 1)) * v 13 = 0 := by
    linear_combination (-1) * r18 - ((a + 1) * (b * a + 1)) * r14
  have r23 : (-a - 1) * v 0 + (-b * a * (a + 1)) * v 1 + (a + 1) * v 2 + (-b * (a) ^ 2 - b * a + a + 2) * v 5 + (a * (a + 1) * (b * a + 2 * b + 1)) * v 6 + -v 7 + (-a - 1) * v 10 = 0 := by
    linear_combination (-1) * r13 - (-a - 1) * r14
  have r24 : (-b * a) * v 1 + (b * a + 1) * v 4 + (a * (b * a + b + 1)) * v 6 + v 9 + v 10 + -v 12 + -v 13 = 0 := by
    linear_combination (-1) * r3 - (-1) * r17
  have r25 : (-b * a) * v 1 + (b * a + 1) * v 5 + (-b * a) * v 10 + (b * a) * v 11 + (b * a) * v 13 = 0 := by
    linear_combination (-1) * r21 - (b * a) * r17
  have r26 : (b * (a) ^ 2 + a - 1) * v 0 + v 1 + (a * (b * a + 1)) * v 4 + v 5 + (-b * (a) ^ 2 - a - 1) * v 6 + (a * (b * a + 1)) * v 7 + ((b - a) * (b * a + 1)) * v 12 = 0 := by
    linear_combination (-1) * r22 - (-(a + 1) * (b * a + 1)) * r17
  have r27 : -v 1 + (b * a) * v 10 + (-b * a) * v 11 + (-b * a) * v 13 = 0 := by
    linear_combination (-1) * r19 - (1) * r17
  have r28 : -v 0 + (-b * a + 1) * v 1 + (-b * a) * v 5 + (b * (a) ^ 2 + 2 * b * a + a + 1) * v 6 + v 10 + (b * (b * a + a + 1)) * v 11 + -v 13 = 0 := by
    linear_combination (-1) * r20 - (-1) * r17
  have r29 : v 1 + (-b * a - 1) * v 5 + (a * (b * a + b + 1)) * v 6 + (b * a + 1) * v 7 + v 9 + v 10 + -v 12 + -v 13 = 0 := by
    linear_combination (-1) * r10 - (-1) * r17
  have r30 : -v 0 + (-b * a - 1) * v 4 + v 5 + (-b * a - 1) * v 7 + (b * (b * a + a + 1)) * v 9 + -v 10 + v 12 + v 13 = 0 := by
    linear_combination (-1) * r11 - (1) * r17
  have r31 : (b * a * (a + 1)) * v 1 + (-a - 1) * v 4 + (b * (a) ^ 2 + b * a - 1) * v 5 + (-a * (a + 1) * (b * a + 2 * b + 1)) * v 6 + (-a) * v 7 + (a + 1) * v 12 + (a + 1) * v 13 = 0 := by
    linear_combination (-1) * r23 - (a + 1) * r17
  have r32 : (b * (a) ^ 2 - 1) * v 1 + (-a) * v 4 + (b * (a) ^ 2 - 1) * v 5 + (-(b) ^ 2 * (a) ^ 2 - b * (a) ^ 3 - 2 * b * (a) ^ 2 - b * a + b - (a) ^ 2 + a + 2) * v 6 + (-a) * v 7 + (-b + a) * v 12 = 0 := by
    apply cancel_nonzero nonzero0
    linear_combination (-1) * r26 - (b * (a) ^ 2 + a - 1) * r12
  have r33 : -v 1 + (b * (b * a + 1)) * v 6 + -v 10 + (-b * (b * a + a + 1)) * v 11 + v 13 = 0 := by
    linear_combination (-1) * r28 - (-1) * r12
  have r34 : (-b * a) * v 1 + (b * a + 1) * v 4 + (-b * a - 1) * v 5 + ((b) ^ 2 * a + b * (a) ^ 2 + 2 * b * a + b + a + 1) * v 6 + (b * a + 1) * v 7 + (-b * (b * a + a + 1)) * v 9 + v 10 + -v 12 + -v 13 = 0 := by
    linear_combination (-1) * r30 - (-1) * r12
  have r35 : (-b * a) * v 1 + (b * a + 1) * v 4 + (b * a + 1) * v 6 + v 10 + -v 11 + -v 13 = 0 := by
    linear_combination (-1) * r15 - (-1) * r24
  have r36 : (-(b) ^ 2 * a + 1) * v 1 + (b * (b * a - (a) ^ 2 + 1)) * v 4 + (-b * (a) ^ 2 + 1) * v 5 + (2 * (b) ^ 2 * (a) ^ 2 + (b) ^ 2 * a + b * (a) ^ 2 + 2 * b * a - b - a - 2) * v 6 + (a) * v 7 + (b - a) * v 9 + (b - a) * v 10 + (-b + a) * v 13 = 0 := by
    linear_combination (-1) * r32 - (-b + a) * r24
  have r37 : -v 1 + v 4 + v 5 + -v 7 = 0 := by
    apply cancel_nonzero nonzero0
    linear_combination (-1) * r29 - (-1) * r24
  have r38 : v 5 + (-b - 1) * v 6 + -v 7 + (b + 1) * v 9 = 0 := by
    apply cancel_nonzero nonzero0
    linear_combination (-1) * r34 - (-1) * r24
  have r39 : (-b * a * (a + 1)) * v 4 + (-b * (a) ^ 2 - b * a + 1) * v 5 + (b * a * (a + 1)) * v 6 + (a) * v 7 + (-a - 1) * v 9 + (-a - 1) * v 10 = 0 := by
    linear_combination (-1) * r31 - (a + 1) * r24
  have r40 : (-b * a) * v 1 + (b * a) * v 4 + v 5 + (b * a) * v 6 = 0 := by
    apply cancel_nonzero nonzero0
    linear_combination (1) * r25 - (-b * a) * r35
  have r41 : (-b * (a) ^ 2 + 1) * v 1 + (a) * v 4 + (-b * (a) ^ 2 + 1) * v 5 + (2 * ((b) ^ 2 * (a) ^ 2 + b * (a) ^ 2 + b * a - b - 1)) * v 6 + (a) * v 7 + (b - a) * v 9 + (b - a) * v 11 = 0 := by
    linear_combination (1) * r36 - (b - a) * r35
  have r42 : (b * a - 1) * v 1 + (-b * a) * v 4 + (-b * a) * v 6 = 0 := by
    apply cancel_nonzero nonzero0
    linear_combination (1) * r27 - (b * a) * r35
  have r43 : -v 1 + v 4 + (b + 1) * v 6 + (-b - 1) * v 11 = 0 := by
    apply cancel_nonzero nonzero0
    linear_combination (1) * r33 - (-1) * r35
  have r44 : (-b * a * (a + 1)) * v 1 + (a + 1) * v 4 + (-b * (a) ^ 2 - b * a + 1) * v 5 + ((a + 1) * (2 * b * a + 1)) * v 6 + (a) * v 7 + (-a - 1) * v 9 + (-a - 1) * v 11 + (-a - 1) * v 13 = 0 := by
    linear_combination (1) * r39 - (-a - 1) * r35
  have r45 : (b * (a) ^ 2 + b * a - 1) * v 1 + (-a) * v 4 + (b * (a) ^ 2 + b * a - 1) * v 5 + (-2 * b * a * (a + 1)) * v 6 + (-a) * v 7 + (a + 1) * v 9 + (a + 1) * v 11 = 0 := by
    linear_combination (-1) * r44 - (-1) * r8
  have r46 : (-b * a + 1) * v 5 + (b * a) * v 6 + (b * a) * v 7 = 0 := by
    linear_combination (1) * r40 - (b * a) * r37
  have r47 : (-b * (a) ^ 2 + a + 1) * v 1 + (-b * (a) ^ 2 - a + 1) * v 5 + (2 * ((b) ^ 2 * (a) ^ 2 + b * (a) ^ 2 + b * a - b - 1)) * v 6 + (2 * a) * v 7 + (b - a) * v 9 + (b - a) * v 11 = 0 := by
    linear_combination (1) * r41 - (a) * r37
  have r48 : -v 1 + (b * a) * v 5 + (-b * a) * v 6 + (-b * a) * v 7 = 0 := by
    linear_combination (1) * r42 - (-b * a) * r37
  have r49 : -v 5 + (b + 1) * v 6 + v 7 + (-b - 1) * v 11 = 0 := by
    linear_combination (1) * r43 - (1) * r37
  have r50 : ((a + 1) * (b * a - 1)) * v 1 + (b * (a) ^ 2 + b * a + a - 1) * v 5 + (-2 * b * a * (a + 1)) * v 6 + (-2 * a) * v 7 + (a + 1) * v 9 + (a + 1) * v 11 = 0 := by
    linear_combination (1) * r45 - (-a) * r37
  have r51 : v 5 + (-(b) ^ 2 * a) * v 6 + (b * a * (b + 1)) * v 11 = 0 := by
    linear_combination (1) * r46 - (b * a) * r49
  have r52 : (-b * (a) ^ 2 + a + 1) * v 1 + (-b * (a) ^ 2 + a + 1) * v 5 + (2 * ((b) ^ 2 * (a) ^ 2 + b * (a) ^ 2 - b - a - 1)) * v 6 + (b - a) * v 9 + (2 * b * a + b + a) * v 11 = 0 := by
    linear_combination (1) * r47 - (2 * a) * r49
  have r53 : -v 1 + ((b) ^ 2 * a) * v 6 + (-b * a * (b + 1)) * v 11 = 0 := by
    linear_combination (1) * r48 - (-b * a) * r49
  have r54 : v 9 + -v 11 = 0 := by
    apply cancel_nonzero nonzero1
    linear_combination (1) * r38 - (-1) * r49
  have r55 : ((a + 1) * (b * a - 1)) * v 1 + ((a + 1) * (b * a - 1)) * v 5 + (-2 * a * (b * a - 1)) * v 6 + (a + 1) * v 9 + (-2 * b * a - a + 1) * v 11 = 0 := by
    linear_combination (1) * r50 - (-2 * a) * r49
  have r56 : (-b * (a) ^ 2 + a + 1) * v 1 + (-b * (a) ^ 2 + a + 1) * v 5 + (2 * ((b) ^ 2 * (a) ^ 2 + b * (a) ^ 2 - b - a - 1)) * v 6 + (2 * b * (a + 1)) * v 11 = 0 := by
    linear_combination (1) * r52 - (b - a) * r54
  have r57 : (a + 1) * v 1 + (a + 1) * v 5 + (-2 * a) * v 6 + (-2) * v 11 = 0 := by
    apply cancel_nonzero nonzero2
    linear_combination (1) * r55 - (a + 1) * r54
  have r58 : ((b) ^ 2 * (a) ^ 3 + (b) ^ 2 * (a) ^ 2 + b * (a) ^ 2 - b * a - b - a - 1) * v 6 + (2 * b * a + b + a + 1) * v 11 = 0 := by
    apply cancel_nonzero nonzero3
    linear_combination (a + 1) * r56 - (-b * (a) ^ 2 + a + 1) * r57
  have r59 : (a + 1) * v 5 + (a * ((b) ^ 2 * a + (b) ^ 2 - 2)) * v 6 + (-(b) ^ 2 * (a) ^ 2 - (b) ^ 2 * a - b * (a) ^ 2 - b * a - 2) * v 11 = 0 := by
    linear_combination (a + 1) * r53 - (-1) * r57
  have r60 : (a * ((b) ^ 2 * a + (b) ^ 2 - 1)) * v 6 + (-(b) ^ 2 * (a) ^ 2 - (b) ^ 2 * a - b * (a) ^ 2 - b * a - 1) * v 11 = 0 := by
    apply cancel_nonzero nonzero3
    linear_combination (1) * r59 - (a + 1) * r51
  have zero6 : v 6 = 0 := by
    apply cancel_nonzero nonzero4
    linear_combination (-(b) ^ 2 * (a) ^ 2 - (b) ^ 2 * a - b * (a) ^ 2 - b * a - 1) * r58 - (2 * b * a + b + a + 1) * r60
  have zero11 : v 11 = 0 := by
    apply cancel_nonzero nonzero4
    linear_combination (-a * ((b) ^ 2 * a + (b) ^ 2 - 1)) * r58 - (-(b) ^ 2 * (a) ^ 3 - (b) ^ 2 * (a) ^ 2 - b * (a) ^ 2 + b * a + b + a + 1) * r60
  have zero5 : v 5 = 0 := by
    simp [zero6, zero11] at r51
    exact r51
  have zero1 : v 1 = 0 := by
    simp [zero5, zero6, zero11] at r57
    exact r57.resolve_left nonzero6
  have zero9 : v 9 = 0 := by
    simp [zero11] at r54
    exact r54
  have zero7 : v 7 = 0 := by
    simp [zero5, zero6, zero11] at r49
    exact r49
  have zero4 : v 4 = 0 := by
    simp [zero1, zero5, zero7] at r37
    exact r37
  have zero13 : v 13 = 0 := by
    simp [zero1, zero4, zero6] at r8
    exact r8.resolve_left nonzero5
  have zero10 : v 10 = 0 := by
    simp [zero1, zero4, zero6, zero11, zero13] at r35
    exact r35
  have zero12 : v 12 = 0 := by
    simp [zero1, zero4, zero6, zero9, zero10, zero13] at r24
    exact r24
  have zero0 : v 0 = 0 := by
    simp [zero1, zero5, zero6] at r12
    exact r12
  have zero2 : v 2 = 0 := by
    simp [zero0, zero4, zero5, zero7, zero10, zero12, zero13] at r17
    exact r17
  have zero8 : v 8 = 0 := by
    simp [zero0, zero1, zero2, zero5, zero6, zero10] at r14
    exact r14
  have zero3 : v 3 = 0 := by
    simp [zero0, zero1, zero2, zero4, zero5, zero6, zero7, zero10, zero12] at r0
    exact r0
  funext i
  fin_cases i <;> assumption


/-- If the normalized eleven-contact gap is realized by complex spectral data,
the two pair coefficients multiply to one. -/
theorem normalized_face_rigidity (c : Fin 4 → ℂ) (α β : ℂ) (t a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : realScores c α β = faceShape t 1 a b) :
    a*b = 1 := by
  obtain ⟨hc, hs⟩ := real_score_constraints c α β
  rw [hf] at hc hs
  have ht : t * (a*b+1) + 1 = 0 := by linarith only [hc, face_cubic t a b]
  by_contra hab
  obtain ⟨v, hvn, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff.mpr hs)
  exact hvn (face_kernel t a b ha hb ht hab v hv)

end OMA.MDO4.SpectralFace
