import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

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

namespace OMA.MDO4

open scoped BigOperators ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def weight (U : unitary (Matrix n n ℂ)) (σ : Equiv.Perm n) : ℝ :=
  (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ r, U.val r (σ r)) * (star U.val).det).re

end OMA.MDO4

namespace OMA.MDO4

open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def blockMass (w : Equiv.Perm n → ℝ) (I J : Finset n) : ℝ :=
  ∑ σ : Equiv.Perm n, if I.image σ = J then w σ else 0

end OMA.MDO4

namespace OMA.MDO4.SpectralOrbit

open scoped BigOperators Matrix Quaternion

abbrev Perm := Equiv.Perm (Fin 4)

abbrev Unitary4 := unitary (Matrix (Fin 4) (Fin 4) ℂ)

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

end OMA.MDO4.BudgetSymmetry

namespace OMA.MDO4.SpectralMatching

open scoped BigOperators Matrix

open Matrix

set_option maxRecDepth 8000 in
def basisIndex : Fin 14 → Fin 24 := ![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 16, 18]

set_option maxRecDepth 8000 in
def hessian {K : Type*} [CommRing K] (x : Fin 14 → K) : Matrix (Fin 14) (Fin 14) K :=
  !![-2 * x 6, x 5 + x 6, 2 * x 6, -x 6, -x 6, x 1 + x 6, -2 * x 0 + x 1 - x 10 + x 12 + x 13 + 2 * x 2 - x 3 - x 4 + x 5 - 2 * x 6 - x 7 + x 8, -x 6, -x 13 + x 6, 0, -x 6, 0, x 6, x 6 - x 8;
    x 5 + x 6, -2 * x 5, -x 5 - x 6, x 5, x 5, x 0 - 2 * x 1 + x 10 - x 12 - x 13 - x 2 + x 3 + x 4 - 2 * x 5 + x 6 + x 7 - x 8, x 0 - x 2 + x 5, -x 10 + x 13 + x 5, x 10 - x 5, 0, x 5 - x 7 + x 8, 0, -x 5, -x 5 + x 7;
    2 * x 6, -x 5 - x 6, -2 * x 6, x 6, x 6, -x 1 - x 6, 2 * x 0 - x 1 + x 10 - x 13 - 2 * x 2 + x 3 + x 4 - x 5 + 2 * x 6 + x 7 - x 8, x 6, x 13 - x 6, -x 11, x 6, -x 9, 0, -x 6 + x 8;
    -x 6, x 5, x 6, 0, -x 5, x 1 + x 13 - x 4, -x 0 - x 10 + x 2, -x 13, 0, x 10, -x 6 + x 9, 0, 0, x 5 - x 7;
    -x 6, x 5, x 6, -x 5, 0, x 1 - x 3 + x 8, -x 0 + x 2 - x 7, x 11 - x 6, -x 10 + x 5, 0, -x 8, x 7, 0, 0;
    x 1 + x 6, x 0 - 2 * x 1 + x 10 - x 12 - x 13 - x 2 + x 3 + x 4 - 2 * x 5 + x 6 + x 7 - x 8, -x 1 - x 6, x 1 + x 13 - x 4, x 1 - x 3 + x 8, -2 * x 1, x 0 + x 1 - x 2, x 1, -x 1 + x 4, 0, x 1, 0, -x 1, -x 1 + x 3;
    -2 * x 0 + x 1 - x 10 + x 12 + x 13 + 2 * x 2 - x 3 - x 4 + x 5 - 2 * x 6 - x 7 + x 8, x 0 - x 2 + x 5, 2 * x 0 - x 1 + x 10 - x 13 - 2 * x 2 + x 3 + x 4 - x 5 + 2 * x 6 + x 7 - x 8, -x 0 - x 10 + x 2, -x 0 + x 2 - x 7, x 0 + x 1 - x 2, -2 * x 0 + 2 * x 2, -x 0 + x 2 - x 4, x 0 - x 2, 0, -x 0 + x 2 - x 3, 0, x 0, x 0 - x 2;
    -x 6, -x 10 + x 13 + x 5, x 6, -x 13, x 11 - x 6, x 1, -x 0 + x 2 - x 4, 0, 0, 0, -x 1, x 4, 0, x 1 - x 3;
    -x 13 + x 6, x 10 - x 5, x 13 - x 6, 0, -x 10 + x 5, -x 1 + x 4, x 0 - x 2, 0, 0, 0, x 1 - x 4, 0, 0, -x 0 + x 2;
    0, 0, -x 11, x 10, 0, 0, 0, 0, 0, 0, x 3, -x 2, 0, 0;
    -x 6, x 5 - x 7 + x 8, x 6, -x 6 + x 9, -x 8, x 1, -x 0 + x 2 - x 3, -x 1, x 1 - x 4, x 3, 0, 0, 0, 0;
    0, 0, -x 9, 0, x 7, 0, 0, x 4, 0, -x 2, 0, 0, 0, 0;
    x 6, -x 5, 0, 0, 0, -x 1, x 0, 0, 0, 0, 0, 0, 0, 0;
    x 6 - x 8, -x 5 + x 7, -x 6 + x 8, x 5 - x 7, 0, -x 1 + x 3, x 0 - x 2, x 1 - x 3, -x 0 + x 2, 0, 0, 0, 0, 0]

set_option maxRecDepth 8000 in
theorem sum14 {K : Type*} [AddCommMonoid K] (v : Fin 14 → K) :
    ∑ i, v i = v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9 + v 10 + v 11 + v 12 + v 13 := by
  simp [Fin.sum_univ_succ, add_assoc]

end OMA.MDO4.SpectralMatching

namespace OMA.MDO4.SpectralCubic

open scoped BigOperators Matrix Topology

open Matrix SpectralMatching

open RelaxedOrders (permutation)

set_option maxRecDepth 8000 in
def products {K : Type*} [CommRing K] (A : Matrix (Fin 4) (Fin 4) K) : Fin 24 → K :=
  fun p => ∏ i, A i (permutation p i)

set_option maxRecDepth 8000 in
def coordinates {K : Type*} [CommRing K] (A : Matrix (Fin 4) (Fin 4) K) : Fin 14 → K :=
  fun i => products A (basisIndex i)

set_option maxRecDepth 8000 in
private def otherIndices (i : Fin 4) : Fin 3 → Fin 4 :=
  (![![1,2,3], ![0,2,3], ![0,1,3], ![0,1,2]] : Fin 4 → Fin 3 → Fin 4) i

set_option maxRecDepth 8000 in
def minor3 {K : Type*} [CommRing K] (A : Matrix (Fin 4) (Fin 4) K) (i j : Fin 4) : K :=
  (A.submatrix (otherIndices i) (otherIndices j)).det

set_option maxRecDepth 8000 in
private theorem minor3_expand {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) (i j : Fin 4) :
    minor3 A i j =
      let z r s := A (otherIndices i r) (otherIndices j s)
      z 0 0 * z 1 1 * z 2 2 - z 0 0 * z 1 2 * z 2 1
      - z 0 1 * z 1 0 * z 2 2 + z 0 1 * z 1 2 * z 2 0
      + z 0 2 * z 1 0 * z 2 1 - z 0 2 * z 1 1 * z 2 0 :=
  Matrix.det_fin_three (A.submatrix (otherIndices i) (otherIndices j))

set_option maxRecDepth 8000 in
private def minorQuadrics {K : Type*} [CommRing K] (A : Matrix (Fin 4) (Fin 4) K) : Fin 14 → K :=
  let m := minor3 A
  ![A 0 1 * A 1 0 * A 2 3 * A 3 2 *
      (-A 0 0 * m 0 0 + A 1 0 * m 1 0 + A 1 2 * m 1 2 + A 3 1 * m 3 1),
    A 0 1 * A 1 0 * A 3 3 *
      (A 0 2 * A 2 1 * m 0 1 - A 0 2 * A 2 2 * m 0 2 - A 2 2 * A 2 3 * m 2 3 -
        A 2 1 * A 3 2 * m 3 1 + A 2 2 * A 3 3 * m 3 3),
    A 0 1 * A 1 0 * A 2 3 * A 3 2 *
      (A 0 0 * m 0 0 - A 0 1 * m 0 1 - A 1 3 * m 1 3 - A 2 1 * m 2 1),
    A 0 1 * A 1 0 * A 2 1 * A 3 2 * A 3 3 * m 3 1,
    A 0 1 * A 1 0 * A 1 2 * A 2 3 * A 3 3 * m 1 3,
    A 0 0 * A 2 3 * A 3 2 *
      (-A 1 1 * A 1 2 * m 1 2 - A 1 1 * A 2 0 * m 2 0 + A 1 2 * A 2 1 * m 2 2 -
        A 1 1 * A 3 2 * m 3 2 + A 1 1 * A 3 3 * m 3 3),
    A 0 0 * A 3 3 *
      (-A 0 2 * A 1 1 * A 2 1 * m 0 1 + A 0 2 * A 1 1 * A 2 2 * m 0 2 +
        (A 1 1 * A 2 2 - A 1 2 * A 2 1) * A 2 3 * m 2 3 + A 1 1 * A 2 1 * A 3 2 * m 3 1 -
        A 1 2 * A 2 1 * A 3 2 * m 3 2 - (A 1 1 * A 2 2 - A 1 2 * A 2 1) * A 3 3 * m 3 3),
    A 0 0 * A 1 0 * A 2 1 * A 2 3 * A 3 2 * m 2 0,
    -(A 0 0 * A 1 0 * A 2 1 * A 3 2 * A 3 3 * m 3 0),
    0,
    A 0 0 * A 0 1 * A 1 2 * A 2 3 * A 3 2 * m 0 2,
    0,
    0,
    -(A 0 0 * A 0 1 * A 1 2 * A 2 3 * A 3 3 * m 0 3)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8500000 in
private theorem hessian_coordinates_formula {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) (i : Fin 14) :
    (hessian (coordinates A) *ᵥ coordinates A) i = 2 * minorQuadrics A i := by
  fin_cases i <;>
    simp [hessian, coordinates, products, permutation, basisIndex, Matrix.mulVec, dotProduct,
      sum14, Fin.prod_univ_four, minorQuadrics, minor3_expand, otherIndices] <;> ring

set_option maxRecDepth 8000 in
theorem hessian_coordinates_of_minors {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) (hm : ∀ i j, minor3 A i j = 0) :
    hessian (coordinates A) *ᵥ coordinates A = 0 := by
  funext i
  rw [hessian_coordinates_formula]
  fin_cases i <;> simp [minorQuadrics, hm]

set_option maxRecDepth 8000 in
theorem minors_eq_zero_of_rank_le_two {K : Type*} [Field K]
    (A : Matrix (Fin 4) (Fin 4) K) (hr : A.rank ≤ 2) : ∀ i j, minor3 A i j = 0 := by
  intro i j
  by_contra h
  have hl := Matrix.rank_of_det_ne_zero h
  have hu := (Matrix.rank_submatrix_le A (otherIndices i) (otherIndices j)).trans hr
  rw [hl] at hu
  norm_num at hu

set_option maxRecDepth 8000 in
theorem hessian_coordinates_of_rank_le_two {K : Type*} [Field K]
    (A : Matrix (Fin 4) (Fin 4) K) (hr : A.rank ≤ 2) :
    hessian (coordinates A) *ᵥ coordinates A = 0 :=
  hessian_coordinates_of_minors A (minors_eq_zero_of_rank_le_two A hr)

set_option maxRecDepth 8000 in
def ones {K : Type*} [One K] : Fin 14 → K := fun _ => 1

set_option maxRecDepth 8000 in
def polar {K : Type*} [CommRing K] (u v w : Fin 14 → K) : K :=
  u ⬝ᵥ (hessian v *ᵥ w)

set_option maxRecDepth 8000 in
def cubic {K : Type*} [CommRing K] (x : Fin 14 → K) : K := polar x x x

set_option maxRecDepth 8000 in
def quadratic {K : Type*} [CommRing K] (x : Fin 14 → K) : K := polar x ones x

set_option maxRecDepth 8000 in
theorem hessian_transpose {K : Type*} [CommRing K] (x : Fin 14 → K) :
    (hessian x).transpose = hessian x := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxRecDepth 8000 in
theorem hessian_mulVec_swap {K : Type*} [CommRing K] (x y : Fin 14 → K) :
    hessian x *ᵥ y = hessian y *ᵥ x := by
  ext i
  fin_cases i <;> simp [hessian, mulVec, dotProduct, sum14] <;> ring

set_option maxRecDepth 8000 in
theorem hessian_add {K : Type*} [CommRing K] (x y : Fin 14 → K) :
    hessian (x + y) = hessian x + hessian y := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [hessian_mulVec_swap (x+y), mulVec_add, ← hessian_mulVec_swap x,
    ← hessian_mulVec_swap y, add_mulVec]

set_option maxRecDepth 8000 in
theorem hessian_smul {K : Type*} [CommRing K] (r : K) (x : Fin 14 → K) :
    hessian (r • x) = r • hessian x := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [hessian_mulVec_swap (r • x), mulVec_smul, ← hessian_mulVec_swap x, smul_mulVec]

set_option maxRecDepth 8000 in
theorem hessian_zero {K : Type*} [CommRing K] : hessian (0 : Fin 14 → K) = 0 := by
  simpa using hessian_smul (0 : K) (0 : Fin 14 → K)

set_option maxRecDepth 8000 in
theorem polar_exchange_outer {K : Type*} [CommRing K] (u v w : Fin 14 → K) :
    polar u v w = polar w v u := by
  unfold polar
  rw [dotProduct_mulVec, ← mulVec_transpose, hessian_transpose, dotProduct_comm]

set_option maxRecDepth 8000 in
theorem polar_exchange_last {K : Type*} [CommRing K] (u v w : Fin 14 → K) :
    polar u v w = polar u w v := by
  unfold polar
  rw [hessian_mulVec_swap v w]

set_option maxRecDepth 8000 in
theorem cubic_add_smul {K : Type*} [CommRing K] (x d : Fin 14 → K) (t : K) :
    cubic (x + t • d) = cubic x + 3*t*polar x d x + 3*t^2*polar d x d + t^3*cubic d := by
  have h₁ := polar_exchange_last x x d
  have h₂ : polar d x x = polar x d x := (polar_exchange_outer d x x).trans h₁
  have h₃ := polar_exchange_last d d x
  have h₄ : polar x d d = polar d x d := (polar_exchange_outer x d d).trans h₃
  unfold cubic at *
  simp only [polar, hessian_add, hessian_smul, add_mulVec, mulVec_add, smul_mulVec,
    mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul] at h₁ h₂ h₃ h₄ ⊢
  rw [h₁, h₂, h₃, h₄]
  ring

set_option maxRecDepth 8000 in
theorem hessian_ones_mulVec_ones {K : Type*} [CommRing K] :
    hessian (ones : Fin 14 → K) *ᵥ ones = 0 := by
  ext i
  fin_cases i <;> simp [hessian, ones, mulVec, dotProduct, sum14] <;> ring

set_option maxRecDepth 8000 in
theorem cubic_negShift {K : Type*} [CommRing K] (g : Fin 14 → K) (M : K) :
    cubic (M • ones - g) = 3*M*quadratic g - cubic g := by
  have hn : hessian (-g) = -hessian g := by
    simpa only [neg_one_smul] using hessian_smul (-1 : K) g
  have hc : cubic (-g) = -cubic g := by simp [cubic, polar, hn, neg_mulVec_neg]
  have hk : polar (-g) ones (-g) = quadratic g := by
    simp only [quadratic, polar, mulVec_neg, neg_dotProduct_neg]
  have hcoeff : polar ones (-g) ones = 0 := by
    rw [polar_exchange_last, polar_exchange_outer]
    simp [polar, hessian_ones_mulVec_ones]
  have hu : cubic (ones : Fin 14 → K) = 0 := by
    simp [cubic, polar, hessian_ones_mulVec_ones]
  rw [sub_eq_add_neg, add_comm, cubic_add_smul, hc, hk, hcoeff, hu]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_imag_quadrics (z : Fin 14 → ℂ) (hz : hessian z *ᵥ z = 0) :
    let x := fun i => (z i).re
    let y := fun i => (z i).im
    hessian x *ᵥ y = 0 ∧ hessian x *ᵥ x = hessian y *ᵥ y := by
  dsimp only
  constructor
  · ext i
    have h := congrArg Complex.im (congrFun hz i)
    fin_cases i <;>
      simp [hessian, mulVec, dotProduct, sum14, Complex.mul_re, Complex.add_re,
        Complex.sub_re, Complex.neg_re, Complex.mul_im, Complex.add_im,
        Complex.sub_im, Complex.neg_im] at h ⊢ <;> linarith only [h]
  · ext i
    have h := congrArg Complex.re (congrFun hz i)
    fin_cases i <;>
      simp [hessian, mulVec, dotProduct, sum14, Complex.mul_re, Complex.add_re,
        Complex.sub_re, Complex.neg_re, Complex.mul_im, Complex.add_im,
        Complex.sub_im, Complex.neg_im] at h ⊢ <;> linarith only [h]

set_option maxRecDepth 8000 in
theorem polar_eq_of_quadrics (x y : Fin 14 → ℝ)
    (h : hessian x *ᵥ x = hessian y *ᵥ y) (u : Fin 14 → ℝ) :
    polar x u x = polar y u y := by
  have hx : polar x u x = polar u x x :=
    (polar_exchange_last x u x).trans (polar_exchange_outer x x u)
  have hy : polar y u y = polar u y y :=
    (polar_exchange_last y u y).trans (polar_exchange_outer y y u)
  rw [hx, hy]
  unfold polar
  rw [h]

set_option maxRecDepth 8000 in
theorem real_constraints_of_rank_le_two (A : Matrix (Fin 4) (Fin 4) ℂ) (hr : A.rank ≤ 2) :
    let x := fun i => (coordinates A i).re
    cubic x = 0 ∧ (hessian x).det = 0 := by
  let x := fun i => (coordinates A i).re
  let y := fun i => (coordinates A i).im
  obtain ⟨hk, hq⟩ : hessian x *ᵥ y = 0 ∧ hessian x *ᵥ x = hessian y *ᵥ y :=
    real_imag_quadrics _ (hessian_coordinates_of_rank_le_two A hr)
  change cubic x = 0 ∧ (hessian x).det = 0
  constructor
  · rw [cubic, polar_eq_of_quadrics x y hq x]
    simp [polar, hk]
  · by_contra hdet
    have hy : y = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hk
    have hx : x = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet (by simpa [hy] using hq)
    simp [hx, hessian_zero] at hdet

end OMA.MDO4.SpectralCubic

namespace OMA.MDO4.BlockGapRelabel

open scoped BigOperators Matrix

open SpectralOrbit (Perm Unitary4)

open RelaxedOrders (permutation)

open BlockGapCoordinates (expectation exceptional ordinary ordinaryCost)

noncomputable def rankTwoGap (A : Mat) (M : ℝ) (p : Fin 24) : ℝ :=
  M - (SpectralCubic.products A p).re

end OMA.MDO4.BlockGapRelabel

namespace OMA.MDO4.SevenContactTarget

open scoped BigOperators

open BlockGapCoordinates (expectation exceptional ordinary ordinaryCost expectation_ordinary)

open BlockGapRelabel (Mat rankTwoGap permutationEquiv relabelUnitary)

open MvPolynomial (aeval)

open SpectralOrbit (Perm Unitary4)

noncomputable def positiveSupport (x : Fin 13 → ℝ) : Finset (Fin 13) := by
  classical
  exact Finset.univ.filter fun i => 0 < x i

end OMA.MDO4.SevenContactTarget

namespace OMA.MDO4.BudgetSymmetry

open scoped Matrix BigOperators

open SpectralOrbit (Perm Unitary4)

open BlockGapRelabel (Mat rankTwoGap relabelPerm relabelUnitary)

open BlockGapCoordinates (expectation exceptional ordinary ordinaryCost expectation_ordinary)

open SevenContactTarget (positiveSupport)

open RelaxedOrders (permutation)

def moveMatrix (q : Perm) (flip : Bool) (A : Mat) : Mat :=
  if flip then (A.submatrix q q)ᵀ else A.submatrix q q

theorem rank_moveMatrix (q : Perm) (flip : Bool) (A : Mat) : (moveMatrix q flip A).rank = A.rank := by
  cases flip <;> simp [moveMatrix, Matrix.rank_transpose]

theorem prod_moveMatrix (q : Perm) (flip : Bool) (A : Mat) (s : Perm) :
    (∏ i, moveMatrix q flip A i (s i)) =
      ∏ i, A i ((q * (if flip then s⁻¹ else s) * q⁻¹) i) := by
  cases flip <;> simp only [moveMatrix, Bool.false_eq_true, if_false, if_true, prod_transpose] <;>
    exact BlockGapRelabel.prod_submatrix A q q _

section Transport

variable {q : Perm} {flip : Bool} {v : Fin 24 ≃ Fin 24} {a : Fin 13 ≃ Fin 13}

private theorem gap_transport (A : Mat) (M : ℝ)
    (hv : ∀ p, permutation (v p) = q * (if flip then (permutation p)⁻¹ else permutation p) * q⁻¹) (p : Fin 24) :
    rankTwoGap (moveMatrix q flip A) M p = rankTwoGap A M (v p) := by
  change M - (∏ i, moveMatrix q flip A i (permutation p i)).re = M - (∏ i, A i (permutation (v p) i)).re
  rw [prod_moveMatrix, hv]

end Transport

def BudgetOn (S : Finset (Fin 13)) : Prop :=
  ∀ (U : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 → 0 < μ → (∀ i, 0 ≤ x i) →
    (∀ p, rankTwoGap A M p = μ * (exceptional p + ∑ i, x i * ordinary i p)) →
    positiveSupport x = S → expectation (weight U) exceptional < 0 →
      -expectation (weight U) exceptional ≤ ∑ i, x i * ordinaryCost (weight U) i

private theorem support_map (x : Fin 13 → ℝ) (a : Fin 13 ≃ Fin 13) :
    (positiveSupport (x ∘ a)).map a.toEmbedding = positiveSupport x := by
  classical
  ext i
  obtain ⟨j, rfl⟩ := a.surjective i
  simp [positiveSupport]

private theorem budgetOn_transport {q : Perm} {flip : Bool} {v : Fin 24 ≃ Fin 24} {a : Fin 13 ≃ Fin 13}
    (hv : ∀ p, permutation (v p) = q * (if flip then (permutation p)⁻¹ else permutation p) * q⁻¹)
    (he : ∀ p, exceptional (v p) = exceptional p)
    (ho : ∀ i p, ordinary (a i) (v p) = ordinary i p) (S : Finset (Fin 13))
    (h : BudgetOn S) : BudgetOn (S.map a.toEmbedding) := by
  intro U A M μ x hA hμ hx hg hS hneg
  let V := moveUnitary q flip U
  let B := moveMatrix q flip A
  let y := x ∘ a
  have hB : B.rank ≤ 2 := by rw [rank_moveMatrix]; exact hA
  have hgy (p : Fin 24) : rankTwoGap B M p = μ*(exceptional p + ∑ i, y i*ordinary i p) := by
    rw [gap_transport A M hv, hg, he]
    rw [← Equiv.sum_comp a (fun i => x i * ordinary i (v p))]
    simp only [ho]
    rfl
  have hyS : positiveSupport y = S :=
    Finset.map_injective a.toEmbedding ((support_map x a).trans hS)
  have heV : expectation (weight V) exceptional = expectation (weight U) exceptional :=
    exceptional_transport U hv he
  have hcost : (∑ i, y i * ordinaryCost (weight V) i) = ∑ i, x i * ordinaryCost (weight U) i := by
    simp only [ordinaryCost_transport U hv ho, V, y, Function.comp_apply]
    exact Equiv.sum_comp a (fun i => x i * ordinaryCost (weight U) i)
  have hb := h V B M μ y hB hμ (fun i => hx (a i)) hgy hyS (heV.symm ▸ hneg)
  rwa [heV, hcost] at hb

open ContactOrbitData (row flip vertex axis permutation_vertex exceptional_vertex ordinary_vertex)

theorem budgetOn_map (r : Fin 24) (S : Finset (Fin 13)) (h : BudgetOn S) :
    BudgetOn (S.map (axis r).toEmbedding) :=
  budgetOn_transport (permutation_vertex r) (exceptional_vertex r) (ordinary_vertex r) S h

private theorem inverse_permutation_vertex (r p : Fin 24) :
    permutation ((vertex r).symm p) =
      (row r)⁻¹ * (if flip r then (permutation p)⁻¹ else permutation p) * ((row r)⁻¹)⁻¹ := by
  have hp := permutation_vertex r ((vertex r).symm p)
  rw [Equiv.apply_symm_apply] at hp
  rw [hp]
  cases flip r <;> simp [mul_inv_rev, mul_assoc]

theorem budgetOn_map_iff (r : Fin 24) (S : Finset (Fin 13)) :
    BudgetOn (S.map (axis r).toEmbedding) ↔ BudgetOn S := by
  refine ⟨fun h => ?_, budgetOn_map r S⟩
  have he (p : Fin 24) : exceptional ((vertex r).symm p) = exceptional p := by
    simpa only [Equiv.apply_symm_apply] using (exceptional_vertex r ((vertex r).symm p)).symm
  have ho (i : Fin 13) (p : Fin 24) :
      ordinary ((axis r).symm i) ((vertex r).symm p) = ordinary i p := by
    simpa only [Equiv.apply_symm_apply] using (ordinary_vertex r ((axis r).symm i) ((vertex r).symm p)).symm
  have hh := budgetOn_transport (inverse_permutation_vertex r) he ho (S.map (axis r).toEmbedding) h
  have hs : (S.map (axis r).toEmbedding).map (axis r).symm.toEmbedding = S := by
    ext i
    simp
  simpa only [hs] using hh

end OMA.MDO4.BudgetSymmetry

namespace OMA.MDO4.CanonicalContactNormalization

open scoped BigOperators Matrix

open BlockGapCoordinates (blockSets blockIndicatorInt exceptional exceptionalInt ordinary ordinaryCost expectation)

open BlockGapRelabel (Mat permutationEquiv rankTwoGap relabelUnitary)

open RelaxedOrders (permutation)

open SpectralOrbit (Perm Unitary4)

def indicator (I J : Finset (Fin 4)) (s : Perm) : ℝ :=
  if I.image s = J then 1 else 0

noncomputable def ray (s : Perm) : ℝ :=
  ((∑ i, indicator {i} {i} s) + indicator {0,1} {0,2} s + indicator {0,1} {1,3} s
    - indicator {0,2} {0,1} s - indicator {0,2} {2,3} s) / 2

def axis (i : Fin 13) := indicator (blockSets i).1 (blockSets i).2

private theorem indicator_at (q : Fin 24) (I J : Finset (Fin 4)) :
    (blockIndicatorInt I J q : ℝ) = indicator I J (permutation q) := by
  unfold blockIndicatorInt indicator
  split <;> norm_num

theorem ordinary_at (i : Fin 13) (q : Fin 24) : ordinary i q = axis i (permutation q) := by
  unfold ordinary axis
  rw [BlockGapCoordinates.ordinaryInt_eq_blockIndicator]
  exact indicator_at q _ _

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

namespace OMA.MDO4.PrincipalPairClosed

open scoped BigOperators Matrix

open BlockGapCoordinates (ordinary exceptional expectation ordinaryCost)

open BlockGapRelabel (Mat rankTwoGap permutationEquiv)

open SpectralOrbit (Perm Unitary4)

open RelaxedOrders (permutation)

open SevenContactTarget (positiveSupport)

open CanonicalContactNormalization (ray axis ordinary_at exceptional_at mean_ray)

open BudgetSymmetry (BudgetOn)

def RawGap (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ) : Prop :=
  ∀ s : Perm, M - (∏ r, A r (s r)).re = μ * (ray s + ∑ i, x i * axis i s)

def Bad (x : Fin 13 → ℝ) : Prop :=
  ∃ (V : Unitary4) (A : Mat) (M μ : ℝ),
    A.rank ≤ 2 ∧ 0 < μ ∧ (∀ i, 0 ≤ x i) ∧ RawGap A M μ x ∧
    (∑ s, ray s * weight V s) < 0 ∧
    (∑ i, x i * ordinaryCost (weight V) i) < -(∑ s, ray s * weight V s)

def RawClosed (T : Finset (Fin 13)) : Prop :=
  ∀ (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 → 0 < μ → (∀ i, 0 ≤ x i) → RawGap A M μ x →
    (∑ s, ray s * weight V s) < 0 → positiveSupport x ⊆ T →
    -(∑ s, ray s * weight V s) ≤ ∑ i, x i * ordinaryCost (weight V) i

theorem rawGap_iff (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ) :
    RawGap A M μ x ↔ ∀ p, rankTwoGap A M p = μ * (exceptional p + ∑ i, x i * ordinary i p) := by
  constructor
  · intro h p
    have hp := h (permutation p)
    change rankTwoGap A M p = μ * (ray (permutation p) + ∑ i, x i * axis i (permutation p)) at hp
    simpa only [← exceptional_at, ← ordinary_at] using hp
  · intro h s
    obtain ⟨p, rfl⟩ := permutationEquiv.surjective s
    have hp := h p
    rw [exceptional_at] at hp
    simp_rw [ordinary_at] at hp
    exact hp

theorem budget_of_rawClosed {S T : Finset (Fin 13)} (h : RawClosed T) (hs : S ⊆ T) : BudgetOn S := by
  intro V A M μ x hA hμ hx hg hS hn
  rw [mean_ray]
  exact h V A M μ x hA hμ hx ((rawGap_iff ..).mpr hg) (mean_ray V ▸ hn) (hS ▸ hs)

end OMA.MDO4.PrincipalPairClosed

namespace OMA.MDO4.ContactOrbitCover

open ContactOrbitData

open scoped BigOperators

private def reverseVal : Fin 13 ↪ ℕ :=
  Fin.revPerm.toEmbedding.trans Fin.valEmbedding

def mask (S : Finset (Fin 13)) : ℕ :=
  ∑ j ∈ S.map reverseVal, 2 ^ j

end OMA.MDO4.ContactOrbitCover

namespace OMA.MDO4.PrincipalSingletonCover

open scoped BigOperators

open BudgetSymmetry (BudgetOn budgetOn_map_iff)

open ContactOrbitCover (mask)

open ContactOrbitData (axis)

def singletonAxes : Finset (Fin 13) := {3,4,5,6}

def singletonCount (S : Finset (Fin 13)) := (S ∩ singletonAxes).card

def countMatches (many : Bool) (n : ℕ) : Prop := if many then 3 ≤ n else n = 2

instance (many : Bool) (n : ℕ) : Decidable (countMatches many n) := by
  unfold countMatches
  infer_instance

private def revIndex : Fin 13 ↪ ℕ := Fin.revPerm.toEmbedding.trans Fin.valEmbedding

private theorem encode_injective : Function.Injective mask := by
  intro S T h
  apply Finset.map_injective revIndex
  apply Finset.geomSum_injective (by decide : 2 ≤ 2)
  exact h

private theorem encode_lt {S : Finset (Fin 13)} (hS : ∀ i ∈ S, 3 ≤ i.val) : mask S < 1024 := by
  have hh : S.map revIndex ⊆ Finset.range 10 := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    have h := hS i hi
    apply Finset.mem_range.mpr
    change (Fin.revPerm i).val < 10
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  calc
    mask S ≤ ∑ i ∈ Finset.range 10, (2:ℕ)^i :=
      Finset.sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => Nat.zero_le _)
    _ < 1024 := by decide +kernel

private theorem encode_card (S : Finset (Fin 13)) : (mask S).bitIndices.length = S.card := by
  have hb : (mask S).bitIndices.toFinset = S.map revIndex :=
    Finset.toFinset_bitIndices_sum_two_pow _
  simpa only [List.toFinset_card_of_nodup (mask S).bitIndices_nodup, Finset.card_map]
    using congrArg Finset.card hb

private def bitSingletonCount (m : ℕ) := (m.bitIndices.toFinset.filter fun j => 6 ≤ j).card

private theorem encode_singletons {S : Finset (Fin 13)} (hS : ∀ i ∈ S, 3 ≤ i.val) :
    bitSingletonCount (mask S) = singletonCount S := by
  have hb : (mask S).bitIndices.toFinset = S.map revIndex :=
    Finset.toFinset_bitIndices_sum_two_pow _
  have hi : ∀ i : Fin 13, 3 ≤ i.val → (6 ≤ revIndex i ↔ i ∈ singletonAxes) := by
    decide +kernel
  unfold bitSingletonCount singletonCount
  rw [hb,Finset.filter_map,Finset.card_map]
  congr 1
  ext i
  simp only [Finset.mem_filter,Function.comp_apply,Finset.mem_inter]
  exact and_congr_right fun hm => hi i (hS i hm)

private theorem test_fold {α : Type} (f : α → ℕ) (xs : List α) (a i : ℕ) :
    (xs.foldl (fun t x => t ||| f x) a).testBit i = true ↔
      a.testBit i = true ∨ ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_lor, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((ha | hx) | ⟨y,hy,hb⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨x,Or.inl rfl,hx⟩
      · exact Or.inr ⟨y,Or.inr hy,hb⟩
    · rintro (ha | ⟨y,(rfl | hy),hb⟩)
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr hb)
      · exact Or.inr ⟨y,hy,hb⟩

private def orbitBits (S : Finset (Fin 13)) : ℕ :=
  (List.finRange 24).foldl (fun a r => a ||| 2^mask (S.map (axis r).toEmbedding)) 0

def coverBits {n : ℕ} (R : Fin n → Finset (Fin 13)) : ℕ :=
  (List.finRange n).foldl (fun a j => a ||| orbitBits (R j)) 0

private def valid (many : Bool) (m : ℕ) : Prop :=
  m.bitIndices.length ≤ 6 ∧ countMatches many (bitSingletonCount m)

instance (many : Bool) (m : ℕ) : Decidable (valid many m) := by
  unfold valid
  infer_instance

def targetBits (many : Bool) : ℕ :=
  (List.range 1024).foldl (fun a j => a ||| if valid many j then 2^j else 0) 0

private theorem test_orbit (S : Finset (Fin 13)) (i : ℕ) :
    (orbitBits S).testBit i = true ↔ ∃ r : Fin 24, mask (S.map (axis r).toEmbedding) = i := by
  rw [orbitBits,test_fold]
  simp only [Nat.zero_testBit,Bool.false_eq_true,false_or,List.mem_finRange,true_and,
    Nat.testBit_two_pow,decide_eq_true_eq]

structure Witness (k : ℕ) where
  face : Finset (Fin 13)
  move : Fin 24
  into : Fin k

theorem budget_of_cover {n k : ℕ} {many : Bool} (w : Fin n → Witness k) (target : Fin k → Finset (Fin 13))
    (h : coverBits (fun j => (w j).face) = targetBits many)
    (hrows : ∀ j, (w j).face.map (axis (w j).move).toEmbedding ⊆ target (w j).into)
    (closed : ∀ j S, S ⊆ target j → BudgetOn S) (S : Finset (Fin 13))
    (hfree : ∀ i ∈ S, 3 ≤ i.val) (hc : countMatches many (singletonCount S))
    (hcard : S.card ≤ 6) : BudgetOn S := by
  have hw : valid many (mask S) := by
    unfold valid
    rw [encode_card,encode_singletons hfree]
    exact ⟨hcard,hc⟩
  have hbit : (targetBits many).testBit (mask S) = true := by
    rw [targetBits,test_fold]
    right
    exact ⟨mask S,List.mem_range.mpr (encode_lt hfree),by simp [hw]⟩
  rw [← h,coverBits,test_fold] at hbit
  simp only [Nat.zero_testBit,Bool.false_eq_true,false_or,test_orbit,List.mem_finRange,true_and] at hbit
  obtain ⟨j,r,hr⟩ := hbit
  rw [← encode_injective hr]
  apply (budgetOn_map_iff r (w j).face).mpr
  apply (budgetOn_map_iff (w j).move (w j).face).mp
  exact closed _ _ (hrows j)

end OMA.MDO4.PrincipalSingletonCover

namespace OMA.MDO4.ContactRectangleIdentity

open scoped Matrix BigOperators

open Matrix

private abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

private abbrev Perm := Equiv.Perm (Fin 4)

def product (A : Mat) (p : Perm) : ℂ := ∏ i, A i (p i)

private theorem equal_edge (u v w z : ℂ) (M : ℝ) (hM : M ≠ 0)
    (hu : u.re = M) (hv : v.re = M) (hw : w.re = M) (hz : z.re = M)
    (h : u*z = v*w) : u = v ∨ u = w := by
  have him := congrArg Complex.im h
  simp only [Complex.mul_im, hu, hv, hw, hz] at him
  have hsum : u.im + z.im = v.im + w.im := by
    apply mul_left_cancel₀ hM
    linear_combination him
  have hre := congrArg Complex.re h
  simp only [Complex.mul_re, hu, hv, hw, hz] at hre
  have hprod : (u.im-v.im)*(u.im-w.im) = 0 := by
    linear_combination u.im*hsum + hre
  rcases mul_eq_zero.mp hprod with hl | hr
  · exact Or.inl (Complex.ext (hu.trans hv.symm) (sub_eq_zero.mp hl))
  · exact Or.inr (Complex.ext (hu.trans hw.symm) (sub_eq_zero.mp hr))

theorem zero_minor_of_rectangle (A : Mat) (M : ℝ) (hM : M ≠ 0)
    (h : ∀ p ∈ ({1, Equiv.swap (0 : Fin 4) 1, Equiv.swap 2 3,
        Equiv.swap 0 1 * Equiv.swap 2 3} : Finset Perm), (product A p).re = M) :
    (A 0 0 ≠ 0 ∧ A 0 0*A 1 1 = A 0 1*A 1 0) ∨
      (A 2 2 ≠ 0 ∧ A 2 2*A 3 3 = A 2 3*A 3 2) := by
  let a := A 0 0*A 1 1
  let b := A 0 1*A 1 0
  let c := A 2 2*A 3 3
  let d := A 2 3*A 3 2
  have h₀ : product A 1 = a*c := by simp [product, a, c, Fin.prod_univ_four]; ring
  have h₁ : product A (Equiv.swap 0 1) = b*c := by
    have hp : (⇑(Equiv.swap (0 : Fin 4) 1) : Fin 4 → Fin 4) = ![1,0,2,3] := by decide +kernel
    simp [product, b, c, Fin.prod_univ_four, hp]; ring
  have h₂ : product A (Equiv.swap 2 3) = a*d := by
    have hp : (⇑(Equiv.swap (2 : Fin 4) 3) : Fin 4 → Fin 4) = ![0,1,3,2] := by decide +kernel
    simp [product, a, d, Fin.prod_univ_four, hp]; ring
  have h₃ : product A (Equiv.swap 0 1 * Equiv.swap 2 3) = b*d := by
    have hp : (⇑(Equiv.swap 0 1 * Equiv.swap 2 3 : Perm) : Fin 4 → Fin 4) = ![1,0,3,2] := by
      decide +kernel
    simp [product, b, d, Fin.prod_univ_four, hp]; ring
  have hu := (congrArg Complex.re h₀).symm.trans (h 1 (by simp))
  have hv := (congrArg Complex.re h₁).symm.trans (h (Equiv.swap 0 1) (by simp))
  have hw := (congrArg Complex.re h₂).symm.trans (h (Equiv.swap 2 3) (by simp))
  have hz := (congrArg Complex.re h₃).symm.trans (h _ (by simp))
  have hi : a*c ≠ 0 := by intro he; rw [he, Complex.zero_re] at hu; exact hM hu.symm
  have ha := (mul_ne_zero_iff.mp hi).1
  have hc := (mul_ne_zero_iff.mp hi).2
  rcases equal_edge _ _ _ _ M hM hu hv hw hz (by ring) with hleft | hright
  · exact Or.inl ⟨(mul_ne_zero_iff.mp ha).1, mul_right_cancel₀ hc hleft⟩
  · exact Or.inr ⟨(mul_ne_zero_iff.mp hc).1, mul_left_cancel₀ ha hright⟩

private theorem product_split (A : Mat) (p : Perm) (i j : Fin 4) (hij : i ≠ j) :
    product A p = A i (p i)*A j (p j)* ∏ k ∈ (Finset.univ.erase i).erase j, A k (p k) := by
  classical
  let f (k : Fin 4) := A k (p k)
  change ∏ k, f k = _
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) f (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) f (a := j) (by simp [hij.symm]), mul_assoc]

private theorem row_swap_of_pair (A : Mat) (i j : Fin 4) (hij : i ≠ j)
    (hm : ∀ a b, A i a*A j b = A i b*A j a) (p : Perm) :
    product A (p * Equiv.swap i j) = product A p := by
  rw [product_split A _ i j hij, product_split A p i j hij]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [← hm (p i) (p j)]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  have hk' := (Finset.mem_erase.mp hk).2
  rw [Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hk').1 (Finset.mem_erase.mp hk).1]

private theorem transpose_product (A : Mat) (p : Perm) : product A.transpose p = product A p⁻¹ := by
  simpa only [product, Matrix.transpose_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] using
    Equiv.prod_comp p (fun j => A j (p⁻¹ j))

theorem symmetries_of_minor (A : Mat) (hA : A.rank ≤ 2) (i j a b : Fin 4)
    (hij : i ≠ j) (hab : a ≠ b) (hp : A i a ≠ 0)
    (hm : A i a*A j b = A i b*A j a) :
      (∀ p : Perm, product A (p*Equiv.swap i j) = product A p) ∨
      (∀ p : Perm, product A (Equiv.swap a b*p) = product A p) := by
  have haux (u v : Fin 4) : (A i a*A j v - A j a*A i v)*(A i a*A u b-A i b*A u a) = 0 := by
    let B := A.submatrix ![i,j,u] ![a,b,v]
    have hd : B.det = 0 := by
      by_contra hn
      have hthree : 3 ≤ B.rank := by simp [Matrix.rank_of_det_ne_zero hn]
      exact (by decide : ¬ (3 ≤ 2)) (hthree.trans ((Matrix.rank_submatrix_le _ _ _).trans hA))
    rw [Matrix.det_fin_three] at hd
    dsimp [B, Matrix.submatrix_apply] at hd
    linear_combination -A i a * hd + (A i a*A u v-A i v*A u a)*hm
  by_cases hh : ∀ v, A i a*A j v = A j a*A i v
  · exact Or.inl fun p => row_swap_of_pair A i j hij (fun x y => by
      apply mul_left_cancel₀ hp
      linear_combination A i x*hh y - A i y*hh x) p
  · push Not at hh
    obtain ⟨v,hv⟩ := hh
    have hc (u : Fin 4) : A i a*A u b = A i b*A u a :=
      sub_eq_zero.mp ((mul_eq_zero.mp (haux u v)).resolve_left (sub_ne_zero.mpr hv))
    right
    intro p
    have he := row_swap_of_pair A.transpose a b hab (fun x y => by
      simp only [Matrix.transpose_apply]
      apply mul_left_cancel₀ hp
      linear_combination A x a*hc y - A y a*hc x) p⁻¹
    rw [transpose_product, transpose_product, _root_.mul_inv_rev, inv_inv,
      Equiv.swap_inv] at he
    exact he

end OMA.MDO4.ContactRectangleIdentity

namespace OMA.MDO4.ContactRectangleBudget

open scoped Matrix BigOperators

open BlockGapCoordinates (exceptional exceptionalInt ordinary ordinaryInt)

open BlockGapRelabel (Mat rankTwoGap relabelPerm)

open ContactRectangleIdentity (product)

open RelaxedOrders (permutation)

open SpectralCubic (coordinates cubic quadratic polar ones)

open SpectralMatching (basisIndex)

open SpectralOrbit (Perm)

def rectangleSupport : Finset (Fin 13) := {2,3,4,5,6,9,10,11,12}

private def corner : Fin 4 → Perm := ![1, Equiv.swap 0 1, Equiv.swap 2 3,
  Equiv.swap 0 1 * Equiv.swap 2 3]

private def contactPoint : Fin 4 → Fin 24 := ![7,13,10,16]

private def rowOrder : Perm := permutation 4

private def colOrder : Perm := permutation 8

private theorem contactPoint_perm :
    ∀ k, permutation (contactPoint k) = relabelPerm rowOrder colOrder (corner k) := by
  decide +kernel

private theorem rectangle_values :
    (∀ k, exceptionalInt (contactPoint k) = 0) ∧
    (∀ i ∈ rectangleSupport, ∀ k, ordinaryInt i (contactPoint k) = 0) := by
  decide +kernel

private def movedIdentity (s : Bool) : Fin 24 := if s then 21 else 2

private theorem movedIdentity_perm : ∀ s : Bool,
    permutation (movedIdentity s) = if s then Equiv.swap 0 3 else Equiv.swap 1 2 := by
  decide +kernel

private theorem movedIdentity_lt :
    (∀ s, exceptionalInt (movedIdentity s) < exceptionalInt 0) ∧
    (∀ s, ∀ i ∈ rectangleSupport, ordinaryInt i (movedIdentity s) ≤ ordinaryInt i 0) := by
  decide +kernel

private def basisGap (m a b c d e f g h i : ℝ) : Fin 14 → ℝ :=
  ![a+b+c+d+e+2*m,b+c+f+m,a+b+e+m,b+f+h+m,b,d+e+g+m,0,e,h,0,e+g+i+m,0,0,i]

private theorem cubic_basisGap (m a b c d e f g h i : ℝ) :
    cubic (basisGap m a b c d e f g h i) =
      6*(m^3+m^2*(b+c+d+e+f+g+h+i)+
        m*(b*(c+d+e+g+i)+c*(d+e+g+h)+d*(e+f+i)+e*(f+h)+f*(g+h+i)+g*(h+i)+h*i)+
        b*c*(d+e+g)+b*d*(e+i)+b*g*i+c*d*e+c*e*h+c*g*h+d*f*(e+i)+e*f*h+f*g*(h+i)+(f+g)*h*i) := by
  simp [basisGap, cubic, polar, SpectralMatching.hessian, Matrix.mulVec, dotProduct, SpectralMatching.sum14]
  ring

private def basisMask : Fin 14 → Finset (Fin 13) :=
  ![{2,3,4,5,6}, {3,4,9}, {2,3,6}, {3,9,11}, {3}, {5,6,10}, ∅, {6}, {11}, ∅,
    {6,10,12}, ∅, ∅, {12}]

private def basisExceptional : Fin 14 → ℤ := ![2,1,1,1,0,1,0,0,0,0,1,0,0,0]

private theorem basis_values :
    (∀ i, exceptionalInt (basisIndex i) = basisExceptional i) ∧
    (∀ i j, j ∈ rectangleSupport → ordinaryInt j (basisIndex i) = if j ∈ basisMask i then 1 else 0) := by
  decide +kernel

private theorem basisGap_eq (m : ℝ) (x : Fin 13 → ℝ) (hzero : ∀ j ∉ rectangleSupport, x j = 0) :
    (fun i => m * (exceptional (basisIndex i) + ∑ j, x j * ordinary j (basisIndex i))) =
      basisGap m (m*x 2) (m*x 3) (m*x 4) (m*x 5) (m*x 6) (m*x 9) (m*x 10) (m*x 11) (m*x 12) := by
  funext i
  have hsum : ∑ j, x j * ordinary j (basisIndex i) = ∑ j ∈ basisMask i, x j := by
    rw [show basisMask i = Finset.univ.filter (fun j => j ∈ basisMask i) by ext j; simp, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j ∈ rectangleSupport
    · rw [ordinary, basis_values.2 i j h]
      split_ifs <;> simp
    · simp [hzero j h]
  rw [hsum, exceptional, basis_values.1]
  fin_cases i <;>
    simp (disch := decide) [basisGap, basisMask, basisExceptional, Finset.sum_insert] <;> ring

private theorem symmetry_at_rectangle (A : Mat) (M : ℝ) (hM : M ≠ 0) (hA : A.rank ≤ 2)
    (hc : ∀ k, rankTwoGap A M (contactPoint k) = 0) :
    ∃ s, rankTwoGap A M (movedIdentity s) = rankTwoGap A M 0 := by
  let B := A.submatrix rowOrder colOrder
  have hr : ∀ p ∈ ({1, Equiv.swap (0 : Fin 4) 1, Equiv.swap 2 3,
      Equiv.swap 0 1 * Equiv.swap 2 3} : Finset Perm), (product B p).re = M := by
    have he : ({1, Equiv.swap (0 : Fin 4) 1, Equiv.swap 2 3,
        Equiv.swap 0 1 * Equiv.swap 2 3} : Finset Perm) = Finset.univ.image corner := by
      decide +kernel
    intro p hp
    rw [he] at hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
    have h := sub_eq_zero.mp (hc k)
    change M = (product A (permutation (contactPoint k))).re at h
    rw [show product B (corner k) = product A (relabelPerm rowOrder colOrder (corner k)) from
      BlockGapRelabel.prod_submatrix _ _ _ _, ← contactPoint_perm]
    exact h.symm
  have hs (s : Bool)
      (he : product A (if s then Equiv.swap 0 3 else Equiv.swap 1 2) = product A 1) :
      rankTwoGap A M (movedIdentity s) = rankTwoGap A M 0 := by
    change M - (product A (permutation (movedIdentity s))).re = M - (product A (permutation 0)).re
    rw [movedIdentity_perm, he, show permutation 0 = 1 by decide +kernel]
  rcases ContactRectangleIdentity.zero_minor_of_rectangle B M hM hr with ⟨h0,h01⟩ | ⟨h2,h23⟩
  · rcases ContactRectangleIdentity.symmetries_of_minor A hA 0 3 1 2 (by decide) (by decide)
      h0 h01 with hrow | hcol
    · exact ⟨true, hs true (by simpa using hrow 1)⟩
    · exact ⟨false, hs false (by simpa using hcol 1)⟩
  · rcases ContactRectangleIdentity.symmetries_of_minor A hA 1 2 0 3 (by decide) (by decide)
      h2 h23 with hrow | hcol
    · exact ⟨false, hs false (by simpa using hrow 1)⟩
    · exact ⟨true, hs true (by simpa using hcol 1)⟩

theorem no_matching_gap (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ p, rankTwoGap A M p = μ * (exceptional p + ∑ i, x i * ordinary i p))
    (hzero : ∀ i ∉ rectangleSupport, x i = 0) : False := by
  have hc (k : Fin 4) : rankTwoGap A M (contactPoint k) = 0 := by
    rw [hg, exceptional, rectangle_values.1 k]
    have hsum : ∑ i, x i * ordinary i (contactPoint k) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ rectangleSupport
      · simp [ordinary, rectangle_values.2 i hi k]
      · rw [hzero i hi, zero_mul]
    simp [hsum]
  let G := rankTwoGap A M ∘ basisIndex
  have hG : 0 < cubic G := by
    have h : G = basisGap μ (μ*x 2) (μ*x 3) (μ*x 4) (μ*x 5) (μ*x 6)
        (μ*x 9) (μ*x 10) (μ*x 11) (μ*x 12) := by
      exact (funext fun i => hg (basisIndex i)).trans (basisGap_eq μ x hzero)
    rw [h, cubic_basisGap]
    have h3 := hx 3
    have h4 := hx 4
    have h5 := hx 5
    have h6 := hx 6
    have h9 := hx 9
    have h10 := hx 10
    have h11 := hx 11
    have h12 := hx 12
    positivity
  have hM : M ≠ 0 := by
    intro hz
    have h := (SpectralCubic.real_constraints_of_rank_le_two A hA).1
    have he : (fun i => (coordinates A i).re) = M • ones - G := by
      funext i
      simp [ones, G, rankTwoGap, coordinates]
    rw [he, SpectralCubic.cubic_negShift, hz] at h
    linarith
  obtain ⟨s, hv⟩ := symmetry_at_rectangle A M hM hA hc
  have he : exceptional (movedIdentity s) < exceptional 0 := by
    change (exceptionalInt (movedIdentity s) : ℝ) < (exceptionalInt 0 : ℝ)
    exact_mod_cast movedIdentity_lt.1 s
  have ho : ∑ i, x i * ordinary i (movedIdentity s) ≤ ∑ i, x i * ordinary i 0 := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ rectangleSupport
    · apply mul_le_mul_of_nonneg_left _ (hx i)
      change (ordinaryInt i (movedIdentity s) : ℝ) ≤ (ordinaryInt i 0 : ℝ)
      exact_mod_cast movedIdentity_lt.2 s i hi
    · simp [hzero i hi]
  have hlt : rankTwoGap A M (movedIdentity s) < rankTwoGap A M 0 := by
    rw [hg, hg]
    exact mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le he ho) hμ
  exact hlt.ne hv

theorem budgetOn {S : Finset (Fin 13)} (hs : S ⊆ rectangleSupport) : BudgetSymmetry.BudgetOn S := by
  intro _ A M μ x hA hμ hx hg hS _
  exfalso
  apply no_matching_gap A M μ x hA hμ hx hg
  intro i hi
  refine le_antisymm (le_of_not_gt fun hp => hi (hs ?_)) (hx i)
  rw [← hS]
  simpa [SevenContactTarget.positiveSupport] using hp

end OMA.MDO4.ContactRectangleBudget

namespace OMA.MDO4.SpectralFiveCycles

open scoped Matrix

open Matrix SpectralCubic SpectralMatching

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private abbrev Vec := Fin 14 → ℝ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
def gapBasis (a b c d e f g : ℝ) : Vec :=
  ![2+f+g,1+c+f,1+a+g,1+a+c+e,0,1+d+g,0,g,e,b,1+a+d+g,a,0,0]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def k₀ (y : Vec) : ℝ := (hessian ones *ᵥ y) 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def k₁ (y : Vec) : ℝ := (hessian ones *ᵥ y) 2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def k₂ (y : Vec) : ℝ := (hessian ones *ᵥ y) 3

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def k₃ (y : Vec) : ℝ := (hessian ones *ᵥ y) 6

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem quadratic_four_coordinates (y : Vec) :
    quadratic y = -2*(k₀ y)^2-2*k₀ y*k₁ y+2*k₀ y*k₃ y+2*k₁ y*k₂ y+2*k₁ y*k₃ y+2*(k₂ y)^2 := by
  simp [quadratic, polar, k₀, k₁, k₂, k₃, hessian, ones, mulVec, dotProduct, sum14]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def rowWeights (e : ℝ) : Vec := ![1+e,0,0,0,0,0,0,-e,-e,0,0,0,1+e,0]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem rowWeights_in_kernel (a b c d e f g : ℝ) :
    hessian (gapBasis a b c d e f g) *ᵥ rowWeights e = 0 := by
  funext i
  fin_cases i <;> simp [gapBasis, rowWeights, hessian, mulVec, dotProduct, sum14] <;> ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem weighted_row (e : ℝ) (y : Vec) :
    polar (rowWeights e) ones y = e*(k₁ y+k₂ y)+(1+e)*k₃ y := by
  simp [polar, k₁, k₂, k₃, rowWeights, hessian, ones, mulVec, dotProduct, sum14]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem summed_row (a b c d e f g : ℝ) (y : Vec) :
    polar ones (gapBasis a b c d e f g) y =
      (a+b-c-d)*k₀ y+(1+a+b)*k₁ y+(2+a+b+c+d+e)*k₂ y-(a+b)*k₃ y := by
  simp [polar, k₀, k₁, k₂, k₃, gapBasis, hessian, ones, mulVec, dotProduct, sum14]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem polar_height_shift (v g y : Vec) (M : ℝ) :
    polar v (M • ones - g) y = M*polar v ones y - polar v g y := by
  simp only [polar]
  have he : hessian (M • ones - g) *ᵥ y =
      M • (hessian ones *ᵥ y) - hessian g *ᵥ y := by
    rw [hessian_mulVec_swap (M • ones - g), mulVec_sub, mulVec_smul,
      hessian_mulVec_swap y ones, hessian_mulVec_swap y g]
  rw [he, dotProduct_sub, dotProduct_smul, smul_eq_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem kernel_linear_constraints (a b c d e f g M : ℝ) (hM : M ≠ 0) (y : Vec)
    (hy : hessian (M • ones - gapBasis a b c d e f g) *ᵥ y = 0) :
    ((a+b)-(c+d))*k₀ y+(1+(a+b))*k₁ y+(2+(a+b)+(c+d)+e)*k₂ y-(a+b)*k₃ y = 0 ∧
      e*(k₁ y+k₂ y)+(1+e)*k₃ y = 0 := by
  have hz v : polar v (M • ones - gapBasis a b c d e f g) y = 0 := by
    simp [polar, hy]
  have h1 := hz ones
  have h2 := hz (rowWeights e)
  have hu : polar ones ones y = 0 := by
    rw [polar_exchange_outer]
    simp [polar, hessian_ones_mulVec_ones]
  have hv : polar (rowWeights e) (gapBasis a b c d e f g) y = 0 := by
    rw [polar_exchange_outer]
    simp [polar, rowWeights_in_kernel]
  rw [polar_height_shift, hu, summed_row] at h1
  rw [polar_height_shift, hv, weighted_row, sub_zero] at h2
  exact ⟨by linear_combination -h1, (mul_eq_zero.mp h2).resolve_left hM⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem quadratic_of_linear_constraints (A B e : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 ≤ e)
    (y : Vec) (h₁ : (A-B)*k₀ y+(1+A)*k₁ y+(2+A+B+e)*k₂ y-A*k₃ y = 0)
    (h₂ : e*(k₁ y+k₂ y)+(1+e)*k₃ y = 0) : quadratic y ≤ 0 := by
  let U := 1+e
  let L := U*(1+A)+A*e
  let T := B-A
  let S := 1+B+e
  let x := k₀ y
  let z := k₂ y
  let W := k₁ y+k₂ y
  let p := -2*L^2 - 2*(U+e)*L*T - 2*e*U*T^2
  let q := 2*L^2 + 2*(U+e)*L*(S+T) + 4*e*U*T*S
  let r := -2*(U+e)*L*S - 2*e*U*S^2
  have hU : 0 < U := by dsimp only [U]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hS : 0 < S := by dsimp only [S]; positivity
  have hr : r < 0 := by
    have hneg : 0 < 2*(U+e)*L*S := by positivity
    have hnonneg : 0 ≤ 2*e*U*S^2 := by positivity
    dsimp only [r]
    linarith
  have hsolve : L*W = U*(T*x-S*z) := by
    dsimp only [U,L,T,S,W,x,z]
    linear_combination (1+e)*h₁ + A*h₂
  have hK : U*quadratic y = -2*U*x^2+2*U*x*z-2*(U+e)*x*W+2*(U+e)*z*W-2*e*W^2 := by
    rw [quadratic_four_coordinates]
    dsimp only [U,x,z,W]
    linear_combination (2*k₀ y+2*k₁ y)*h₂
  have hcert : L^2*quadratic y = p*x^2+q*x*z+r*z^2 := by
    apply mul_left_cancel₀ hU.ne'
    calc
      _ = -2*U*L^2*x^2+2*U*L^2*x*z-2*(U+e)*L*x*(L*W)+
          2*(U+e)*L*z*(L*W)-2*e*(L*W)^2 := by linear_combination L^2*hK
      _ = _ := by rw [hsolve]; dsimp only [p,q,r]; ring
  have hdet : 4*p*r-q^2 = 16*e*U*L^2*(A*B+A*e+A+B*e+B+e+1) := by
    dsimp only [p,q,r,U,L,T,S]
    ring
  have hdet_nonneg : 0 ≤ 4*p*r-q^2 := by rw [hdet]; positivity
  have hsign : 0 ≤ 4*r*(L^2*quadratic y) := by
    rw [hcert]
    have h : 4*r*(p*x^2+q*x*z+r*z^2) = (2*r*z+q*x)^2 + (4*p*r-q^2)*x^2 := by ring
    rw [h]
    positivity
  by_contra! hpos
  have hneg : 4*r*(L^2*quadratic y) < 0 := mul_neg_of_neg_of_pos (by linarith) (by positivity)
  exact not_lt_of_ge hsign hneg

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem kernel_quadratic_nonpos (a b c d e f g M : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hM : M ≠ 0) (y : Vec)
    (hy : hessian (M • ones - gapBasis a b c d e f g) *ᵥ y = 0) : quadratic y ≤ 0 := by
  obtain ⟨h₁, h₂⟩ := kernel_linear_constraints a b c d e f g M hM y hy
  exact quadratic_of_linear_constraints (a+b) (c+d) e (by positivity) (by positivity) he y h₁ h₂

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem quadratic_gap (a b c d e f g : ℝ) :
    quadratic (gapBasis a b c d e f g) =
      2*(1+a+b+c+d+e+a*c+a*d+a*e+b*c+b*d+b*e+c*e+d*e) := by
  simp [quadratic, polar, gapBasis, hessian, ones, mulVec, dotProduct, sum14]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem cubic_gap (a b c d e f g : ℝ) :
    cubic (gapBasis a b c d e f g) =
      6*(1+a+b+c+d+a*b+a*c+a*d+b*c+b*d+c*d+a*b*c+a*b*d+a*c*d+b*c*d+
        e*(1+a+d)*(1+b+c)+f*(1+a+d+e+a*d+a*e+d*e)+
        g*(1+b+c+e+b*c+b*e+c*e)+f*g*(1+e)) := by
  simp [cubic, polar, gapBasis, hessian, mulVec, dotProduct, sum14]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem quadratic_negShift (M : ℝ) (g : Vec) : quadratic (M • ones - g) = quadratic g := by
  have hz : ones ⬝ᵥ (hessian ones *ᵥ g) = 0 := by
    change polar ones ones g = 0
    rw [polar_exchange_outer]
    simp [polar, hessian_ones_mulVec_ones]
  unfold quadratic polar
  rw [mulVec_sub, mulVec_smul, hessian_ones_mulVec_ones, smul_zero, zero_sub,
    sub_dotProduct, smul_dotProduct, dotProduct_neg, hz]
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem no_matching_lift_of_kernel_quadratic (g : Vec) (M : ℝ)
    (hg₂ : 0 < quadratic g) (hg₃ : 0 < cubic g)
    (hker : M ≠ 0 → ∀ y : Vec, hessian (M • ones - g) *ᵥ y = 0 → quadratic y ≤ 0) :
    ¬ ∃ z : Fin 14 → ℂ,
      (fun i => (z i).re) = M • ones - g ∧ hessian z *ᵥ z = 0 := by
  rintro ⟨z, hre, hz⟩
  let x := M • ones - g
  let y : Vec := fun i => (z i).im
  obtain ⟨hy, hmatch⟩ := real_imag_quadrics z hz
  change (hessian (fun i => (z i).re) *ᵥ y = 0) at hy
  change hessian (fun i => (z i).re) *ᵥ (fun i => (z i).re) = hessian y *ᵥ y at hmatch
  rw [hre] at hy hmatch
  have hcy : cubic x = 0 := by
    rw [cubic, polar_eq_of_quadrics x y hmatch x]
    change hessian x *ᵥ y = 0 at hy
    simp [polar, hy]
  have hM : M ≠ 0 := by
    intro h
    change cubic (M • ones - g) = 0 at hcy
    rw [cubic_negShift, h] at hcy
    linarith
  have hk := hker hM y hy
  have hsame : quadratic x = quadratic y := polar_eq_of_quadrics _ _ hmatch ones
  rw [show x = M • ones - g from rfl, quadratic_negShift] at hsame
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem no_matching_lift (a b c d e f g M : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    ¬ ∃ z : Fin 14 → ℂ,
      (fun i => (z i).re) = M • ones - gapBasis a b c d e f g ∧ hessian z *ᵥ z = 0 := by
  apply no_matching_lift_of_kernel_quadratic
  · rw [quadratic_gap]; positivity
  · rw [cubic_gap]; positivity
  · exact kernel_quadratic_nonpos a b c d e f g M ha hb hc hd he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
def gap24 (a b c d e f g : ℝ) (p : Fin 24) : ℝ :=
  BlockGapCoordinates.exceptional p + a * BlockGapCoordinates.ordinary 7 p +
    b * BlockGapCoordinates.ordinary 8 p + c * BlockGapCoordinates.ordinary 9 p +
    d * BlockGapCoordinates.ordinary 10 p + e * BlockGapCoordinates.ordinary 11 p +
    f * BlockGapCoordinates.ordinary 4 p + g * BlockGapCoordinates.ordinary 6 p

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def referenceInt : Fin 14 → ℤ := ![2,1,1,1,0,1,0,0,0,0,1,0,0,0]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def firstInt : Fin 14 → ℤ := ![0,0,1,1,0,0,0,0,0,0,1,1,0,0]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def secondInt : Fin 14 → ℤ := ![0,0,0,0,0,0,0,0,0,1,0,0,0,0]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def thirdInt : Fin 14 → ℤ := ![0,1,0,1,0,0,0,0,0,0,0,0,0,0]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def fourthInt : Fin 14 → ℤ := ![0,0,0,0,0,1,0,0,0,0,1,0,0,0]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def fifthInt : Fin 14 → ℤ := ![0,0,0,1,0,0,0,0,1,0,0,0,0,0]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def sixthInt : Fin 14 → ℤ := ![1,1,0,0,0,0,0,0,0,0,0,0,0,0]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def seventhInt : Fin 14 → ℤ := ![1,0,1,0,0,1,0,1,0,0,1,0,0,0]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem basis_rows : ∀ i : Fin 14,
    BlockGapCoordinates.exceptionalInt (basisIndex i) = referenceInt i ∧
    BlockGapCoordinates.ordinaryInt 7 (basisIndex i) = firstInt i ∧
    BlockGapCoordinates.ordinaryInt 8 (basisIndex i) = secondInt i ∧
    BlockGapCoordinates.ordinaryInt 9 (basisIndex i) = thirdInt i ∧
    BlockGapCoordinates.ordinaryInt 10 (basisIndex i) = fourthInt i ∧
    BlockGapCoordinates.ordinaryInt 11 (basisIndex i) = fifthInt i ∧
    BlockGapCoordinates.ordinaryInt 4 (basisIndex i) = sixthInt i ∧
    BlockGapCoordinates.ordinaryInt 6 (basisIndex i) = seventhInt i := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem gap24_basis (a b c d e f g : ℝ) (i : Fin 14) :
    gap24 a b c d e f g (basisIndex i) = gapBasis a b c d e f g i := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := basis_rows i
  simp only [gap24, BlockGapCoordinates.exceptional, BlockGapCoordinates.ordinary,
    h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
  fin_cases i <;> norm_num [referenceInt, firstInt, secondInt, thirdInt, fourthInt, fifthInt,
    sixthInt, seventhInt, gapBasis]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem normalize_matching_gap (g : Vec) (G : Fin 24 → ℝ)
    (hBasis : ∀ i, G (basisIndex i) = g i) (M μ : ℝ) (hμ : 0 < μ)
    (A : Matrix (Fin 4) (Fin 4) ℂ) (hr : A.rank ≤ 2) (hgap : ∀ p, M - (products A p).re = μ * G p) :
    ∃ z : Fin 14 → ℂ, (fun i => (z i).re) = (M/μ) • ones - g ∧ hessian z *ᵥ z = 0 := by
  let z := ((μ⁻¹ : ℝ) : ℂ) • coordinates A
  have hz : hessian z *ᵥ z = 0 := by
    simp only [z, hessian_smul, smul_mulVec, mulVec_smul,
      hessian_coordinates_of_rank_le_two A hr, smul_zero]
  have hreal : (fun i => (z i).re) = (M/μ) • ones - g := by
    funext i
    have h := hgap (basisIndex i)
    rw [hBasis] at h
    change (((μ⁻¹ : ℝ) : ℂ) * coordinates A i).re = (M/μ)*1 - g i
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_one]
    change μ⁻¹ * (products A (basisIndex i)).re = M/μ - g i
    calc
      _ = μ⁻¹ * (M - μ * g i) := by congr 1; linarith only [h]
      _ = _ := by field_simp
  exact ⟨z,hreal,hz⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem no_rank_two_of_scaled_gap (a b c d e f g M μ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hμ : 0 < μ)
    (A : Matrix (Fin 4) (Fin 4) ℂ) (hr : A.rank ≤ 2)
    (hgap : ∀ p, M - (products A p).re = μ * gap24 a b c d e f g p) : False := by
  exact no_matching_lift a b c d e f g (M/μ) ha hb hc hd he hf hg
    (normalize_matching_gap _ _ (gap24_basis a b c d e f g) M μ hμ A hr hgap)

end OMA.MDO4.SpectralFiveCycles

namespace OMA.MDO4.BudgetFiveCycles

open scoped BigOperators

open BlockGapCoordinates (ordinary)

open SpectralFiveCycles (gap24)

open SevenContactTarget (positiveSupport)

open BudgetSymmetry (BudgetOn budgetOn_map_iff)

def axes : Finset (Fin 13) := {4, 6, 7, 8, 9, 10, 11}

private theorem sum_on_axes (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : positiveSupport x ⊆ axes) (p : Fin 24) :
    (∑ i, x i * ordinary i p) = ∑ i ∈ axes, x i * ordinary i p := by
  classical
  apply Eq.symm
  apply Finset.sum_subset (Finset.subset_univ axes)
  intro i _ hi
  have hn : ¬ 0 < x i := fun hp => hi (hs (by simpa [positiveSupport] using hp))
  rw [le_antisymm (le_of_not_gt hn) (hx i), zero_mul]

theorem budgetOn_of_subset {S : Finset (Fin 13)} (hs : S ⊆ axes) : BudgetOn S := by
  intro U A M μ x hA hμ hx hgap hS _
  apply False.elim
  apply SpectralFiveCycles.no_rank_two_of_scaled_gap
    (x 7) (x 8) (x 9) (x 10) (x 11) (x 4) (x 6) M μ
    (hx _) (hx _) (hx _) (hx _) (hx _) (hx _) (hx _) hμ A hA
  intro p
  change BlockGapRelabel.rankTwoGap A M p = _
  rw [hgap, sum_on_axes x hx (hS ▸ hs) p]
  simp [axes, gap24, add_comm, add_left_comm, add_assoc]

end OMA.MDO4.BudgetFiveCycles

namespace OMA.MDO4.PrincipalPairNormalize

open scoped BigOperators Matrix

open BudgetSymmetry (BudgetOn budgetOn_map_iff)

open ContactOrbitData (axis)

open PrincipalSingletonCover (Witness coverBits targetBits singletonCount singletonAxes budget_of_cover)

open PrincipalPairClosed (Bad RawClosed rawGap_iff budget_of_rawClosed)

open CanonicalContactNormalization (mean_ray)

open SevenContactTarget (positiveSupport)

private def targets (i : Fin 5) : Finset (Fin 13) :=
  ![{3,4,7,8,9,10}, {3,4,7,8,9,11}, {3,4,7,9,10,11}, {3,4,7,9,10,12}, BudgetFiveCycles.axes] i

private def witnesses : Fin 24 → Witness 5 :=
  ![⟨{3,4}, 0, 0⟩,
    ⟨{3,4,7}, 0, 0⟩,
    ⟨{3,4,7,8}, 0, 0⟩,
    ⟨{3,4,7,8,9}, 0, 0⟩,
    ⟨{3,4,7,8,9,10}, 0, 0⟩,
    ⟨{3,4,7,8,9,11}, 0, 1⟩,
    ⟨{3,4,7,8,10}, 0, 0⟩,
    ⟨{3,4,7,8,10,11}, 10, 4⟩,
    ⟨{3,4,7,8,11}, 0, 1⟩,
    ⟨{3,4,7,8,11,12}, 10, 4⟩,
    ⟨{3,4,7,9}, 0, 0⟩,
    ⟨{3,4,7,9,10}, 0, 0⟩,
    ⟨{3,4,7,9,10,11}, 0, 2⟩,
    ⟨{3,4,7,9,10,12}, 0, 3⟩,
    ⟨{3,4,7,9,11}, 0, 1⟩,
    ⟨{3,4,7,9,12}, 1, 1⟩,
    ⟨{3,4,7,10}, 0, 0⟩,
    ⟨{3,4,7,10,11}, 0, 2⟩,
    ⟨{3,4,7,10,12}, 0, 3⟩,
    ⟨{3,4,7,11}, 0, 1⟩,
    ⟨{3,4,7,12}, 1, 1⟩,
    ⟨{3,4,9}, 0, 0⟩,
    ⟨{3,4,9,10}, 0, 0⟩,
    ⟨{3,4,10}, 0, 0⟩]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 60000000 in
private theorem complete : coverBits (fun j => (witnesses j).face) = targetBits false := by
  decide +kernel

private theorem checked (j : Fin 24) :
    (witnesses j).face.map (axis (witnesses j).move).toEmbedding ⊆ targets (witnesses j).into := by
  fin_cases j <;> decide +kernel

private theorem rectangle (S : Finset (Fin 13)) (h : S ⊆ targets 0) : BudgetOn S := by
  obtain ⟨r,hr⟩ : ∃ r : Fin 24, (targets 0).map (axis r).toEmbedding ⊆ ContactRectangleBudget.rectangleSupport := by
    decide +kernel
  apply (budgetOn_map_iff r S).mp
  exact ContactRectangleBudget.budgetOn ((Finset.map_subset_map.mpr h).trans hr)

def HardSupport (x : Fin 13 → ℝ) : Prop :=
  positiveSupport x ⊆ {3,4,7,8,9,11} ∨ positiveSupport x ⊆ {3,4,7,9,10,11} ∨
  positiveSupport x ⊆ {3,4,7,9,10,12}

theorem normalize (x : Fin 13 → ℝ) (hcard : (positiveSupport x).card ≤ 6)
    (hprincipal : (Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)).card = 0)
    (hsingle : singletonCount (positiveSupport x) = 2) (hbad : Bad x) :
    ∃ y, Bad y ∧ HardSupport y := by
  classical
  by_contra no
  have hard (j : Fin 5) (into : ∀ y, positiveSupport y ⊆ targets j → HardSupport y) :
      RawClosed (targets j) := by
    intro V A M μ y hA hμ hy hg hn hs
    apply le_of_not_gt
    intro fail
    exact no ⟨y, ⟨V,A,M,μ,hA,hμ,hy,hg,hn,fail⟩, into y hs⟩
  have closed (i : Fin 5) (S : Finset (Fin 13)) (h : S ⊆ targets i) : BudgetOn S := by
    fin_cases i
    · exact rectangle S h
    · exact budget_of_rawClosed (hard 1 (fun _ hs => Or.inl hs)) h
    · exact budget_of_rawClosed (hard 2 (fun _ hs => Or.inr (Or.inl hs))) h
    · exact budget_of_rawClosed (hard 3 (fun _ hs => Or.inr (Or.inr hs))) h
    · exact BudgetFiveCycles.budgetOn_of_subset h
  have hfree (i : Fin 13) (hi : i ∈ positiveSupport x) : 3 ≤ i.val := by
    by_contra! hsmall
    change i ∈ Finset.univ.filter (fun j => 0 < x j) at hi
    have hit : i ∈ Finset.univ.filter (fun j : Fin 13 => j.val < 3 ∧ 0 < x j) := by
      simpa [hsmall] using (Finset.mem_filter.mp hi).2
    rw [Finset.card_eq_zero.mp hprincipal] at hit
    exact Finset.notMem_empty i hit
  rcases hbad with ⟨V,A,M,μ,hA,hμ,hx,hg,hn,fail⟩
  have hb := budget_of_cover witnesses targets complete checked closed _ hfree hsingle hcard
  have bound := hb V A M μ x hA hμ hx ((rawGap_iff ..).mp hg) rfl ((mean_ray V).symm ▸ hn)
  rw [mean_ray] at bound
  exact (not_lt_of_ge bound) fail

end OMA.MDO4.PrincipalPairNormalize

namespace OMA.MDO4.PrincipalPairRegistry

open BudgetSymmetry (BudgetOn)

theorem normalize : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 :=
  PrincipalPairNormalize.normalize

end OMA.MDO4.PrincipalPairRegistry

theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := OMA.MDO4.PrincipalPairRegistry.normalize
