import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! The 75 supports with two crossed directions. -/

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

namespace OMA.MDO4.SpectralCubic

open scoped BigOperators Matrix Topology

open Matrix

open RelaxedOrders (permutation)

set_option maxRecDepth 8000 in
def products {K : Type*} [CommRing K] (A : Matrix (Fin 4) (Fin 4) K) : Fin 24 → K :=
  fun p => ∏ i, A i (permutation p i)

end OMA.MDO4.SpectralCubic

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

open BlockGapRelabel (Mat rankTwoGap relabelPerm relabelUnitary)

open BlockGapCoordinates (expectation exceptional ordinary ordinaryCost expectation_ordinary)

open SevenContactTarget (positiveSupport)

open RelaxedOrders (permutation)

theorem prod_transpose (A : Mat) (s : Perm) : (∏ i, Aᵀ i (s i)) = ∏ i, A i (s⁻¹ i) := by
  simpa using Equiv.prod_comp s (fun i => A i (s⁻¹ i))

theorem weight_transpose (U : Unitary4) (s : Perm) :
    weight (Matrix.UnitaryGroup.transpose U) s = weight U s⁻¹ := by
  unfold weight
  change (((Equiv.Perm.sign s : ℤ) : ℂ) * (∏ i, U.valᵀ i (s i)) * (star (U.valᵀ)).det).re = _
  rw [prod_transpose, show star (U.valᵀ) = (star U.val)ᵀ from rfl, Matrix.det_transpose, Equiv.Perm.sign_inv]

def moveMatrix (q : Perm) (flip : Bool) (A : Mat) : Mat :=
  if flip then (A.submatrix q q)ᵀ else A.submatrix q q

def moveUnitary (q : Perm) (flip : Bool) (U : Unitary4) : Unitary4 :=
  if flip then Matrix.UnitaryGroup.transpose (relabelUnitary q q U) else relabelUnitary q q U

theorem rank_moveMatrix (q : Perm) (flip : Bool) (A : Mat) : (moveMatrix q flip A).rank = A.rank := by
  cases flip <;> simp [moveMatrix, Matrix.rank_transpose]

theorem prod_moveMatrix (q : Perm) (flip : Bool) (A : Mat) (s : Perm) :
    (∏ i, moveMatrix q flip A i (s i)) =
      ∏ i, A i ((q * (if flip then s⁻¹ else s) * q⁻¹) i) := by
  cases flip <;> simp only [moveMatrix, Bool.false_eq_true, if_false, if_true, prod_transpose] <;>
    exact BlockGapRelabel.prod_submatrix A q q _

theorem weight_moveUnitary (q : Perm) (flip : Bool) (U : Unitary4) (s : Perm) :
    weight (moveUnitary q flip U) s = weight U (q * (if flip then s⁻¹ else s) * q⁻¹) := by
  cases flip <;> simp only [moveUnitary, Bool.false_eq_true, if_false, if_true, weight_transpose] <;>
    exact BlockGapRelabel.weight_relabel U q q _

section Transport

variable {q : Perm} {flip : Bool} {v : Fin 24 ≃ Fin 24} {a : Fin 13 ≃ Fin 13}

private theorem gap_transport (A : Mat) (M : ℝ)
    (hv : ∀ p, permutation (v p) = q * (if flip then (permutation p)⁻¹ else permutation p) * q⁻¹) (p : Fin 24) :
    rankTwoGap (moveMatrix q flip A) M p = rankTwoGap A M (v p) := by
  change M - (∏ i, moveMatrix q flip A i (permutation p i)).re = M - (∏ i, A i (permutation (v p) i)).re
  rw [prod_moveMatrix, hv]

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

end OMA.MDO4.PrincipalPairClosed

namespace OMA.MDO4.CanonicalBadRelabel

open BudgetSymmetry (BudgetOn budgetOn_map_iff)

open PrincipalPairClosed (Bad rawGap_iff)

open CanonicalContactNormalization (mean_ray)

open SevenContactTarget (positiveSupport)

theorem exists_bad_on_image (x : Fin 13 → ℝ) (r : Fin 24) (hb : Bad x) :
    ∃ y, Bad y ∧ positiveSupport y = (positiveSupport x).map (ContactOrbitData.axis r).toEmbedding := by
  classical
  by_contra no
  have h : BudgetOn ((positiveSupport x).map (ContactOrbitData.axis r).toEmbedding) := by
    intro V A M μ y hA hμ hy hg hS hn
    rw [mean_ray] at hn ⊢
    apply le_of_not_gt
    intro hf
    exact no ⟨y, ⟨V,A,M,μ,hA,hμ,hy,(rawGap_iff ..).mpr hg,hn,hf⟩, hS⟩
  rcases hb with ⟨V,A,M,μ,hA,hμ,hx,hg,hn,fail⟩
  have bound := ((budgetOn_map_iff r _).mp h) V A M μ x hA hμ hx ((rawGap_iff ..).mp hg) rfl
    ((mean_ray V).symm ▸ hn)
  rw [mean_ray] at bound
  exact (not_lt_of_ge bound) fail

end OMA.MDO4.CanonicalBadRelabel

namespace OMA.MDO4.ThreePrincipalTwoCrossed

open PrincipalPairClosed (Bad)

open SevenContactTarget (positiveSupport)

open ContactOrbitData (axis)

private def P : Finset (Fin 13) := {0,1,2}

private def D : Finset (Fin 13) := {3,4,5,6}

private def C : Finset (Fin 13) := {7,8,9,10,11,12}

private def pairs : Fin 15 → Finset (Fin 13) := ![{7,8}, {7,9}, {7,10}, {7,11}, {7,12}, {8,9}, {8,10}, {8,11}, {8,12}, {9,10}, {9,11}, {9,12}, {10,11}, {10,12}, {11,12}]

private def singles : Fin 5 → Finset (Fin 13) := ![∅,{3},{4},{5},{6}]

private def turns : Fin 15 → Fin 5 → Fin 24 := ![![0,0,7,10,21],
    ![14,0,18,14,23],
    ![7,0,7,14,9],
    ![12,2,12,20,21],
    ![10,2,12,10,11],
    ![9,5,7,16,9],
    ![0,0,7,14,9],
    ![11,3,13,10,11],
    ![2,2,12,10,11],
    ![4,4,18,8,9],
    ![15,1,19,22,15],
    ![8,4,6,8,17],
    ![6,1,6,8,15],
    ![1,1,6,8,15],
    ![1,1,6,20,11]]

def HardSupport (S : Finset (Fin 13)) : Prop :=
  S ⊆ {0,1,2,3,7,8} ∨ S ⊆ {0,1,2,3,8,10} ∨ S = {0,1,2,3,7,9} ∨ S = {0,1,2,3,7,10}

private theorem pair_list : Finset.univ.image pairs = C.powersetCard 2 := by decide +kernel

private theorem singleton_list : ∀ i ∈ D, ∃ j : Fin 5, singles j = {i} := by decide +kernel

private theorem checked (i : Fin 15) (j : Fin 5) :
    HardSupport ((P ∪ pairs i ∪ singles j).map (axis (turns i j)).toEmbedding) := by
  unfold HardSupport
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem normalize (x : Fin 13 → ℝ) (hcard : (positiveSupport x).card ≤ 6)
    (hp : (Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)).card = 3)
    (hc : (positiveSupport x ∩ C).card = 2) (hbad : Bad x) :
    ∃ y, Bad y ∧ HardSupport (positiveSupport y) := by
  classical
  let S := positiveSupport x
  let X := S ∩ C
  let Y := S ∩ D
  let A := Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)
  have hAP : A ⊆ P := by
    intro i hi
    have hv := (Finset.mem_filter.mp hi).2.1
    fin_cases i <;> simp_all [P]
  have hAC := Finset.eq_of_subset_of_card_le hAP (by rw [show A.card = 3 from hp]; decide)
  have hPS : P ⊆ S := by
    rw [← hAC]
    exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
  have hPX : Disjoint P X := (show Disjoint P C by decide).mono_right Finset.inter_subset_right
  have hPD : Disjoint P Y := (show Disjoint P D by decide).mono_right Finset.inter_subset_right
  have hXY : Disjoint X Y :=
    ((show Disjoint C D by decide).mono_left Finset.inter_subset_right).mono_right Finset.inter_subset_right
  have hS : P ∪ X ∪ Y = S := by
    apply Finset.Subset.antisymm
    · exact Finset.union_subset (Finset.union_subset hPS Finset.inter_subset_left) Finset.inter_subset_left
    · intro i hi
      have partition : ∀ i : Fin 13, i ∈ P ∨ i ∈ C ∨ i ∈ D := by decide +kernel
      rcases partition i with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hi,h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hi,h⟩)
  have hsize : S.card = 5 + Y.card := by
    rw [← hS, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hPD,hXY⟩),
      Finset.card_union_of_disjoint hPX, show P.card = 3 by decide, show X.card = 2 from hc]
  have hXlist : X ∈ Finset.univ.image pairs := by
    rw [pair_list]
    exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,hc⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hXlist
  have hY : ∃ j : Fin 5, singles j = Y := by
    by_cases hz : Y = ∅
    · exact ⟨0, hz.symm⟩
    have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
    change S.card ≤ 6 at hcard
    have hone : Y.card = 1 := by omega
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hone
    have hqY : q ∈ Y := by rw [hq]; exact Finset.mem_singleton_self _
    have hD : q ∈ D := (Finset.mem_inter.mp hqY).2
    obtain ⟨j,hj⟩ := singleton_list q hD
    exact ⟨j, hj.trans hq.symm⟩
  obtain ⟨j,hj⟩ := hY
  obtain ⟨y,hy,hmap⟩ := CanonicalBadRelabel.exists_bad_on_image x (turns i j) hbad
  refine ⟨y,hy,?_⟩
  rw [hmap]
  change HardSupport (S.map (axis (turns i j)).toEmbedding)
  rw [← hS, ← hi, ← hj]
  exact checked i j

end OMA.MDO4.ThreePrincipalTwoCrossed


theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := OMA.MDO4.ThreePrincipalTwoCrossed.normalize
