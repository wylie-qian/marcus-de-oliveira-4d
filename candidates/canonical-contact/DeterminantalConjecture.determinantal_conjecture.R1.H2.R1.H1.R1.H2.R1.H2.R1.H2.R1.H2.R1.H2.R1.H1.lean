import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Normalize the twenty choices of three crossed axes into three support orbits. -/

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

/-! Support normalization for the budgets with a positive crossed coefficient. -/
namespace OMA.MDO4.PrincipalCrossedCover

open scoped BigOperators
open BudgetSymmetry (BudgetOn budgetOn_map_iff)
open CanonicalContactNormalization (mean_ray)
open ContactOrbitData (axis)
open PrincipalPairClosed (Bad rawGap_iff)
open SevenContactTarget (positiveSupport)

/-- The reversed thirteen-bit support code, in the order of the canonical axis table. -/
def code (S : Finset (Fin 13)) : ℕ := ∑ i ∈ S, (2 : ℕ) ^ (12 - i.val)

private def reverseIndex : Fin 13 ↪ ℕ := Fin.revPerm.toEmbedding.trans Fin.valEmbedding

private theorem code_sum (S : Finset (Fin 13)) :
    code S = ∑ j ∈ S.map reverseIndex, (2 : ℕ)^j := by
  rw [Finset.sum_map, code]
  apply Finset.sum_congr rfl
  intro j _
  simp [reverseIndex, Fin.val_rev]

private theorem code_bitIndices (S : Finset (Fin 13)) :
    (code S).bitIndices.toFinset = S.map reverseIndex := by
  rw [code_sum]
  exact Finset.toFinset_bitIndices_sum_two_pow _

private theorem code_bound (S : Finset (Fin 13)) : code S < 8192 := by
  have h : S.map reverseIndex ⊆ Finset.range 13 := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_range.mpr i.rev.isLt
  calc
    code S = ∑ j ∈ S.map reverseIndex, (2 : ℕ)^j := code_sum S
    _ ≤ ∑ j ∈ Finset.range 13, (2 : ℕ)^j :=
      Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)
    _ < 8192 := by decide +kernel

private theorem code_testBit (S : Finset (Fin 13)) (j : ℕ) :
    (code S).testBit j = true ↔ j ∈ S.map reverseIndex := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, code_bitIndices]

theorem code_injective : Function.Injective code := by
  intro S T h
  apply Finset.map_injective reverseIndex
  simpa only [code_bitIndices] using congrArg (fun m : ℕ => m.bitIndices.toFinset) h

theorem closed_code_iff (S T : Finset (Fin 13)) : code S &&& code T = code S ↔ S ⊆ T := by
  constructor
  · intro h i hi
    have hs := (code_testBit S (reverseIndex i)).mpr (Finset.mem_map_of_mem _ hi)
    have ht := congrArg (fun m : ℕ => m.testBit (reverseIndex i)) h
    simp only [Nat.testBit_land, hs, Bool.true_and] at ht
    obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp ((code_testBit T _).mp ht)
    exact reverseIndex.injective hji ▸ hj
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_land]
    cases hb : (code S).testBit j with
    | false => rfl
    | true =>
      have ht := (code_testBit T j).mpr (Finset.map_subset_map.mpr h ((code_testBit S j).mp hb))
      simp only [ht, Bool.and_self]

def principalCount (S : Finset (Fin 13)) : ℕ := (S.filter fun i => i.val < 3).card

/-- Bitwise containment in one of the closed receiving supports. -/
def inClosed (m : ℕ) (closed : List ℕ) : Prop := ∃ t ∈ closed, m &&& t = m

instance (m : ℕ) (closed : List ℕ) : Decidable (inClosed m closed) := by
  unfold inClosed
  infer_instance

/-- The two residual lists contain exact full-support codes. -/
def locatedCode (closed first second : List ℕ) (m : ℕ) : Prop :=
  inClosed m closed ∨ m ∈ first ∨ m ∈ second

instance (closed first second : List ℕ) (m : ℕ) :
    Decidable (locatedCode closed first second m) := by
  unfold locatedCode
  infer_instance

def located (closed first second : List ℕ) (S : Finset (Fin 13)) : Prop :=
  locatedCode closed first second (code S)

private theorem count_support (x : Fin 13 → ℝ) :
    principalCount (positiveSupport x) =
      (Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)).card := by
  unfold principalCount positiveSupport
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

private def eligible (p m : ℕ) : Prop :=
  m.bitIndices.length ≤ 6 ∧ (m.bitIndices.toFinset.filter fun j => 10 ≤ j).card = p ∧
    ∃ j ∈ m.bitIndices.toFinset, j < 6

instance (p m : ℕ) : Decidable (eligible p m) := by
  unfold eligible
  infer_instance

private theorem index_classes (i : Fin 13) :
    (10 ≤ reverseIndex i ↔ i.val < 3) ∧ (reverseIndex i < 6 ↔ 7 ≤ i.val) := by
  fin_cases i <;> decide +kernel

private theorem index_principal (i : Fin 13) : 10 ≤ reverseIndex i ↔ i.val < 3 :=
  (index_classes i).1

private theorem eligible_code (p : ℕ) (S : Finset (Fin 13))
    (hcard : S.card ≤ 6) (hp : principalCount S = p) (hc : ∃ i ∈ S, 7 ≤ i.val) :
    eligible p (code S) := by
  have hcard' : (code S).bitIndices.length = S.card := by
    simpa only [List.toFinset_card_of_nodup (code S).bitIndices_nodup, Finset.card_map]
      using congrArg Finset.card (code_bitIndices S)
  have hp' : ((S.map reverseIndex).filter fun j => 10 ≤ j).card = principalCount S := by
    simp only [Finset.filter_map, Finset.card_map, Function.comp_def, index_principal, principalCount]
  obtain ⟨i, hi, hci⟩ := hc
  unfold eligible
  rw [hcard', code_bitIndices, hp']
  exact ⟨hcard, hp, reverseIndex i, Finset.mem_map_of_mem _ hi, (index_classes i).2.mpr hci⟩

private def movement (r : Fin 24) (j : ℕ) : ℕ :=
  (2 : ℕ) ^ (12 - (axis r (Fin.ofNat 13 j).rev).val)

private def moved (r : Fin 24) (m : ℕ) : ℕ := (m.bitIndices.map (movement r)).sum

private theorem moved_code (r : Fin 24) (S : Finset (Fin 13)) :
    moved r (code S) = code (S.map (axis r).toEmbedding) := by
  unfold moved
  rw [← List.sum_toFinset _ (code S).bitIndices_nodup, code_bitIndices, Finset.sum_map,
    code, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  have hv : (Fin.ofNat 13 (reverseIndex i)).rev = i := by
    change (Fin.ofNat 13 i.rev.val).rev = i
    have he : Fin.ofNat 13 i.rev.val = i.rev :=
      Fin.ext (Nat.mod_eq_of_lt i.rev.isLt)
    rw [he, Fin.rev_rev]
  simp only [movement, hv, Equiv.coe_toEmbedding]

private def moveAt (words : Fin 8 → ℕ) (b : Fin 8) (j : ℕ) : Fin 24 :=
  Fin.ofNat 24 ((words b >>> (5*j)) &&& 31)

/-- Check the 1024 low support codes for one choice of the three principal bits. -/
def blockCheck (p : ℕ) (closed first second : List ℕ) (words : Fin 8 → ℕ) (b : Fin 8) : Bool :=
  (List.range 1024).all fun j =>
    let m := 1024 * b.val + j
    if eligible p m then decide (locatedCode closed first second (moved (moveAt words b j) m)) else true

/-- Unpack a checked move from the block matching the support's principal bits. -/
theorem locate {p : ℕ} {closed first second : List ℕ} {words : Fin 8 → ℕ}
    (checked : ∀ b, blockCheck p closed first second words b = true)
    (S : Finset (Fin 13)) (hcard : S.card ≤ 6) (hp : principalCount S = p)
    (hc : ∃ i ∈ S, 7 ≤ i.val) : ∃ r : Fin 24, located closed first second (S.map (axis r).toEmbedding) := by
  let m := code S
  have hm : m < 8192 := code_bound S
  let b : Fin 8 := ⟨m / 1024, by omega⟩
  let j := m % 1024
  have hj : j < 1024 := Nat.mod_lt _ (by decide)
  have he : 1024 * b.val + j = m := by dsimp only [b, j]; omega
  have h := List.all_eq_true.mp (checked b) j (List.mem_range.mpr hj)
  change (if eligible p (1024 * b.val + j) then
    decide (locatedCode closed first second (moved (moveAt words b j) (1024 * b.val + j)))
    else true) = true at h
  rw [he, if_pos (eligible_code p S hcard hp hc), decide_eq_true_eq] at h
  change locatedCode closed first second (moved (moveAt words b j) (code S)) at h
  rw [moved_code] at h
  exact ⟨moveAt words b j, h⟩

/-- Every genuine strict failure has a strict failure in a listed support. -/
theorem normalize {p : ℕ} {closed first second : List ℕ} {words : Fin 8 → ℕ}
    (checked : ∀ b, blockCheck p closed first second words b = true)
    (x : Fin 13 → ℝ) (hcard : (positiveSupport x).card ≤ 6)
    (hp : (Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)).card = p)
    (hc : ∃ i : Fin 13, 7 ≤ i.val ∧ 0 < x i) (hbad : Bad x) :
    ∃ y, Bad y ∧ located closed first second (positiveSupport y) := by
  classical
  by_contra no
  have allLocated (S : Finset (Fin 13)) (hS : located closed first second S) : BudgetOn S := by
    intro V A M μ y hA hμ hy hg he hn
    rw [mean_ray] at hn ⊢
    apply le_of_not_gt
    intro fail
    exact no ⟨y, ⟨V, A, M, μ, hA, hμ, hy, (rawGap_iff ..).mpr hg, hn, fail⟩, he.symm ▸ hS⟩
  obtain ⟨i, hi, hix⟩ := hc
  obtain ⟨r, hr⟩ := locate checked (positiveSupport x) hcard ((count_support x).trans hp)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix⟩, hi⟩
  have budget := (budgetOn_map_iff r _).mp (allLocated _ hr)
  rcases hbad with ⟨V, A, M, μ, hA, hμ, hx, hg, hn, fail⟩
  have bound := budget V A M μ x hA hμ hx ((rawGap_iff ..).mp hg) rfl ((mean_ray V).symm ▸ hn)
  rw [mean_ray] at bound
  exact (not_lt_of_ge bound) fail

end OMA.MDO4.PrincipalCrossedCover

/-! Finite orbit certificates for 1 positive principal directions. -/
namespace OMA.MDO4.PrincipalCrossed1

open PrincipalCrossedCover (blockCheck located)
open PrincipalPairClosed (Bad)
open SevenContactTarget (positiveSupport)

def closed : List ℕ := [5064,5040,5004,4914,4908,4792,4778,4777,4668,4665,4659,4654]
def sparse : List ℕ := [5088,5032,5028,5026,5025,5016,5012,5010,4920,4916,4906,4905,4902,4901,4786,4785,4780,4774,4773,4771,4750,4749,4747]
def dense : List ℕ := [4666,4662,4661,4653,4637,4158,4155]

-- Five bits per chosen relabeling, with one word for each set of principal bits.
private def moves : Fin 8 → ℕ := ![0x0,
  0x30000000000000000000c00000000050000900d600000000000000000000c000000000e0000e03183000000000e0000e0318c0000e0318e0398e631800000000000000000000300000000090000900c6300000000090000900c630000900c6900d2918c6000000000030000300d830000300d8300d8318c630000c00d8c00d8c6318300d8918d8318d8318c600000000000000000000500000000050000502d6300000000050000502d6500005014a5015655ad6000000000050000e014a500005014a5039c5294a30000e014ae039ce739c5014a5294a5739c5594a000000000050000900d630000500ca500d2918d630000500ca500d2918d630152518c635952518c600000500ca300c6518c63014a518ca318c6318c63014a518d831b98518c6318c6318c6318c6318c6000000000000000000012000000001200012052830000000012000120528c0001204a5205252a528000000000120000e0518c0000e049920398e651830000e049920398e6518c03a4e6318ca3a4e63180000000001200009025230000904a49025294a5230001204a520253294a430252994a494a52918c60000120498c0318e6318304a4960d8360d2318c6304a526498c6318c631836318960d8360d2318c60000000000b0000b051650000b0516b0516b5ad63000140517405174a5285051655d1655d1655ad600000e051ce039cea3985039c5a14a5a3965594a3039cea51cea39cea3985739c5614a573965594a000009025650252958d23025295a5655a52958d23025295ca455d12958d234952518c634952518c600152518d835b92518c631a4a558ca318c6318c63649c5a0d836312518c6318c6318c6318c6318c60,
  0x20000000000000000000a000000000400008009a0000000000000000000020000000002000020084200000000020000800842000080210802108108400000000000000000000d000000000d0000f035ad000000000d0000d035ad0000f03def03def689a0000000000200002009a2000020084200842109a20000d035ad035ad689a2009a8109a2109a2108400000000000000000000a0000000004000040294a00000000040000a0294a0000401084010842088000000000020000a0084200004008420084410842000080108202108529420108421082421041084000000000040000f011ea000040108403def211e4000040108403def211e4011e4211e4791e420880000020084200842108420108210842109e21084201082211a2109a2108422108210842208821084000000000000000000015000000001300015056b5000000001300013056b50001304e7304e73989a0000000001300008022620000804e7302108422620000804e730210842262022689a2684226810840000000000d00015035ad0000f04e6d03defad6ad00013035ad035b36b5ad03def9ce6d7bdef689a00000d035ad035ad689a204e6d98a62689a2689a204e6d6b5ad6a1a8689a29a268689a2789a210840000000000a0000a02aaa00015056b5056b5aaaaa0000a0294a0294a52aaa02aa452aa452aa420880000080294202948529420210442262422a4108420210852a624210842102421042108242104108400000f056ad056afaaaaa03defa92a47bdef791e403def791e47a9ea691a4791e4791e4791e420880009a212aa2509a2108422226210842789a210842411e2691a2409021084221082108422088210840,
  0x0,
  0x7000000000000010004c00000000000000000000000000000000000000000000000000000000000c000000018c0018c0318c00000000000000000000700000000070000700427000000000700007004e700001004200042108420000000000000000000e00000000000000000802000007004c7004c7300c0004c0084c0084c0080200000000000000000001000000000100001004230000000001000010042100001004620046308c6200000000000000100000000000000000001000000000100420004210842000000000000842003000000000000010001100627000010062100631086210000100621006310862100621084208c62108420000000000000000000000000008000082200000000400084000c20000000080200800008020000000000000000000000001700000000170001705af700000000170001705ad70001605ac005ad0b5ac0000000000600016058c000006058c6058d6358c000006058c6058d6358c0058c0318c0b5ac0318c000000000070001701ce70001705ee705ef7bdee70000701ce701cf739ce701ce139ce0bdee1084200000701ce701ce7300c0018c0318c035ae00802001cc631cc6358c6300c0304c0304c0304c008020000000001000010042f00001705a3705a378c230000100421004210b42d005a308da208da308c2200001004200042108420005a10b0000b5a108000004210b40c0b4210840c0b422030000b4200300000001705ee705ef78c22705e31886218de318862104630884e18c630884e18c621084208c62108420000e001c0085e00000000822030000b020000000340c0084008c0c00000008020080000802000000,
  0x0,
  0x0,
  0x0]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 60000000 in
private theorem checked (b : Fin 8) : blockCheck 1 closed sparse dense moves b = true := by
  fin_cases b <;> decide +kernel

theorem normalize (x : Fin 13 → ℝ) (hcard : (positiveSupport x).card ≤ 6)
    (hp : (Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)).card = 1)
    (hc : ∃ i : Fin 13, 7 ≤ i.val ∧ 0 < x i) (hbad : Bad x) :
    ∃ y, Bad y ∧ located closed sparse dense (positiveSupport y) :=
  PrincipalCrossedCover.normalize checked x hcard hp hc hbad

end OMA.MDO4.PrincipalCrossed1

theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.MDO4.PrincipalCrossed1.normalize
