import MDO4.SpectralCubic
import MDO4.SpectralOrbit
import MDO4.SpectralContact
import MDO4.IsoclinicGlobal

/-! The identity and the thirteen zero permutations of the canonical Holden
exceptional ray give coordinates on the matching block space. -/

namespace OMA.MDO4.BlockGapCoordinates

open scoped BigOperators Matrix
open RelaxedOrders (permutation)
open SpectralMatching (basisIndex)
open SpectralCubic (interpolate)

set_option maxRecDepth 8192

/-- The ordinary axes in the fixed order used by the finite support tests. -/
def contactIndex : Fin 13 → Fin 24 :=
  ![7, 16, 23, 4, 15, 19, 8, 13, 10, 22, 17, 9, 18]

/-- The row and column sets for the thirteen ordinary block indicators. -/
def blockSets : Fin 13 → Finset (Fin 4) × Finset (Fin 4) :=
  ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]

/-- The integer-valued unordered block indicator in lexicographic permutation order. -/
def blockIndicatorInt (I J : Finset (Fin 4)) (p : Fin 24) : ℤ :=
  if I.image (permutation p) = J then 1 else 0

/-- The plus-sign exceptional ray centered at the identity. -/
def exceptionalInt : Fin 24 → ℤ :=
  ![2, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0]

/-- The thirteen ordinary block indicators in lexicographic permutation order. -/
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

/-- The real reference gap. -/
def exceptional (p : Fin 24) : ℝ := exceptionalInt p

/-- The real ordinary block indicators. -/
def ordinary (i : Fin 13) (p : Fin 24) : ℝ := ordinaryInt i p

/-- Evaluate a real block indicator in lexicographic permutation order. -/
def blockIndicator (I J : Finset (Fin 4)) (p : Fin 24) : ℝ := blockIndicatorInt I J p

set_option maxHeartbeats 12000000 in
theorem ordinaryInt_eq_blockIndicator (i : Fin 13) (p : Fin 24) :
    ordinaryInt i p = blockIndicatorInt (blockSets i).1 (blockSets i).2 p := by
  revert i p
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem exceptionalInt_eq_blocks (p : Fin 24) :
    2 * exceptionalInt p =
      (∑ i : Fin 4, blockIndicatorInt {i} {i} p) +
      blockIndicatorInt {0,1} {0,2} p + blockIndicatorInt {0,1} {1,3} p -
      blockIndicatorInt {0,2} {0,1} p - blockIndicatorInt {0,2} {2,3} p := by
  revert p
  decide +kernel

theorem exceptionalInt_eq_conjugate (p : Fin 24) :
    exceptionalInt p = SpectralOrbit.exceptional
      (Equiv.swap (1 : Fin 4) 2 * permutation p * Equiv.swap (1 : Fin 4) 2) := by
  revert p
  decide +kernel

theorem contactIndex_injective : Function.Injective contactIndex := by
  decide +kernel

theorem exceptionalInt_zero_iff_contact (p : Fin 24) :
    exceptionalInt p = 0 ↔ ∃ i, contactIndex i = p := by
  revert p
  decide +kernel

theorem exceptionalInt_nonneg (p : Fin 24) : 0 ≤ exceptionalInt p := by
  revert p
  decide +kernel

theorem ordinaryInt_at_contact (i j : Fin 13) :
    ordinaryInt i (contactIndex j) = if i = j then 1 else 0 := by
  revert i j
  decide +kernel

theorem ordinaryInt_at_identity (i : Fin 13) : ordinaryInt i 0 = if i.val < 7 then 1 else 0 := by
  revert i
  decide +kernel

theorem exceptional_nonneg (p : Fin 24) : 0 ≤ exceptional p := by
  change 0 ≤ (exceptionalInt p : ℝ)
  exact_mod_cast exceptionalInt_nonneg p

theorem ordinary_nonneg (i : Fin 13) (p : Fin 24) : 0 ≤ ordinary i p := by
  unfold ordinary
  rw [ordinaryInt_eq_blockIndicator]
  unfold blockIndicatorInt
  split <;> norm_num

private theorem interpolate_map {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (x : Fin 14 → K) :
    interpolate (fun i => f (x i)) = fun p => f (interpolate x p) := by
  funext p
  fin_cases p <;> simp [interpolate, map_ofNat]

/-- Linear reconstruction from the fourteen matching basis evaluations. -/
def interpolation : (Fin 14 → ℝ) →ₗ[ℝ] (Fin 24 → ℝ) where
  toFun := interpolate
  map_add' x y := by
    funext p
    fin_cases p <;> simp [interpolate, Pi.add_apply] <;> ring
  map_smul' r x := by
    funext p
    fin_cases p <;> simp [interpolate, Pi.smul_apply] <;> ring

/-- The fourteen-dimensional real space of matching block functions. -/
def K : Submodule ℝ (Fin 24 → ℝ) := LinearMap.range interpolation

theorem interpolate_basis {R : Type*} [CommRing R] (x : Fin 14 → R) (i : Fin 14) :
    interpolate x (basisIndex i) = x i := by
  fin_cases i <;> rfl

theorem interpolation_injective : Function.Injective interpolation := by
  intro x y h
  funext i
  have hp := congrFun h (basisIndex i)
  exact (interpolate_basis x i).symm.trans (hp.trans (interpolate_basis y i))

theorem finrank_K : Module.finrank ℝ K = 14 := by
  rw [K, LinearMap.finrank_range_of_inj interpolation_injective]
  simp

private def center {R : Type*} [CommRing R] (g : Fin 24 → R) : R :=
  g 0 - ∑ i, (ordinaryInt i 0 : R) * g (contactIndex i)

private def doubleReconstruct {R : Type*} [CommRing R] (g : Fin 24 → R) (p : Fin 24) : R :=
  center g * (exceptionalInt p : R) +
    2 * ∑ i, g (contactIndex i) * (ordinaryInt i p : R)

private def basisVector {R : Type*} [One R] [Zero R] (i j : Fin 14) : R :=
  if i = j then 1 else 0

set_option maxHeartbeats 35000000 in
private theorem doubleReconstruct_int : ∀ i : Fin 14, ∀ p : Fin 24,
    doubleReconstruct (interpolate (basisVector i : Fin 14 → ℤ)) p =
      2 * interpolate (basisVector i : Fin 14 → ℤ) p := by
  decide +kernel

private theorem doubleReconstruct_map {R : Type*} [CommRing R] (g : Fin 24 → ℤ) (p : Fin 24) :
    doubleReconstruct (fun i => (g i : R)) p = ((doubleReconstruct g p : ℤ) : R) := by
  simp [doubleReconstruct, center]

private def reconstruction : (Fin 24 → ℝ) →ₗ[ℝ] (Fin 24 → ℝ) where
  toFun := doubleReconstruct
  map_add' x y := by
    funext p
    simp only [doubleReconstruct, center, Pi.add_apply, mul_add, add_mul,
      Finset.sum_add_distrib]
    ring
  map_smul' r x := by
    funext p
    simp only [doubleReconstruct, center, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hc : (∑ i, (ordinaryInt i 0 : ℝ) * (r * x (contactIndex i))) =
        r * ∑ i, (ordinaryInt i 0 : ℝ) * x (contactIndex i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    have hs : (∑ i, r * x (contactIndex i) * (ordinaryInt i p : ℝ)) =
        r * ∑ i, x (contactIndex i) * (ordinaryInt i p : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [hc, hs]
    ring

private theorem doubleReconstruct_basis (i : Fin 14) :
    reconstruction (interpolation (basisVector i)) =
      (2 : ℝ) • interpolation (basisVector i) := by
  have h := interpolate_map (Int.castRingHom ℝ) (basisVector i : Fin 14 → ℤ)
  have hb : (fun j => ((basisVector i j : ℤ) : ℝ)) = basisVector i := by
    funext j
    by_cases h : i = j <;> simp [basisVector, h]
  change interpolate (fun j => ((basisVector i j : ℤ) : ℝ)) =
    (fun p => ((interpolate (basisVector i : Fin 14 → ℤ) p : ℤ) : ℝ)) at h
  rw [hb] at h
  funext p
  change doubleReconstruct (interpolate (basisVector i : Fin 14 → ℝ)) p =
      2 * interpolate (basisVector i : Fin 14 → ℝ) p
  rw [h, doubleReconstruct_map, doubleReconstruct_int]
  norm_num

private theorem doubleReconstruct_on_K (g : Fin 24 → ℝ) (hg : g ∈ K) :
    reconstruction g = (2 : ℝ) • g := by
  obtain ⟨x, rfl⟩ := hg
  have hb : (∑ i, x i • (basisVector i : Fin 14 → ℝ)) = x := by
    funext j
    simp [basisVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  rw [← hb]
  simp only [map_sum, map_smul, doubleReconstruct_basis, Finset.smul_sum]
  congr 1
  funext i
  rw [smul_smul, smul_smul, mul_comm]

noncomputable def exceptionalCoefficient (g : Fin 24 → ℝ) : ℝ := center g / 2

/-- Reconstruct a gap from its thirteen contact values and its exceptional coefficient. -/
theorem gap_coordinates (g : Fin 24 → ℝ) (hg : g ∈ K) (p : Fin 24) :
    g p = exceptionalCoefficient g * exceptional p + ∑ i, g (contactIndex i) * ordinary i p := by
  have h := congrFun (doubleReconstruct_on_K g hg) p
  change center g * exceptional p + 2 * (∑ i, g (contactIndex i) * ordinary i p) = 2 * g p at h
  unfold exceptionalCoefficient
  linarith only [h]

/-- The coordinates agree with the contact matrix used in the spectral gap bound. -/
theorem contactMatrix_interpolation {R : Type*} [CommRing R] (x : Fin 14 → R) :
    IsoclinicGlobal.contactMatrix *ᵥ x =
      Fin.cons (interpolate x 0) (fun i => interpolate x (contactIndex i)) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [IsoclinicGlobal.contactMatrix, Matrix.mulVec, dotProduct, SpectralMatching.sum14,
      interpolate]
  · rw [Fin.cons_succ]
    fin_cases i <;>
      simp [IsoclinicGlobal.contactMatrix, Matrix.mulVec, dotProduct, SpectralMatching.sum14,
        interpolate, contactIndex] <;> ring

theorem exceptional_at_contact (i : Fin 13) : exceptional (contactIndex i) = 0 := by
  change (exceptionalInt (contactIndex i) : ℝ) = 0
  exact_mod_cast (exceptionalInt_zero_iff_contact _).mpr ⟨i, rfl⟩

theorem ordinary_at_contact (i j : Fin 13) :
    ordinary i (contactIndex j) = if i = j then 1 else 0 := by
  simp [ordinary, ordinaryInt_at_contact, apply_ite]

/-- Evaluating a representation at the selected permutations makes its coefficients unique. -/
theorem gap_coordinates_unique (g : Fin 24 → ℝ) (μ : ℝ) (x : Fin 13 → ℝ)
    (hg : ∀ p, g p = μ * exceptional p + ∑ i, x i * ordinary i p) :
    μ = exceptionalCoefficient g ∧ x = fun i => g (contactIndex i) := by
  have hx (i : Fin 13) : g (contactIndex i) = x i := by
    rw [hg, exceptional_at_contact, mul_zero, zero_add]
    simp [ordinary_at_contact, mul_ite]
  refine ⟨?_, funext fun i => (hx i).symm⟩
  have h₀ := hg 0
  have he : exceptional 0 = 2 := by norm_num [exceptional, exceptionalInt]
  rw [he] at h₀
  simp only [exceptionalCoefficient, center, hx]
  simp_rw [ordinary, mul_comm (x _) _] at h₀
  linarith only [h₀]

set_option maxHeartbeats 12000000 in
private theorem permutation_bijective : Function.Bijective permutation := by
  decide +kernel

/-- The signed expectation of a lexicographically indexed permutation function. -/
noncomputable def expectation (w : SpectralOrbit.Perm → ℝ) :
    (Fin 24 → ℝ) →ₗ[ℝ] ℝ where
  toFun g := ∑ p, g p * w (permutation p)
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a x := by simp [mul_assoc, Finset.mul_sum]

/-- The value of an ordinary block under a signed permutation law. -/
noncomputable def ordinaryCost (w : SpectralOrbit.Perm → ℝ) (i : Fin 13) : ℝ :=
  blockMass w (blockSets i).1 (blockSets i).2

theorem expectation_blockIndicator (w : SpectralOrbit.Perm → ℝ) (I J : Finset (Fin 4)) :
    expectation w (blockIndicator I J) = blockMass w I J := by
  let e := Equiv.ofBijective permutation permutation_bijective
  simpa [e, expectation, blockIndicator, blockIndicatorInt, blockMass, apply_ite, ite_mul] using
    (Equiv.sum_comp e (fun σ => if I.image σ = J then w σ else 0))

theorem expectation_ordinary (w : SpectralOrbit.Perm → ℝ) (i : Fin 13) :
    expectation w (ordinary i) = ordinaryCost w i := by
  have h : ordinary i = blockIndicator (blockSets i).1 (blockSets i).2 := by
    funext p
    simp [ordinary, blockIndicator, ordinaryInt_eq_blockIndicator]
  rw [h, expectation_blockIndicator]
  rfl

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

theorem expectation_gap_coordinates (w : SpectralOrbit.Perm → ℝ) (g : Fin 24 → ℝ) (hg : g ∈ K) :
    expectation w g = exceptionalCoefficient g * expectation w exceptional +
      ∑ i, g (contactIndex i) * ordinaryCost w i := by
  have h : g = exceptionalCoefficient g • exceptional + ∑ i, g (contactIndex i) • ordinary i := by
    funext p
    simpa [Finset.sum_apply] using gap_coordinates g hg p
  calc
    expectation w g = expectation w
        (exceptionalCoefficient g • exceptional + ∑ i, g (contactIndex i) • ordinary i) :=
      congrArg (expectation w) h
    _ = _ := by simp [expectation_ordinary]

/-- A strictly negative gap supported by the fixed negative reference ray has positive scale. -/
theorem exceptionalCoefficient_pos (w : SpectralOrbit.Perm → ℝ) (g : Fin 24 → ℝ)
    (hg : g ∈ K) (hn : ∀ p, 0 ≤ g p) (hc : ∀ i, 0 ≤ ordinaryCost w i)
    (he : expectation w exceptional < 0) (hf : expectation w g < 0) :
    0 < exceptionalCoefficient g := by
  by_contra! hμ
  have hs : 0 ≤ ∑ i, g (contactIndex i) * ordinaryCost w i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hn _) (hc i)
  rw [expectation_gap_coordinates w g hg] at hf
  linarith only [hf, hs, mul_nonneg_of_nonpos_of_nonpos hμ he.le]

/-- The ordinary coefficients after dividing the whole gap by its exceptional scale. -/
noncomputable def normalized (g : Fin 24 → ℝ) (i : Fin 13) : ℝ :=
  g (contactIndex i) / exceptionalCoefficient g

/-- The strict cost budget after choosing the canonical negative exceptional ray. -/
theorem normalized_failure (U : SpectralOrbit.Unitary4) (g : Fin 24 → ℝ) (hg : g ∈ K)
    (hn : ∀ p, 0 ≤ g p) (he : expectation (weight U) exceptional < 0)
    (hf : expectation (weight U) g < 0) :
    0 < exceptionalCoefficient g ∧
      (∀ i, 0 ≤ normalized g i) ∧
      (∀ p, g p = exceptionalCoefficient g *
        (exceptional p + ∑ i, normalized g i * ordinary i p)) ∧
      (∑ i, normalized g i * ordinaryCost (weight U) i) <
        -expectation (weight U) exceptional := by
  let μ := exceptionalCoefficient g
  have hμ : 0 < μ := exceptionalCoefficient_pos _ g hg hn (ordinaryCost_nonneg U) he hf
  have hnorm (i : Fin 13) : μ * normalized g i = g (contactIndex i) := by
    unfold normalized
    change μ * (g (contactIndex i) / μ) = g (contactIndex i)
    rw [mul_comm, div_mul_cancel₀ _ hμ.ne']
  refine ⟨hμ, fun i => div_nonneg (hn _) hμ.le, ?_, ?_⟩
  · intro p
    calc
      g p = μ * exceptional p + ∑ i, g (contactIndex i) * ordinary i p :=
        gap_coordinates g hg p
      _ = μ * (exceptional p + ∑ i, normalized g i * ordinary i p) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_assoc, hnorm]
  · apply (mul_lt_mul_iff_right₀ hμ).mp
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc, hnorm]
    rw [expectation_gap_coordinates (weight U) g hg] at hf
    change _ < μ * _
    rw [mul_neg]
    linarith only [hf]

/-- The zero permutations of a gap. -/
noncomputable def zeroPermutations (g : Fin 24 → ℝ) : Finset (Fin 24) := by
  classical
  exact Finset.univ.filter fun p => g p = 0

/-- The ordinary axes whose normalized coefficients are strictly positive. -/
noncomputable def positiveAxes (g : Fin 24 → ℝ) : Finset (Fin 13) := by
  classical
  exact Finset.univ.filter fun i => 0 < normalized g i

/-- At positive exceptional scale, the zero permutations and the positive axes count to thirteen. -/
theorem card_zeroPermutations_add_card_positiveAxes (g : Fin 24 → ℝ) (hg : g ∈ K)
    (hn : ∀ p, 0 ≤ g p) (hμ : 0 < exceptionalCoefficient g) :
    (zeroPermutations g).card + (positiveAxes g).card = 13 := by
  classical
  let zeroAxes : Finset (Fin 13) := Finset.univ.filter fun i => g (contactIndex i) = 0
  have hz (p : Fin 24) (hp : g p = 0) : exceptionalInt p = 0 := by
    have hs : 0 ≤ ∑ i, g (contactIndex i) * ordinary i p :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hn _) (ordinary_nonneg i p)
    have he := exceptional_nonneg p
    have hh := gap_coordinates g hg p
    rw [hp] at hh
    have hzero : exceptional p = 0 := by
      by_contra hnz
      have hpos := mul_pos hμ (he.lt_of_ne (Ne.symm hnz))
      linarith only [hh, hs, hpos]
    change (exceptionalInt p : ℝ) = 0 at hzero
    exact_mod_cast hzero
  have hall : zeroPermutations g = zeroAxes.image contactIndex := by
    ext p
    simp only [zeroPermutations, zeroAxes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := (exceptionalInt_zero_iff_contact p).mp (hz p hp)
      exact ⟨i, by simpa only [hi] using hp, hi⟩
    · rintro ⟨i, hi, rfl⟩
      exact hi
  rw [hall, Finset.card_image_of_injective _ contactIndex_injective]
  have hpos : positiveAxes g = Finset.univ.filter fun i => g (contactIndex i) ≠ 0 := by
    ext i
    simp only [positiveAxes, Finset.mem_filter, Finset.mem_univ, true_and, normalized,
      div_pos_iff_of_pos_right hμ]
    exact ⟨ne_of_gt, fun hi => (hn _).lt_of_ne hi.symm⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 13))) (fun i => g (contactIndex i) = 0)
  rw [← hpos] at hsplit
  change zeroAxes.card + (positiveAxes g).card = _ at hsplit
  simpa using hsplit

/-- At positive exceptional scale, seven zero permutations leave at most six positive axes. -/
theorem card_positiveAxes_le_six (g : Fin 24 → ℝ) (hg : g ∈ K) (hn : ∀ p, 0 ≤ g p)
    (hμ : 0 < exceptionalCoefficient g) (hseven : 7 ≤ (zeroPermutations g).card) :
    (positiveAxes g).card ≤ 6 := by
  have htotal := card_zeroPermutations_add_card_positiveAxes g hg hn hμ
  omega

/-- The strict budget and support count for any gap in the canonical exceptional branch. -/
theorem seven_contact_budget_of_gap (U : SpectralOrbit.Unitary4) (g : Fin 24 → ℝ) (hg : g ∈ K)
    (hn : ∀ p, 0 ≤ g p) (he : expectation (weight U) exceptional < 0)
    (hf : expectation (weight U) g < 0) (hseven : 7 ≤ (zeroPermutations g).card) :
    0 < exceptionalCoefficient g ∧
      (∀ i, 0 ≤ normalized g i) ∧
      (∀ p, g p = exceptionalCoefficient g *
        (exceptional p + ∑ i, normalized g i * ordinary i p)) ∧
      (∑ i, normalized g i * ordinaryCost (weight U) i) <
        -expectation (weight U) exceptional ∧
      (positiveAxes g).card ≤ 6 := by
  obtain ⟨hμ, hx, hdec, hcost⟩ := normalized_failure U g hg hn he hf
  exact ⟨hμ, hx, hdec, hcost, card_positiveAxes_le_six g hg hn hμ hseven⟩

/-- The matching gap of a complex rank-at-most-two score matrix belongs to the block space. -/
theorem rankTwo_gap_mem_K (A : Matrix (Fin 4) (Fin 4) ℂ) (hr : A.rank ≤ 2) (M : ℝ) :
    (fun p => M - (SpectralCubic.products A p).re) ∈ K := by
  refine ⟨fun i => M - (SpectralCubic.coordinates A i).re, ?_⟩
  change interpolate (fun i => M - (SpectralCubic.coordinates A i).re) =
    fun p => M - (SpectralCubic.products A p).re
  rw [← SpectralCubic.interpolate_coordinates_of_rank_le_two A hr]
  funext p
  fin_cases p <;> simp [interpolate, Complex.mul_re] <;> ring

/-- The real supporting gap at the twenty-four lifted H2 vertices. -/
noncomputable def liftedGap (c : Fin 4 → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (M : ℝ) (p : Fin 24) : ℝ :=
  M - f (DenseNodes.liftedVertex 0 1 2 c (permutation p))

theorem liftedGap_mem_K (c : Fin 4 → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (M : ℝ) :
    liftedGap c f M ∈ K := by
  obtain ⟨α, β, hf⟩ := SpectralContact.exists_coefficients f
  let L : Matrix (Fin 4) (Fin 2) ℂ := !![0, 1; 1, 1; α, β; 1, 0]
  let R : Matrix (Fin 2) (Fin 4) ℂ := fun i j => if i = 0 then 1 else c j
  have hr : (L * R).rank ≤ 2 := by
    have hh := (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
    simpa using hh
  have hp (p : Fin 24) : SpectralCubic.products (L * R) p = SpectralContact.value c α β p := by
    simp only [SpectralCubic.products, SpectralContact.value, Fin.prod_univ_four, Matrix.mul_apply,
      Fin.sum_univ_two]
    simp [L, R]
  have he : liftedGap c f M = fun p => M - (SpectralCubic.products (L * R) p).re := by
    funext p
    rw [hp, liftedGap, hf]
  rw [he]
  exact rankTwo_gap_mem_K _ hr M

/-- The signed support gap is the maximum height minus the expected score. -/
theorem expectation_liftedGap (U : SpectralOrbit.Unitary4) (c : Fin 4 → ℂ)
    (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (M : ℝ) :
    expectation (weight U) (liftedGap c f M) =
      M - ∑ σ : SpectralOrbit.Perm, weight U σ * f (DenseNodes.liftedVertex 0 1 2 c σ) := by
  let e := Equiv.ofBijective permutation permutation_bijective
  have h := Equiv.sum_comp e (fun σ => (M - f (DenseNodes.liftedVertex 0 1 2 c σ)) * weight U σ)
  have mass : (∑ σ, weight U σ) = 1 :=
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U
  calc
    _ = ∑ σ : SpectralOrbit.Perm, (M - f (DenseNodes.liftedVertex 0 1 2 c σ)) * weight U σ := h
    _ = _ := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mass, mul_one]
      congr 1
      exact Finset.sum_congr rfl fun σ _ => mul_comm _ _

/-- A strict support failure at seven contacts in the canonical negative exceptional branch. -/
theorem seven_contact_budget (U : SpectralOrbit.Unitary4) (c : Fin 4 → ℂ)
    (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (M : ℝ)
    (hmax : ∀ σ, f (DenseNodes.liftedVertex 0 1 2 c σ) ≤ M)
    (hneg : expectation (weight U) exceptional < 0)
    (hf : M < ∑ σ, weight U σ * f (DenseNodes.liftedVertex 0 1 2 c σ))
    (hseven : 7 ≤ (zeroPermutations (liftedGap c f M)).card) :
    let g := liftedGap c f M
    0 < exceptionalCoefficient g ∧
      (∀ i, 0 ≤ normalized g i) ∧
      (∀ p, g p = exceptionalCoefficient g *
        (exceptional p + ∑ i, normalized g i * ordinary i p)) ∧
      (∑ i, normalized g i * ordinaryCost (weight U) i) <
        -expectation (weight U) exceptional ∧
      (positiveAxes g).card ≤ 6 := by
  dsimp only
  let g := liftedGap c f M
  have hg : g ∈ K := liftedGap_mem_K c f M
  have hn (p : Fin 24) : 0 ≤ g p := sub_nonneg.mpr (hmax (permutation p))
  have he : expectation (weight U) g < 0 := by
    rw [show g = liftedGap c f M from rfl, expectation_liftedGap]
    exact sub_neg.mpr hf
  exact seven_contact_budget_of_gap U g hg hn hneg he hseven

private theorem image_eq_iff (I J : Finset (Fin 4)) (σ : SpectralOrbit.Perm) :
    I.image σ = J ↔ ∀ i, i ∈ I ↔ σ i ∈ J := by
  constructor
  · intro he i
    rw [← he]
    constructor
    · exact Finset.mem_image_of_mem σ
    · intro h
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
      exact σ.injective hji ▸ hj
  · intro h
    ext j
    obtain ⟨i, rfl⟩ := σ.surjective j
    rw [← h i]
    constructor
    · intro hm
      obtain ⟨k, hk, hki⟩ := Finset.mem_image.mp hm
      exact σ.injective hki ▸ hk
    · exact Finset.mem_image_of_mem σ

/-- Every unordered block indicator is the real product array of a two-row-type matrix. -/
theorem blockIndicator_mem_K (I J : Finset (Fin 4)) : blockIndicator I J ∈ K := by
  let L : Matrix (Fin 4) (Fin 2) ℝ :=
    fun i k => if (i ∈ I ↔ k = 0) then 1 else 0
  let R : Matrix (Fin 2) (Fin 4) ℝ :=
    fun k j => if (j ∈ J ↔ k = 0) then 1 else 0
  have hr : (L * R).rank ≤ 2 := by
    have h := (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
    simpa using h
  have hmask (i j : Fin 4) : (L * R) i j = if (i ∈ I ↔ j ∈ J) then 1 else 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ J <;>
      simp [L, R, hi, hj]
  refine ⟨SpectralCubic.coordinates (L * R), ?_⟩
  change interpolate (SpectralCubic.coordinates (L * R)) = blockIndicator I J
  rw [SpectralCubic.interpolate_coordinates_of_rank_le_two _ hr]
  funext p
  unfold SpectralCubic.products blockIndicator blockIndicatorInt
  by_cases he : I.image (permutation p) = J
  · have hm := (image_eq_iff I J _).mp he
    simp [he, hmask, hm]
  · have hm := mt (image_eq_iff I J _).mpr he
    obtain ⟨i, hi⟩ := not_forall.mp hm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hmask, if_neg hi]), if_neg he]
    norm_num

/-- The span generated by all functions testing an unordered row-to-column block. -/
def blockSpan : Submodule ℝ (Fin 24 → ℝ) :=
  Submodule.span ℝ (Set.range fun IJ : Finset (Fin 4) × Finset (Fin 4) => blockIndicator IJ.1 IJ.2)

private theorem block_mem_span (I J : Finset (Fin 4)) : blockIndicator I J ∈ blockSpan :=
  Submodule.subset_span ⟨(I, J), rfl⟩

private theorem exceptional_mem_span : exceptional ∈ blockSpan := by
  have h : (2 : ℝ) • exceptional = (∑ i : Fin 4, blockIndicator {i} {i}) +
      blockIndicator {0,1} {0,2} + blockIndicator {0,1} {1,3} -
      blockIndicator {0,2} {0,1} - blockIndicator {0,2} {2,3} := by
    funext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply,
      exceptional, blockIndicator]
    exact_mod_cast exceptionalInt_eq_blocks p
  have hm : (2 : ℝ) • exceptional ∈ blockSpan := by
    rw [h]
    exact blockSpan.sub_mem (blockSpan.sub_mem
      (blockSpan.add_mem (blockSpan.add_mem
        (blockSpan.sum_mem fun i _ => block_mem_span {i} {i}) (block_mem_span _ _))
          (block_mem_span _ _)) (block_mem_span _ _)) (block_mem_span _ _)
  have hmem := blockSpan.smul_mem (1 / 2 : ℝ) hm
  simpa [smul_smul] using hmem

/-- The coordinate space is the full span of the unordered block indicators. -/
theorem K_eq_blockSpan : K = blockSpan := by
  apply le_antisymm
  · intro g hg
    have h : g = exceptionalCoefficient g • exceptional + ∑ i, g (contactIndex i) • ordinary i := by
      funext p
      simpa [Finset.sum_apply] using gap_coordinates g hg p
    have hm (i : Fin 13) : ordinary i ∈ blockSpan := by
      have he : ordinary i = blockIndicator (blockSets i).1 (blockSets i).2 := by
        funext p
        simp [ordinary, blockIndicator, ordinaryInt_eq_blockIndicator]
      rw [he]
      exact block_mem_span _ _
    rw [h]
    exact blockSpan.add_mem (blockSpan.smul_mem _ exceptional_mem_span)
      (blockSpan.sum_mem fun i _ => blockSpan.smul_mem _ (hm i))
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨IJ, rfl⟩
    exact blockIndicator_mem_K IJ.1 IJ.2

end OMA.MDO4.BlockGapCoordinates
