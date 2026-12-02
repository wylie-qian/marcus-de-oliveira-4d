import MDO4.BlockGapRelabel

/-! A translation-invariant matching quadric excludes a strictly violating real centered limit. -/
namespace OMA.MDO4.CompactRealMatchingSupport

open scoped BigOperators Matrix Topology
open Filter Matrix
open BlockGapCoordinates (K exceptional exceptionalInt ordinaryInt expectation)
open BlockGapRelabel (Mat rankTwoGap relabelPerm relabelIndex relabelUnitary)
open RelaxedOrders (permutation)
open SpectralCubic (coordinates ones)
open SpectralMatching (basisIndex hessian)
open SpectralOrbit (Perm Unitary4)

private def projectionMatrix {R : Type*} [CommRing R] : Matrix (Fin 4) (Fin 14) R :=
  !![0,0,0,0,0,1,-1,0,0,0,0,0,0,0;
     1,-1,-1,1,1,-1,1,1,-1,0,1,0,-1,-1;
     0,0,0,0,0,0,0,1,-1,0,0,0,0,0;
     0,0,0,0,0,0,0,0,0,0,-1,0,0,1]

private def projections {R : Type*} [CommRing R] : (Fin 14 → R) →ₗ[R] (Fin 4 → R) :=
  projectionMatrix.mulVecLin

private theorem projections_ones {R : Type*} [CommRing R] : projections (ones : Fin 14 → R) = 0 := by
  ext i
  fin_cases i <;> simp [projections, projectionMatrix, mulVec, dotProduct, ones, SpectralMatching.sum14]

private theorem projections_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (z : Fin 14 → R) : projections (f ∘ z) = f ∘ projections z := by
  funext i
  fin_cases i <;>
    simp [projections, projectionMatrix, mulVec, dotProduct, SpectralMatching.sum14]

private def quad {R : Type*} [CommRing R] (z : Fin 14 → R) : R :=
  projections z 0 * projections z 1 + projections z 2 * projections z 3

private theorem quad_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (z : Fin 14 → R) : quad (f ∘ z) = f (quad z) := by
  simp only [quad, projections_map, Function.comp_apply, map_add, map_mul]

private theorem quad_neg {R : Type*} [CommRing R] (z : Fin 14 → R) : quad (-z) = quad z := by
  simp [quad]

private theorem quad_translate {R : Type*} [CommRing R] (z : Fin 14 → R) (a : R) :
    quad (fun i => z i - a) = quad z := by
  rw [show (fun i => z i - a) = z - a • ones by
    funext i
    simp [ones]]
  simp [quad, projections_ones]

private theorem quad_hessian (z : Fin 14 → ℂ) :
    2 * quad z = (hessian z *ᵥ z) 0 + (hessian z *ᵥ z) 1 := by
  simp [quad, projections, projectionMatrix, hessian, mulVec, dotProduct, SpectralMatching.sum14]
  ring

private theorem quad_coordinates (A : Mat) (hA : A.rank ≤ 2) : quad (coordinates A) = 0 := by
  have h := quad_hessian (coordinates A)
  rw [SpectralCubic.hessian_coordinates_of_rank_le_two A hA] at h
  simpa using h

private theorem continuous_quad : Continuous (quad : (Fin 14 → ℂ) → ℂ) := by
  have h (i : Fin 4) : Continuous (fun z : Fin 14 → ℂ => projections z i) :=
    (continuous_apply i).comp (projections : (Fin 14 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)).continuous_of_finiteDimensional
  exact ((h 0).mul (h 1)).add ((h 2).mul (h 3))

private def blockDirection (i : Fin 13) (j : Fin 14) : ℤ := ordinaryInt i (basisIndex j)

private def blockProjection : Fin 13 → Fin 4 → ℤ :=
  ![0,0,0,![0,1,0,0],0,![1,0,0,0],![1,1,1,-1],
    ![0,1,0,-1],0,0,![1,0,0,-1],![0,0,-1,0],0]

private theorem projected_exceptional :
    projections (exceptionalInt ∘ basisIndex) = ![1,1,0,-1] := by
  decide +kernel

private theorem projected_block : ∀ i : Fin 13, projections (blockDirection i) = blockProjection i := by
  decide +kernel

private theorem projected_gap (μ : ℝ) (x : Fin 13 → ℝ) :
    projections (μ • (Int.castRingHom ℝ ∘ exceptionalInt ∘ basisIndex) +
      ∑ i, x i • (Int.castRingHom ℝ ∘ blockDirection i)) =
      ![μ+x 5+x 6+x 10, μ+x 3+x 6+x 7, x 6-x 11, -μ-x 6-x 7-x 10] := by
  simp_rw [map_add, map_sum, map_smul, projections_map, projected_exceptional, projected_block]
  funext i
  fin_cases i <;>
    simp [blockProjection, Fin.sum_univ_succ, smul_eq_mul] <;> ring

/-- Nonnegative ordinary coefficients and positive exceptional scale make the quadric positive. -/
private theorem quad_pos_of_canonical_gap (g : Fin 24 → ℝ) (hg : g ∈ K) (hn : ∀ p, 0 ≤ g p)
    (hμ : 0 < BlockGapCoordinates.exceptionalCoefficient g) : 0 < quad (g ∘ basisIndex) := by
  let μ := BlockGapCoordinates.exceptionalCoefficient g
  let x := fun i => g (BlockGapCoordinates.contactIndex i)
  have hx (i : Fin 13) : 0 ≤ x i := hn _
  have he : g ∘ basisIndex = μ • (Int.castRingHom ℝ ∘ exceptionalInt ∘ basisIndex) +
      ∑ i, x i • (Int.castRingHom ℝ ∘ blockDirection i) := by
    funext j
    simpa [μ, x, blockDirection, exceptional, BlockGapCoordinates.ordinary,
      Finset.sum_apply] using BlockGapCoordinates.gap_coordinates g hg (basisIndex j)
  change 0 < μ at hμ
  have hproj := projected_gap μ x
  rw [quad, he, hproj]
  change 0 < (μ+x 5+x 6+x 10)*(μ+x 3+x 6+x 7)+(x 6-x 11)*(-μ-x 6-x 7-x 10)
  have factor :
      (μ+x 5+x 6+x 10)*(μ+x 3+x 6+x 7)+(x 6-x 11)*(-μ-x 6-x 7-x 10) =
        (μ+x 5+x 10)*(μ+x 3+x 7) + x 6*(μ+x 3+x 5) + x 11*(μ+x 6+x 7+x 10) := by ring
  rw [factor]
  have h3 := hx 3
  have h5 := hx 5
  have h6 := hx 6
  have h7 := hx 7
  have h10 := hx 10
  have h11 := hx 11
  positivity

private def matching (A : Mat) (p : Perm) : ℂ := ∏ i, A i (p i)

private theorem limit_gap_mem {ι : Type*} {L : Filter ι} [L.NeBot]
    (A : ι → Mat) (hA : ∀ t, (A t).rank ≤ 2) (p : Perm) (v : Perm → ℝ)
    (hv : ∀ s, Tendsto (fun t => matching (A t) s - matching (A t) p) L (𝓝 (v s : ℂ)))
    (row col : Perm) :
    (fun j => -v (relabelPerm row col (permutation j))) ∈ K := by
  let B t := (A t).submatrix row col
  let g t := rankTwoGap (B t) (matching (A t) p).re
  have hB (t : ι) : (B t).rank ≤ 2 := by
    simpa only [B, Matrix.rank_submatrix] using hA t
  have hlim : Tendsto g L (𝓝 (fun j => -v (relabelPerm row col (permutation j)))) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have h := (Complex.continuous_re.tendsto _).comp (hv (relabelPerm row col (permutation j)))
    simp only [Function.comp_def, Complex.sub_re, Complex.ofReal_re] at h
    convert h.neg using 1
    funext t
    change (matching (A t) p).re - (matching (B t) (permutation j)).re = _
    rw [show matching (B t) (permutation j) = matching (A t) (relabelPerm row col (permutation j)) from
      BlockGapRelabel.prod_submatrix (A t) row col (permutation j)]
    ring
  exact (Submodule.closed_of_finiteDimensional K).mem_of_tendsto hlim
    (Eventually.of_forall fun t => BlockGapCoordinates.rankTwo_gap_mem_K _ (hB t) _)

private theorem limit_quad_zero {ι : Type*} {L : Filter ι} [L.NeBot]
    (A : ι → Mat) (hA : ∀ t, (A t).rank ≤ 2) (p : Perm) (v : Perm → ℝ)
    (hv : ∀ s, Tendsto (fun t => matching (A t) s - matching (A t) p) L (𝓝 (v s : ℂ)))
    (row col : Perm) : quad (fun j => -v (relabelPerm row col (permutation (basisIndex j)))) = 0 := by
  let B t := (A t).submatrix row col
  let h (t : ι) (j : Fin 14) := coordinates (B t) j - matching (A t) p
  let x (j : Fin 14) := v (relabelPerm row col (permutation (basisIndex j)))
  have hh : Tendsto h L (𝓝 (Complex.ofRealHom ∘ x)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    change Tendsto _ L (𝓝 (x j : ℂ))
    simpa only [h, B, x, coordinates, SpectralCubic.products,
      BlockGapRelabel.prod_submatrix, matching]
      using hv (relabelPerm row col (permutation (basisIndex j)))
  have hz (t : ι) : quad (h t) = 0 := by
    rw [quad_translate]
    apply quad_coordinates
    simpa only [B, Matrix.rank_submatrix] using hA t
  have hzero : quad (Complex.ofRealHom ∘ x) = 0 :=
    tendsto_nhds_unique (continuous_quad.continuousAt.tendsto.comp hh)
      (by simpa only [Function.comp_def, hz] using (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℂ)) L (𝓝 0)))
  change quad (-x) = 0
  rw [quad_neg]
  rw [quad_map] at hzero
  exact Complex.ofReal_injective (by simpa using hzero)

/-- The centered limit of rank-two products obeys the real support inequality.
The products themselves need not have a finite limit. -/
theorem centered_limit_nonpositive {ι : Type*} {L : Filter ι} [L.NeBot]
    (U : Unitary4) (A : ι → Mat) (hA : ∀ t, (A t).rank ≤ 2) (p : Perm)
    (v : Perm → ℝ) (hn : ∀ s, v s ≤ 0)
    (hv : ∀ s, Tendsto (fun t => (∏ i, A t i (s i)) - (∏ i, A t i (p i))) L (𝓝 (v s : ℂ))) :
    (∑ s, weight U s * v s) ≤ 0 := by
  by_contra! hp
  let g (j : Fin 24) := -v (permutation j)
  have hg : g ∈ K := by
    simpa only [g, relabelPerm, Equiv.coe_fn_mk, inv_one, one_mul, mul_one] using
      limit_gap_mem A hA p v hv 1 1
  have hs : expectation (weight U) g = -(∑ s, weight U s * v s) := by
    change (∑ j, -v (permutation j) * weight U (permutation j)) = _
    have hsum := Equiv.sum_comp BlockGapRelabel.permutationEquiv
      (fun s => -v s * weight U s)
    change (∑ j, -v (permutation j) * weight U (permutation j)) = _ at hsum
    rw [hsum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s _
    ring
  have hf : expectation (weight U) g < 0 := hs.symm ▸ neg_lt_zero.mpr hp
  obtain ⟨center, plus, hneg, _⟩ := CompactContactCone.exists_negative_exceptional U g hg
    (fun j => neg_nonneg.mpr (hn (permutation j))) hf
  obtain ⟨left, right, hlabels⟩ := CompactContactCone.movedExceptional_canonical_labels center plus
  let row := right
  let col := left⁻¹
  let e := relabelIndex row col
  let V := relabelUnitary row col U
  have hray : exceptional = (fun j => (CompactContactCone.movedExceptionalInt center plus j : ℝ)) ∘ e := by
    funext j
    have hj : permutation j = left * permutation (e j) * right := by
      rw [show e = relabelIndex row col from rfl, BlockGapRelabel.permutation_relabelIndex]
      change permutation j = left * (left⁻¹ * permutation j * right⁻¹) * right
      group
    change (exceptionalInt j : ℝ) = (CompactContactCone.movedExceptionalInt center plus (e j) : ℝ)
    exact_mod_cast (hlabels (e j) j hj).symm
  let G := g ∘ e
  have he : ∀ j, G j = -v (relabelPerm row col (permutation j)) := by
    intro j
    simp [G, g, e, BlockGapRelabel.permutation_relabelIndex]
  have hGe : G = fun j => -v (relabelPerm row col (permutation j)) := funext he
  have hGK : G ∈ K := hGe ▸ limit_gap_mem A hA p v hv row col
  have hGn (j) : 0 ≤ G j := by rw [he]; exact neg_nonneg.mpr (hn _)
  have hV : expectation (weight V) exceptional < 0 := by rwa [hray, BlockGapRelabel.expectation_relabel]
  have hVG : expectation (weight V) G < 0 := by
    change expectation (weight (relabelUnitary row col U)) (g ∘ relabelIndex row col) < 0
    rwa [BlockGapRelabel.expectation_relabel]
  have hμ := BlockGapCoordinates.exceptionalCoefficient_pos _ G hGK hGn
    (BlockGapCoordinates.ordinaryCost_nonneg V) hV hVG
  have hq := quad_pos_of_canonical_gap G hGK hGn hμ
  rw [hGe, show (fun j => -v (relabelPerm row col (permutation j))) ∘ basisIndex =
    (fun j => -v (relabelPerm row col (permutation (basisIndex j)))) from rfl,
    limit_quad_zero A hA p v hv row col] at hq
  exact (lt_irrefl 0) hq

end OMA.MDO4.CompactRealMatchingSupport
