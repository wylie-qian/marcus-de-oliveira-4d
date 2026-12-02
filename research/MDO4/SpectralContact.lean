import MDO4.SpectralFace
import MDO4.SpectralOrbit
import MDO4.RelaxedOrdersData
import MDO4.DenseNodes

/-! Support of the original lifted vertices for a labelled eleven-contact
pattern, for arbitrary unitary matrices, nodes and real functionals. -/

namespace OMA.MDO4.SpectralContact

open scoped BigOperators Matrix
open SpectralMatching SpectralFace SpectralOrbit
open RelaxedOrders (permutation)

set_option maxRecDepth 8000

/-- Lexicographic indices of the eleven permutations on the supporting plane. -/
def contacts : Finset (Fin 24) := {3, 7, 9, 10, 11, 12, 13, 17, 18, 20, 22}

private def obs : Fin 14 → Fin 24 := ![3, 7, 9, 10, 11, 12, 13, 17, 18, 20, 22, 1, 16, 23]

private def interpolate {K : Type*} [CommRing K] (v : Fin 14 → K) : Fin 24 → K :=
  ![-v 0 - v 1 + 2 * v 11 + v 12 + v 13 + v 4 + v 5 - 2 * v 7 - v 9,
    v 11,
    -v 1 + v 11 + v 13 + v 3 + v 5 - v 7 - v 9,
    v 0,
    -v 1 + v 11 + v 3 + v 8 - v 9,
    -v 1 + v 11 + v 12 + v 4 - v 7 + v 8 - v 9,
    -v 0 + v 10 + v 11 + v 4 + v 5 - v 7 - v 9,
    v 1,
    -v 0 - v 1 + v 10 + v 11 + v 2 + v 3 + v 5 - v 7 - v 9,
    v 2,
    v 3,
    v 4,
    v 5,
    v 6,
    -v 0 - v 1 + v 11 + v 12 + v 2 + v 5 - v 7,
    -v 0 - v 1 + v 11 + v 2 + v 6,
    v 12,
    v 7,
    v 8,
    -v 0 - v 1 + v 10 + v 11 + v 4 + v 6 - v 7 + v 8 - v 9,
    v 9,
    -v 0 - v 1 + v 11 + v 13 + v 4 + v 6 - v 7,
    v 10,
    v 13]

/-- The complex matching score at one of the twenty-four ordered vertices. -/
noncomputable def value (c : Fin 4 → ℂ) (α β : ℂ) (p : Fin 24) : ℂ :=
  let σ := permutation p
  c (σ 0) * (1 + c (σ 1)) * (α + β * c (σ 2))

set_option maxHeartbeats 3000000 in
private theorem interpolate_gap (c : Fin 4 → ℂ) (α β : ℂ) (M : ℝ) :
    let g := fun p => M - (value c α β p).re
    g = interpolate (fun j => g (obs j)) := by
  dsimp only
  funext p
  fin_cases p <;> simp [interpolate, value, obs, permutation, Complex.mul_re, Complex.add_re,
    Complex.mul_im, Complex.add_im] <;> ring

private theorem real_scores_basis (c : Fin 4 → ℂ) (α β : ℂ) :
    realScores c α β = fun i => (value c α β (basisIndex i)).re := by
  funext i
  fin_cases i <;> rfl

private theorem real_scores_scale (c : Fin 4 → ℂ) (α β : ℂ) (r : ℝ) :
    realScores c ((r : ℂ)*α) ((r : ℂ)*β) = fun i => r * realScores c α β i := by
  have hs : scores c ((r : ℂ)*α) ((r : ℂ)*β) = fun i => (r : ℂ) * scores c α β i := by
    funext i
    fin_cases i <;> simp [scores] <;> ring
  funext i
  simp [realScores, hs, Complex.mul_re]

/-- Convert a real-linear functional to the two complex coefficients in the matching model. -/
theorem exists_coefficients (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) :
    ∃ α β : ℂ, ∀ (c : Fin 4 → ℂ) (p : Fin 24),
        f (DenseNodes.liftedVertex 0 1 2 c (permutation p)) = (value c α β p).re := by
  refine ⟨⟨f (1,0), -f (Complex.I,0)⟩, ⟨f (0,1), -f (0,Complex.I)⟩, ?_⟩
  intro c p
  rw [← DenseNodes.coordinate_evals f]
  simp [DenseNodes.coordinate_apply, DenseNodes.liftedVertex, value, Complex.mul_re,
    Complex.add_re, Complex.mul_im, Complex.add_im]
  ring

private def exceptionalData : Fin 24 → ℤ := ![2, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0]
private def firstData : Fin 24 → ℤ := ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0]
private def secondData : Fin 24 → ℤ := ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1]

set_option maxHeartbeats 2000000 in
private theorem data_correct : ∀ p : Fin 24, exceptionalData p = exceptional (permutation p) ∧
    firstData p = principalIndicator 2 (permutation p) ∧ secondData p =
      principalIndicator 3 (permutation p) := by decide

private theorem permitted (μ ν ξ : ℝ) (p : Fin 24) :
    interpolate ![0,0,0,0,0,0,0,0,0,0,0,μ,ν,ξ] p =
      μ*(exceptionalData p : ℝ) + ν*(firstData p : ℝ) + ξ*(secondData p : ℝ) := by
  fin_cases p <;> simp [interpolate, exceptionalData, firstData, secondData]
  ring

private theorem basis_shape (t μ ν ξ : ℝ) (i : Fin 14) :
    t + μ*(exceptionalData (basisIndex i) : ℝ) + ν*(firstData (basisIndex i) : ℝ) +
      ξ*(secondData (basisIndex i) : ℝ) = faceShape t μ ν ξ i := by
  fin_cases i <;> simp [basisIndex, exceptionalData, firstData, secondData, faceShape] <;> ring

set_option maxHeartbeats 16000000 in
private theorem permutation_surjective : ∀ σ : Perm, ∃ p, permutation p = σ := by decide

/-- The eleven active permutations force the three-generator gap, with the
additional spectral identity whenever the exceptional coefficient is positive. -/
theorem eleven_contact_gap (c : Fin 4 → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (M : ℝ)
    (hmax : ∀ σ, f (DenseNodes.liftedVertex 0 1 2 c σ) ≤ M)
    (hactive : ∀ p ∈ contacts, f (DenseNodes.liftedVertex 0 1 2 c (permutation p)) = M) :
    ∃ μ ν ξ : ℝ, 0 ≤ μ ∧ 0 ≤ ν ∧ 0 ≤ ξ ∧ (0 < μ → ν*ξ = μ^2) ∧
      ∀ σ, M - f (DenseNodes.liftedVertex 0 1 2 c σ) =
        μ*(exceptional σ : ℝ) + ν*(principalIndicator 2 σ : ℝ) + ξ*(principalIndicator 3 σ : ℝ) := by
  obtain ⟨α, β, hc⟩ := exists_coefficients f
  let g := fun p => M - (value c α β p).re
  have hg (p) : 0 ≤ g p := by simpa only [g, ← hc c, sub_nonneg] using hmax (permutation p)
  have hz (p) (hp : p ∈ contacts) : g p = 0 := by
    change M - (value c α β p).re = 0
    rw [← hc, hactive p hp, sub_self]
  have hd : (fun j => g (obs j)) = ![0,0,0,0,0,0,0,0,0,0,0,g 1,g 16,g 23] := by
    funext j
    fin_cases j <;> first | rfl | exact hz _ (by decide)
  have hrep : ∀ p, g p = g 1*(exceptionalData p : ℝ) + g 16*(firstData p : ℝ) +
      g 23*(secondData p : ℝ) := by
    have he : g = interpolate (fun j => g (obs j)) := interpolate_gap c α β M
    rw [hd] at he
    intro p
    exact (congrFun he p).trans (permitted _ _ _ p)
  refine ⟨g 1, g 16, g 23, hg _, hg _, hg _, ?_, ?_⟩
  · intro hpos
    let r := -(g 1)⁻¹
    let a := g 16 / g 1
    let b := g 23 / g 1
    have hs : realScores c ((r : ℂ)*α) ((r : ℂ)*β) = faceShape (r*M) 1 a b := by
      rw [real_scores_scale, real_scores_basis]
      funext i
      have hi := hrep (basisIndex i)
      change M - (value c α β (basisIndex i)).re = _ at hi
      rw [← basis_shape]
      dsimp only
      simp only [r, a, b]
      field_simp [ne_of_gt hpos]
      linear_combination hi
    have hprod := normalized_face_rigidity c ((r : ℂ)*α) ((r : ℂ)*β) (r*M) a b
      (div_nonneg (hg 16) hpos.le) (div_nonneg (hg 23) hpos.le) hs
    dsimp only [a,b] at hprod
    field_simp [ne_of_gt hpos] at hprod
    nlinarith only [hprod]
  · intro σ
    obtain ⟨p, rfl⟩ := permutation_surjective σ
    rw [hc]
    exact (hrep p).trans (by rw [(data_correct p).1, (data_correct p).2.1, (data_correct p).2.2])

/-- The H2 support inequality on the eleven-contact face holds for every
four-dimensional unitary and arbitrary complex nodes and real-linear functional. -/
theorem eleven_contact_support (U : Unitary4) (c : Fin 4 → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (M : ℝ)
    (hmax : ∀ σ, f (DenseNodes.liftedVertex 0 1 2 c σ) ≤ M)
    (hactive : ∀ p ∈ contacts, f (DenseNodes.liftedVertex 0 1 2 c (permutation p)) = M) :
    (∑ σ, weight U σ * f (DenseNodes.liftedVertex 0 1 2 c σ)) ≤ M := by
  obtain ⟨μ, ν, ξ, hm, ha, hb, hs, hg⟩ := eleven_contact_gap c f M hmax hactive
  have hprod : μ^2 ≤ ν*ξ := by
    rcases hm.eq_or_lt with hh | hh
    · rw [← hh]
      simpa using mul_nonneg ha hb
    · exact (hs hh).symm.le
  have h := gap_nonnegative U _ μ ν ξ hm ha hb hprod hg
  have mass : (∑ σ, weight U σ) = 1 :=
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U
  simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mass, one_mul, sub_nonneg] using h

end OMA.MDO4.SpectralContact
