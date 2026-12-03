import MDO4.BlockGapCoordinates
import MDO4.GaleIndexedQuartic
import MDO4.GaleSpectralQuartic

/-! The indexed quartic on genuine matching scores and normalized integer gaps. -/
namespace OMA.MDO4.GaleIndexedGap

open scoped BigOperators
open Matrix SpectralCubic
open GaleIndexedQuartic (indexedQuartic indexedQuartic_eq_quartic)

theorem zero_on_scores (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2) :
    indexedQuartic (fun i => (coordinates A i).re) = 0 :=
  (indexedQuartic_eq_quartic _).trans (GaleSpectralQuartic.scoreQuartic_zero A hA)

theorem zero_on_scaled_gap (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2)
    (g : Fin 14 → ℝ) (m : ℝ) (hs : (fun i => (coordinates A i).re) = m • ones - g) :
    indexedQuartic ((cubic g/6) • ones - (quadratic g/2) • g) = 0 :=
  (indexedQuartic_eq_quartic _).trans (GaleSpectralQuartic.scaled_gap_zero A hA g m hs)

/-- Dividing the exceptional coefficient out of a gap preserves rank-two realizability. -/
theorem exists_normalized (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2)
    (M μ : ℝ) (hμ : μ ≠ 0) (g : Fin 14 → ℝ)
    (hg : ∀ j, M - (coordinates A j).re = μ*g j) :
    ∃ B : Matrix (Fin 4) (Fin 4) ℂ, B.rank ≤ 2 ∧
      (fun i => (coordinates B i).re) = (M/μ) • ones - g := by
  let B : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.diagonal (fun i : Fin 4 => if i = 0 then (↑(μ⁻¹) : ℂ) else 1) * A
  refine ⟨B, (Matrix.rank_mul_le_right _ _).trans hA, ?_⟩
  funext j
  have he : coordinates B j = (↑(μ⁻¹) : ℂ) * coordinates A j := by
    simp [B, coordinates, products, Matrix.diagonal_mul, Fin.prod_univ_four, mul_assoc]
  simp only [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one]
  field_simp [hμ]
  linarith only [hg j, mul_comm (g j) μ]

/-- The indexed height equation holds for the normalized gap in the canonical budget. -/
theorem normalized_zero (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2)
    (M μ : ℝ) (hμ : μ ≠ 0) (g : Fin 14 → ℝ)
    (hg : ∀ j, M - (coordinates A j).re = μ*g j) :
    indexedQuartic ((cubic g/6) • ones - (quadratic g/2) • g) = 0 := by
  obtain ⟨B,hB,he⟩ := exists_normalized A hA M μ hμ g hg
  exact zero_on_scaled_gap B hB g (M/μ) he

/-- Canonical block scores at a point of an integer section. -/
def gap {s : ℕ} (axes : Fin s → Fin 13) (x : Fin s → ℤ) (j : Fin 14) : ℤ :=
  let p := SpectralMatching.basisIndex j
  BlockGapCoordinates.exceptionalInt p + ∑ i, x i * BlockGapCoordinates.ordinaryInt (axes i) p

/-- Direct cross-product comparison using the original cubic and the geometric index table. -/
def ExactValue (g : Fin 14 → ℤ) (v : ℤ) : Prop :=
  let K := quadratic g
  let H := cubic g
  let k := K / 2
  let h := H / 6
  let y := fun i => h - k*g i
  let d := 12*k^6*GaleMatchingCoordinates.extend y 2
  2*k = K ∧ 6*h = H ∧ d ≠ 0 ∧ indexedQuartic y = d*v

instance (g : Fin 14 → ℤ) (v : ℤ) : Decidable (ExactValue g v) := by
  unfold ExactValue
  infer_instance

set_option maxRecDepth 96000 in
set_option maxHeartbeats 0 in
/-- The original cubic and the geometric index table give a negative signed value on
the integer point (1,2,3,4,5,6) of six-axis row 88. -/
theorem row88_orientation :
    ExactValue (gap (s := 6) ![0,7,8,9,11,12] ![1,2,3,4,5,6]) (-2052864) := by
  decide +kernel

end OMA.MDO4.GaleIndexedGap
