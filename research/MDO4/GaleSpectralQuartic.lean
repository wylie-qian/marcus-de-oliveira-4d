import MDO4.GaleQuarticHeight
import MDO4.GaleScoreRectangle
import MDO4.GaleVolumeQuartic

/-! The complementary-minor quartic on the fourteen real matching scores. -/
namespace OMA.MDO4.GaleSpectralQuartic

open Matrix SpectralCubic
open PairedMatchingDiscriminant (Four pairedDiscriminant)
open GaleScoreRectangle (scoreRectangle)
open GaleVolumeQuartic (quartic)

/-- Each rectangle in the quartic uses all eight labels. -/
theorem quartic_congr_cover (t u : Four (Fin 8) → Four (Fin 8) → ℝ)
    (h : ∀ I J, Function.Surjective (Fin.append I J) → t I J = u I J) :
    quartic t = quartic u := by
  unfold quartic
  congr 1
  funext a b c d
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp (disch := decide +kernel) only [pairedDiscriminant, h]

/-- The octic in the real matching scores defined by the quartic in rectangles. -/
noncomputable def scoreQuartic (x : Fin 14 → ℝ) : ℝ := quartic (scoreRectangle x)

theorem scoreQuartic_smul (a : ℝ) (x : Fin 14 → ℝ) :
    scoreQuartic (a • x) = a^8 * scoreQuartic x := by
  have he : scoreRectangle (a • x) = fun I J => a^2 * scoreRectangle x I J := by
    funext I J
    exact GaleScoreRectangle.scoreRectangle_smul a x I J
  rw [scoreQuartic, he, GaleVolumeQuartic.quartic_scale, scoreQuartic]
  ring

/-- All 48 discriminants in the alternating sum come from the same rank-two matrix. -/
theorem scoreQuartic_zero (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2) :
    scoreQuartic (fun i => (coordinates A i).re) = 0 := by
  obtain ⟨P,hP⟩ := GaleScoreRectangle.exists_score_rectangles A hA rfl
  exact (quartic_congr_cover _ _ hP).trans (GaleVolumeQuartic.quartic_rectangle_zero P)

/-- Clear the common spectral height without dividing by the quadratic invariant. -/
theorem scaled_gap_zero (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2)
    (g : Fin 14 → ℝ) (m : ℝ) (hs : (fun i => (coordinates A i).re) = m • ones - g) :
    scoreQuartic ((cubic g/6) • ones - (quadratic g/2) • g) = 0 := by
  have hh := GaleQuarticHeight.height_of_rank_two A hA g m hs
  have he : (cubic g/6) • ones - (quadratic g/2) • g =
      (quadratic g/2) • (fun i => (coordinates A i).re) := by
    rw [hs, hh]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ones]
    ring
  rw [he, scoreQuartic_smul, scoreQuartic_zero A hA, mul_zero]

end OMA.MDO4.GaleSpectralQuartic
