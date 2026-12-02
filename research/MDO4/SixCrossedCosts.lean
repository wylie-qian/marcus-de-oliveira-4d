import MDO4.CanonicalCFFBudget
import MDO4.SixDisjointCosts

/-! Ordinary and shifted CFF generators on an arbitrary physically embedded support. -/
namespace OMA.MDO4.SixCrossedCosts

open scoped BigOperators
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open CanonicalMatrixBudget (canonicalObstruction unitary_dcf)
open SixDisjointCosts (shiftedFactor spectral_pos_of_crossed)
open FiveChamberCosts (crossed)

noncomputable section

private abbrev cost (U : Unitary4) := ordinaryCost (weight U)
private abbrev limit (U : Unitary4) := -expectation (weight U) exceptional

theorem clip_pos (U : Unitary4) (spectral : Bool) {a b f g : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hc : a*cost U 0+b*cost U 3+f*cost U 9+g*cost U 11 < limit U) :
    0 < shiftedFactor spectral b f (g+a) := by
  let A := Real.sqrt (cost U 0)
  let Y := Real.sqrt (cost U 3)
  let F := Real.sqrt (cost U 9)
  let H := Real.sqrt (cost U 11)
  let T := min H A
  let τ := canonicalObstruction (weight U)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hT : 0 ≤ T := le_min hH hA
  have hA2 : A^2 = cost U 0 := Real.sq_sqrt (ordinaryCost_nonneg U 0)
  have hY2 : Y^2 = cost U 3 := Real.sq_sqrt (ordinaryCost_nonneg U 3)
  have hF2 : F^2 = cost U 9 := Real.sq_sqrt (ordinaryCost_nonneg U 9)
  have hH2 : H^2 = cost U 11 := Real.sq_sqrt (ordinaryCost_nonneg U 11)
  have hmatrix : 2*τ ≤ Y^2+2*Y*(F+T)+2*F*T := by
    rcases le_total H A with ht | ht
    · rw [show T=H from min_eq_left ht, hY2]
      exact CanonicalCFFBudget.unitary_cff U
    · rw [show T=A from min_eq_right ht]
      have hdcf : τ ≤ A*(Y+F) := unitary_dcf U
      nlinarith only [hdcf,sq_nonneg Y,mul_nonneg hY hF]
  have hag : (g+a)*T^2 ≤ g*cost U 11+a*cost U 0 := by
    rw [← hA2, ← hH2]
    have hg' := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hT hH).2 (min_le_left _ _)) hg
    have ha' := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hT hA).2 (min_le_right _ _)) ha
    nlinarith only [hg',ha']
  have hclip : b*Y^2+f*F^2+(g+a)*T^2 < 2*τ := by
    rw [hY2,hF2]
    dsimp only [τ,canonicalObstruction]
    linarith only [hc,hag]
  have hp : 0 < crossed b f (g+a) := SpectralOrbit.crossed_pair_cost_pos hb hf (add_nonneg hg ha) hmatrix hclip
  cases spectral
  · exact hp
  · exact spectral_pos_of_crossed hb hf (add_nonneg hg ha) hp

def cffLabels : Fin 3 ↪ Fin 13 := ⟨![3,9,11], by decide +kernel⟩

def shiftedLabels : Fin 4 ↪ Fin 13 := ⟨![0,3,9,11], by decide +kernel⟩

open ContactOrbitData (axis)
open SectionEmbedding (restrict_budget)
open BudgetSymmetry (stabilizerUnitary)

theorem cff_pos {s : ℕ} (U : Unitary4) (spectral : Bool) (axes : Fin s ↪ Fin 13) (r : Fin 24)
    (f : Fin 3 ↪ Fin s) (hf : ∀ i, axis r (cffLabels i) = axes (f i))
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * cost U (axes i)) < limit U) :
    0 < shiftedFactor spectral (x (f 0)) (x (f 1)) (x (f 2)) := by
  have h := restrict_budget U r cffLabels axes f hf x hx hc
  rw [Fin.sum_univ_three] at h
  let V := stabilizerUnitary r U
  change x (f 0)*cost V 3+x (f 1)*cost V 9+x (f 2)*cost V 11 < limit V at h
  have h' := clip_pos V spectral (a := 0) (le_refl 0)
    (hx (f 0)) (hx (f 1)) (hx (f 2)) (by simpa only [zero_mul,zero_add] using h)
  simpa only [add_zero] using h'

theorem shifted_pos {s : ℕ} (U : Unitary4) (spectral : Bool) (axes : Fin s ↪ Fin 13) (r : Fin 24)
    (f : Fin 4 ↪ Fin s) (hf : ∀ i, axis r (shiftedLabels i) = axes (f i))
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * cost U (axes i)) < limit U) :
    0 < shiftedFactor spectral (x (f 1)) (x (f 2)) (x (f 3)+x (f 0)) := by
  have h := restrict_budget U r shiftedLabels axes f hf x hx hc
  rw [Fin.sum_univ_four] at h
  exact clip_pos (stabilizerUnitary r U) spectral (hx (f 0)) (hx (f 1)) (hx (f 2)) (hx (f 3)) h

end

end OMA.MDO4.SixCrossedCosts
