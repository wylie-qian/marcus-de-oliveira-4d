import MDO4.BudgetSymmetry
import MDO4.CanonicalContactNormalization

/-! The intrinsic permutation budget and the finite-coordinate closed budget. -/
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

theorem rawClosed_of_budget {T : Finset (Fin 13)}
    (h : ∀ S, S ⊆ T → BudgetOn S) : RawClosed T := by
  intro V A M μ x hA hμ hx hg hn hs
  have hb := h _ hs V A M μ x hA hμ hx ((rawGap_iff ..).mp hg) rfl ((mean_ray V).symm ▸ hn)
  rwa [mean_ray] at hb

theorem budget_of_rawClosed {S T : Finset (Fin 13)} (h : RawClosed T) (hs : S ⊆ T) : BudgetOn S := by
  intro V A M μ x hA hμ hx hg hS hn
  rw [mean_ray]
  exact h V A M μ x hA hμ hx ((rawGap_iff ..).mpr hg) (mean_ray V ▸ hn) (hS ▸ hs)

end OMA.MDO4.PrincipalPairClosed
