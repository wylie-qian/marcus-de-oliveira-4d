import MDO4.PrincipalPairClosed
import MDO4.GaleNumeratorBudget

/-! Convert the finite support-code hypotheses to the exact unitary budgets. -/
namespace OMA.MDO4.PrincipalDenseCoded

open scoped BigOperators Matrix
open BlockGapCoordinates (ordinaryCost)
open BlockGapRelabel (Mat)
open BudgetSymmetry (BudgetOn)
open CanonicalContactNormalization (ray mean_ray)
open PrincipalPairClosed (RawGap rawGap_iff)
open SevenContactTarget (positiveSupport)
open SpectralOrbit (Unitary4)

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

theorem code_injective : Function.Injective code := by
  intro S T h
  apply Finset.map_injective reverseIndex
  simpa only [code_bitIndices] using congrArg (fun m : ℕ => m.bitIndices.toFinset) h

def Raw (codes : List ℕ) : Prop :=
  ∀ (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 → 0 < μ → (∀ i, 0 ≤ x i) → RawGap A M μ x →
    (∑ s, ray s * weight V s) < 0 → code (positiveSupport x) ∈ codes →
    -(∑ s, ray s * weight V s) ≤ ∑ i, x i * ordinaryCost (weight V) i

theorem use_budget {S : Finset (Fin 13)} (hb : BudgetOn S)
    (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i) (hg : RawGap A M μ x)
    (hn : (∑ s, ray s * weight V s) < 0) (hs : code (positiveSupport x) = code S) :
    -(∑ s, ray s * weight V s) ≤ ∑ i, x i * ordinaryCost (weight V) i := by
  rw [← mean_ray V] at hn ⊢
  exact hb V A M μ x hA hμ hx ((rawGap_iff A M μ x).mp hg) (code_injective hs) hn

end OMA.MDO4.PrincipalDenseCoded
