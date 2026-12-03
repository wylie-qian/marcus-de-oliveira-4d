import MDO4.PrincipalCrossedCover
import MDO4.SectionSupportTable
import MDO4.SixSectionData

/-! Reuse the closed and full section certificates at the grouped support statements. -/
namespace OMA.MDO4.PrincipalCrossedGroups

open scoped BigOperators Matrix
open BlockGapCoordinates (ordinaryCost)
open BlockGapRelabel (Mat)
open BudgetSymmetry (BudgetOn)
open CanonicalContactNormalization (mean_ray ray)
open PrincipalCrossedCover (code code_injective closed_code_iff inClosed)
open PrincipalPairClosed (RawGap rawGap_iff)
open SectionSupportTable (activeSet)
open SevenContactTarget (positiveSupport)
open SixSectionData (axes)
open SpectralOrbit (Unitary4)

def rowCodes (rows : List (Fin 103)) : List ℕ :=
  rows.map fun j => code (activeSet (axes j))

theorem full_of_rows (rows : List (Fin 103))
    (check : ∀ j ∈ rows, BudgetOn (activeSet (axes j))) {S : Finset (Fin 13)}
    (hs : code S ∈ rowCodes rows) : BudgetOn S := by
  obtain ⟨j, hi, hj⟩ := List.mem_map.mp hs
  rw [← code_injective hj]
  exact check j hi

theorem closed_of_rows (rows : List (Fin 103))
    (check : ∀ j ∈ rows, ∀ T ⊆ activeSet (axes j), BudgetOn T)
    {S : Finset (Fin 13)} (hs : inClosed (code S) (rowCodes rows)) : BudgetOn S := by
  obtain ⟨m, hm, hsm⟩ := hs
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
  exact check j hj S ((closed_code_iff _ _).mp hsm)

def RawBudget (family : Finset (Fin 13) → Prop) : Prop :=
  ∀ (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 → 0 < μ → (∀ i, 0 ≤ x i) → RawGap A M μ x →
    (∑ s, ray s * weight V s) < 0 → family (positiveSupport x) →
    -(∑ s, ray s * weight V s) ≤ ∑ i, x i * ordinaryCost (weight V) i

theorem raw_of_budget (family : Finset (Fin 13) → Prop)
    (check : ∀ S, family S → BudgetOn S) : RawBudget family := by
  intro V A M μ x hA hμ hx hg hn hs
  have hb := check _ hs V A M μ x hA hμ hx ((rawGap_iff ..).mp hg) rfl ((mean_ray V).symm ▸ hn)
  rwa [mean_ray] at hb

end OMA.MDO4.PrincipalCrossedGroups
