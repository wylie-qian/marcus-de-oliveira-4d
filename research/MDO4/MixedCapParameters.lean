import MDO4.MixedCapCosts
import MDO4.SixChamberProjection
import MDO4.PrincipalNumerator
import MDO4.SixSectionData

/-! Principal compression and the two genuine cost points for section 22. -/
namespace OMA.MDO4.MixedCapParameters

open MixedCapCosts (Budget first second FirstSigns SecondSigns)
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open BudgetSymmetry (stabilizerUnitary)
open SixChamberProjection (projected projected_budget)

def axes := SixSectionData.axes 22
def keep : Fin 5 ↪ Fin 6 := ⟨![0,1,2,3,4],by decide +kernel⟩
def keepFirst : Fin 5 ↪ Fin 6 := ⟨![0,2,3,4,5],by decide +kernel⟩
def keepSecond : Fin 5 ↪ Fin 6 := ⟨![1,2,3,4,5],by decide +kernel⟩

noncomputable def slack (x : Fin 6 → ℝ) := 1-x 0*x 1
noncomputable def normalized (x : Fin 6 → ℝ) (i : Fin 6) :=
  if i = 0 then x 0 else x i/slack x

def firstPoint (z : Fin 6 → ℝ) : Fin 5 → ℝ := ![z 0,z 2,z 3,z 4,z 5]
def secondPoint (b : ℝ) (z : Fin 6 → ℝ) : Fin 5 → ℝ := ![b,z 2,z 3,z 4,z 5]

abbrev reducedUnitary (U : Unitary4) := stabilizerUnitary 0 U

structure Projection (U : Unitary4) (x : Fin 6 → ℝ) : Prop where
  coordinates : PrincipalNumerator.Coordinates (x ∘ keep) (normalized x ∘ keep) (slack x)
  nonneg : ∀ i, 0 ≤ normalized x i
  first_budget : Budget (reducedUnitary U) first (firstPoint (normalized x))
  second_budget : Budget (reducedUnitary U) second (secondPoint (x 1) (normalized x))

theorem projection (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : Budget U axes x) : Projection U x := by
  obtain ⟨hu,hA,hcostA⟩ := projected_budget U axes 0 1 (by decide) (by decide +kernel) x hx hc
  obtain ⟨_,hB,hcostB⟩ := projected_budget U axes 1 0 (by decide) (by decide +kernel) x hx hc
  rw [mul_comm (x 1) (x 0)] at hB hcostB
  have H : 0 < slack x := hu
  have hpos (i : Fin 6) : 0 ≤ normalized x i := by
    unfold normalized
    split
    · exact hx 0
    · exact div_nonneg (hx i) H.le
  have hd : slack x*(1+normalized x 0*normalized x 1) = 1 := by
    change slack x*(1+x 0*(x 1/slack x))=1
    field_simp [H.ne']
    dsimp only [slack]
    ring
  have heA : projected axes 1 x (slack x) ∘ keepFirst = firstPoint (normalized x) := by
    funext i
    fin_cases i <;> rfl
  have heB : projected axes 0 x (slack x) ∘ keepSecond = secondPoint (x 1) (normalized x) := by
    funext i
    fin_cases i <;> rfl
  refine ⟨⟨H,rfl,?_,hd⟩,hpos,?_,?_⟩
  · intro i hi
    have hkeep : keep i ≠ 0 := by
      intro h
      exact hi (keep.injective (show keep i=keep 0 from h))
    change x (keep i) = slack x*normalized x (keep i)
    rw [normalized,if_neg hkeep]
    field_simp [H.ne']
  · rw [← heA]
    exact SectionEmbedding.restrict_budget U 0 first axes keepFirst (by decide +kernel) _ hA hcostA
  · rw [← heB]
    exact SectionEmbedding.restrict_budget U 0 second axes keepSecond (by decide +kernel) _ hB hcostB

theorem first_nonneg {x : Fin 6 → ℝ} (hx : ∀ i, 0 ≤ x i) (i : Fin 5) : 0 ≤ firstPoint x i := by
  fin_cases i <;> exact hx _

theorem second_nonneg {x : Fin 6 → ℝ} {b : ℝ} (hb : 0 ≤ b) (hx : ∀ i, 0 ≤ x i)
    (i : Fin 5) : 0 ≤ secondPoint b x i := by
  fin_cases i <;> first | exact hb | exact hx _

theorem budget_after_zero (U : Unitary4) (a : Fin 5 ↪ Fin 13) (z : Fin 5 → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hc : Budget U a z) : Budget U a (Function.update z 4 0) := by
  apply lt_of_le_of_lt _ hc
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (ordinaryCost_nonneg U _)
  by_cases hi : i=4
  · subst i
    simpa only [Function.update_self] using hz 4
  · rw [Function.update_of_ne hi]

theorem first_low_signs (U : Unitary4) (x : Fin 6 → ℝ) (p : Projection U x) :
    let z := normalized x ∘ keep
    FirstSigns ![z 0,z 2,z 3,z 4,0] := by
  let y := firstPoint (normalized x)
  have hy : ∀ i, 0 ≤ y i := first_nonneg p.nonneg
  have hy' (i : Fin 5) : 0 ≤ Function.update y 4 0 i := by
    by_cases h : i=4
    · subst i
      simp
    · simpa only [Function.update_of_ne h] using hy i
  have hs := MixedCapCosts.first_signs (reducedUnitary U) (Function.update y 4 0) hy'
    (budget_after_zero _ _ y hy p.first_budget)
  have he : Function.update y 4 0 = (![(normalized x) 0,(normalized x) 2,(normalized x) 3,(normalized x) 4,0] : Fin 5 → ℝ) := by
    funext i
    fin_cases i <;> rfl
  rw [he] at hs
  exact hs

end OMA.MDO4.MixedCapParameters
