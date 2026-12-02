import MDO4.OrdinaryPairBudget
import MDO4.MixedPairFlags

/-! Spectral exclusion for the principal and singleton pair and one crossed-pair orbit. -/
namespace OMA.MDO4.BudgetPrincipalMixed

open Matrix SpectralMatching SpectralCubic OrdinaryPairBudget MixedPairFlags
open BudgetSymmetry (BudgetOn)
open BlockGapCoordinates (exceptional exceptionalInt ordinary ordinaryInt)

set_option maxRecDepth 8000
set_option maxHeartbeats 4500000

private def g3 (x y : ℝ) : Vec := ![2+x+y,1+x+y,1+y,1+y,y,1+x,x,0,0,0,1,0,0,0]
private def g7 (x y : ℝ) : Vec := ![2+x,1+x,1+y,1+y,0,1+x,x,0,0,0,1+y,y,0,0]

private def referenceZ : VZ := ![2,1,1,1,0,1,0,0,0,0,1,0,0,0]
private def principalZ : VZ := ![1,1,0,0,0,1,1,0,0,0,0,0,0,0]
private def singletonZ : VZ := ![1,1,1,1,1,0,0,0,0,0,0,0,0,0]
private def crossedZ : VZ := ![0,0,1,1,0,0,0,0,0,0,1,1,0,0]

private theorem matching_rows : ∀ i, exceptionalInt (basisIndex i) = referenceZ i ∧
    ordinaryInt 0 (basisIndex i) = principalZ i ∧ ordinaryInt 3 (basisIndex i) = singletonZ i ∧
    ordinaryInt 7 (basisIndex i) = crossedZ i := by decide +kernel

private theorem pair_three (x y : ℝ) : pairGap 0 3 x y = g3 x y := by
  funext s
  obtain ⟨he,hp,hs,_⟩ := matching_rows s
  simp only [pairGap, exceptional, ordinary, he, hp, hs]
  fin_cases s <;> norm_num [referenceZ, principalZ, singletonZ, g3]

private theorem pair_seven (x y : ℝ) : pairGap 0 7 x y = g7 x y := by
  funext s
  obtain ⟨he,hp,_,hf⟩ := matching_rows s
  simp only [pairGap, exceptional, ordinary, he, hp, hf]
  fin_cases s <;> norm_num [referenceZ, principalZ, crossedZ, g7]

private theorem invariants_three (x y : ℝ) :
    quadratic (g3 x y) = 2 ∧ cubic (g3 x y) = 6*(1+y) := by
  constructor <;> simp [quadratic, cubic, polar, g3, hessian, ones, mulVec, dotProduct, sum14] <;> ring

private theorem invariants_seven (x y : ℝ) :
    quadratic (g7 x y) = 2*(1+y) ∧ cubic (g7 x y) = 6*(1+y) := by
  constructor <;> simp [quadratic, cubic, polar, g7, hessian, ones, mulVec, dotProduct, sum14] <;> ring

private theorem forced_three (x y : ℝ) : (1+y) • ones - g3 x y =
    castV atReference + x • castV atPrincipal + y • castV other3 := by
  funext i
  fin_cases i <;> norm_num [ones, g3, castV, atReference, atPrincipal, other3] <;> ring

private theorem forced_seven (x y : ℝ) : (1 : ℝ) • ones - g7 x y =
    castV atReference + x • castV atPrincipal + y • castV other7 := by
  funext i
  fin_cases i <;> norm_num [ones, g7, castV, atReference, atPrincipal, other7] <;> ring

/-- The principal block 2143 and singleton block 1423 pass on the entire closed orthant. -/
theorem budgetOn_principal_singleton {S : Finset (Fin 13)} (hS : S ⊆ {0,3}) : BudgetOn S := by
  apply budgetOn_of_pair_nonsingular (by decide : (0 : Fin 13) ≠ 3) _ hS
  intro x y m hx hy hc
  rw [pair_three] at hc ⊢
  obtain ⟨hk,hp⟩ := invariants_three x y
  rw [hk,hp] at hc
  have hm : m = 1+y := by linarith
  rw [hm, forced_three]
  exact nonsingular3 x y hx hy

/-- The principal block 2143 and crossed block 3142 pass on the entire closed orthant. -/
theorem budgetOn_principal_crossed {S : Finset (Fin 13)} (hS : S ⊆ {0,7}) : BudgetOn S := by
  apply budgetOn_of_pair_nonsingular (by decide : (0 : Fin 13) ≠ 7) _ hS
  intro x y m hx hy hc
  rw [pair_seven] at hc ⊢
  obtain ⟨hk,hp⟩ := invariants_seven x y
  rw [hk,hp] at hc
  have hprod : (m-1)*(1+y) = 0 := by linarith only [hc]
  have hm : m = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (by linarith))
  rw [hm, forced_seven]
  exact nonsingular7 x y hx hy

end OMA.MDO4.BudgetPrincipalMixed
