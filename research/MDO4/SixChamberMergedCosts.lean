import MDO4.FiveChamberGenerators
import MDO4.FiveFractionalBudget

/-! The merged singleton and shifted CCF generators on a larger support. -/

namespace OMA.MDO4.SixChamberMergedCosts

open scoped BigOperators Matrix
open SectionExpression (Expr)
open FiveChamberCertificate (constant coordinate sub)
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open BudgetSymmetry (stabilizerUnitary)

variable {s : ℕ}

def labels : Fin 4 ↪ Fin 13 := ⟨![0,3,4,9], by decide +kernel⟩

def merged (f : Fin 4 → Fin s) : Expr s :=
  let s := .add (coordinate (f 1)) (coordinate (f 2))
  let d := coordinate (f 3)
  sub (.add s d) (.mul (.mul (coordinate (f 0)) s) d)

def shifted (flip : Bool) (f : Fin 4 → Fin s) : Expr s :=
  let a := coordinate (f 0)
  let b := coordinate (f (if flip then 2 else 1))
  let c := coordinate (f (if flip then 1 else 2))
  let e := coordinate (f 3)
  let one := constant 1
  .add (.mul (.add one b) (.add one (.add c a))) (.mul e (sub one (.mul b (.add c a))))

private theorem restrict_cost (U : Unitary4) (axes : Fin s ↪ Fin 13) (r : Fin 24)
    (f : Fin 4 ↪ Fin s) (hmap : ∀ i, ContactOrbitData.axis r (labels i) = axes (f i))
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    let V := stabilizerUnitary r U
    x (f 0)*ordinaryCost (weight V) 0+x (f 1)*ordinaryCost (weight V) 3+
      x (f 2)*ordinaryCost (weight V) 4+x (f 3)*ordinaryCost (weight V) 9 <
        -expectation (weight V) exceptional := by
  have h := SectionEmbedding.restrict_budget U r labels axes f hmap x hx hc
  rw [Fin.sum_univ_four] at h
  exact h

theorem merged_nonneg (U : Unitary4) (axes : Fin s ↪ Fin 13) (r : Fin 24)
    (f : Fin 4 ↪ Fin s) (hmap : ∀ i, ContactOrbitData.axis r (labels i) = axes (f i))
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    0 ≤ (merged f).value x := by
  have h := restrict_cost U axes r f hmap x hx hc
  have hp := FiveFractionalBudget.merged_nonneg (stabilizerUnitary r U) 2
    (hx (f 0)) (hx (f 1)) (hx (f 2)) (hx (f 3)) (le_refl (0 : ℝ))
    (by simpa only [zero_mul, add_zero] using h)
  simpa [merged, Expr.value, FiveChamberCosts.joint] using hp

theorem shifted_pos (U : Unitary4) (flip : Bool) (axes : Fin s ↪ Fin 13) (r : Fin 24)
    (f : Fin 4 ↪ Fin s) (hmap : ∀ i, ContactOrbitData.axis r (labels i) = axes (f i))
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    0 < (shifted flip f).value x := by
  have h := restrict_cost U axes r f hmap x hx hc
  obtain ⟨h₁,h₂⟩ := FiveFractionalBudget.shifted_pos (stabilizerUnitary r U)
    (hx (f 0)) (hx (f 1)) (hx (f 2)) (hx (f 3)) (le_refl (0 : ℝ))
    (by simpa only [zero_mul, add_zero] using h)
  cases flip
  · simpa [shifted, Expr.value, FiveChamberCosts.crossed] using h₁
  · simpa [shifted, Expr.value, FiveChamberCosts.crossed] using h₂

end OMA.MDO4.SixChamberMergedCosts
