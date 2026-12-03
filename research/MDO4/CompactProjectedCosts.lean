import MDO4.CompactCheckedGenerators
import MDO4.CompactCoefficientExpressions
import MDO4.SixChamberProjection

/-! A projected atom obtains its denominator-cleared polynomial from its checked donor. -/

namespace OMA.MDO4.CompactProjectedCosts

open CheckedGenerator (Spec certify)
open SixChamberProjection (freeDegree projected projected_budget rescaled rescaled_value_of_checks)
open CompactCoefficientExpressions (terms value_terms)

variable {s : ℕ}

def projectionSpec (axes : Fin s ↪ Fin 13) (i j : Fin s) (d : ℕ) (g : Spec s) : Spec s :=
  .explicit (rescaled axes i j d (terms g.expression)) g.strict

def check (axes : Fin s ↪ Fin 13) (i j : Fin s) (d : ℕ) (g : Spec s) : Bool :=
  decide ((axes i = 0 ∧ axes j = 1) ∨ (axes i = 1 ∧ axes j = 0)) &&
    (terms g.expression).all (fun t => decide (freeDegree axes t ≤ d)) &&
    (terms g.expression).all (fun t => decide (t.powers j = 0)) &&
    g.compatible axes

theorem projection_proof (axes : Fin s ↪ Fin 13) (i j : Fin s) (d : ℕ) (g : Spec s)
    (h : check axes i j d g = true) (hp : g.Proof axes) : (projectionSpec axes i j d g).Proof axes := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨haxes, hdeg⟩, hzero⟩, hg⟩ := h
  have hij : i ≠ j := by
    rintro rfl
    rcases haxes with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> exact (by decide : (0 : Fin 13) ≠ 1) (ha.symm.trans hb)
  intro U x hx hc
  obtain ⟨hu, hy, hbudget⟩ := projected_budget U axes i j hij haxes x hx hc
  have hv := rescaled_value_of_checks axes i j d (terms g.expression) hdeg hzero x hu
  rw [value_terms] at hv
  have hs := (certify axes g hg hp).sound U (projected axes j x (1-x i*x j)) hy hbudget
  change (if g.strict = true then 0 < (rescaled axes i j d (terms g.expression)).value x
    else 0 ≤ (rescaled axes i j d (terms g.expression)).value x)
  change (if g.strict = true then 0 < g.expression.value (projected axes j x (1-x i*x j))
    else 0 ≤ g.expression.value (projected axes j x (1-x i*x j))) at hs
  rw [hv]
  by_cases h : g.strict = true
  · simp only [h, if_true] at hs ⊢
    exact mul_pos (pow_pos hu _) hs
  · simp only [if_neg h] at hs ⊢
    exact mul_nonneg (pow_nonneg hu.le _) hs

end OMA.MDO4.CompactProjectedCosts
