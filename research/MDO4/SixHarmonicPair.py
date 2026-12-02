"""Render the short principal and DCF sign certificate for six-axis row 35."""

import argparse
from pathlib import Path

from FiveChamberData import lean_terms
from HoldenFiveCycles import divide_exact, monomials
from IsoclinicGlobal import require
from SixChamberData import header, load_inputs


def render():
    axes, table = load_inputs()[0][6][35]
    require(axes == (0, 1, 3, 7, 9, 12), "The harmonic pair support order changed")
    P = monomials("abcdef", "1 c d e f cf de df ef")
    Q = divide_exact(table, P)
    lines = header("SixHarmonicPair", ["SixHarmonicPairScalar", "SixChamberProjection", "SixSectionData"],
                   "A direct sign certificate for the two-principal harmonic pair.", source="SixHarmonicPair.py")
    lines += [
        "open scoped BigOperators Matrix", "open SectionPolynomial (Term value)",
        "open FiveChamberGenerators (dcf_nonneg dcf_value)", "open FiveChamberCosts (joint)",
        "open SectionFactorBudget (PositiveOnBudget)", "open SixSectionData (axes terms)",
        "open SixChamberProjection (projected projected_budget)", "",
        f"private def positiveFactor : List (Term 6) := {lean_terms(P)}", "",
        f"private def quotientTable : List (Term 6) := {lean_terms(Q)}", "",
    ]
    return "\n".join(lines) + BODY


BODY = """
private def dcfMap : Fin 3 ↪ Fin 6 := ⟨![0,2,4], by decide +kernel⟩

private theorem powers_at_literal (a b c d e f : ℕ) :
    let p : Fin 6 → ℕ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d
      (Fin.cons e (Fin.cons f (Fin.elim0 : Fin 0 → ℕ))))))
    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d ∧ p 4 = e ∧ p 5 = f := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem quotient_value (x : Fin 6 → ℝ) :
    let u := 1-x 0*x 1
    let v := u*(x 2+x 4)-x 0*x 2*x 4
    value x quotientTable = SixHarmonicPairScalar.quotient (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) u v := by
  dsimp only
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_six, powers_at_literal, SixHarmonicPairScalar.quotient]
  ring

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
/-- The genuine principal slack and one DCF cost make the full six-axis section positive. -/
theorem evaluate_pos : PositiveOnBudget (axes 35) (terms 35) := by
  intro U x hx hc
  obtain ⟨hu,hy,hc'⟩ := projected_budget U (axes 35) 0 1 (by decide) (by decide +kernel) x hx hc
  let u := 1-x 0*x 1
  let y := projected (axes 35) 1 x u
  let v := u*(x 2+x 4)-x 0*x 2*x 4
  have hu' : 0 < u := hu
  have hu₁ : u ≤ 1 := sub_le_self _ (mul_nonneg (hx 0) (hx 1))
  have hJ := dcf_nonneg U (axes 35) 0 dcfMap (by decide +kernel) y hy hc'
  rw [dcf_value] at hJ
  change 0 ≤ joint (x 0) (x 2/u) (x 4/u) at hJ
  have hv : 0 ≤ v := by
    have h : u^2 * joint (x 0) (x 2/u) (x 4/u) = v := by
      change _ = u*(x 2+x 4)-x 0*x 2*x 4
      unfold joint
      field_simp [hu'.ne']
    rw [← h]
    exact mul_nonneg (sq_nonneg u) hJ
  have hP : 0 < value x positiveFactor := by
    unfold positiveFactor
    apply SectionPolynomial.value_pos_of_constant x hx <;> decide +kernel
  have hQ : 0 < value x quotientTable := by
    rw [quotient_value]
    exact SixHarmonicPairScalar.quotient_pos (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (hx 5) hu' hu₁ hv
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial,
    SectionFactorization.value_product_of_check 3 (terms 35) [positiveFactor,quotientTable] (by decide +kernel)]
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using mul_pos hP hQ

end OMA.MDO4.SixHarmonicPair
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    args.destination.write_text(render(), encoding="utf8", newline="\n")
