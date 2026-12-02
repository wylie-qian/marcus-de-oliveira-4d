"""Render the exact factors and positivity theorem for the affine-slope row."""

import argparse
from pathlib import Path

from FiveChamberData import lean_terms, lean_vector, lower_witness
from HoldenFiveCycles import divide_exact, multiply
from HoldenChambers import linear_combination
from IsoclinicGlobal import require
from SixChamberData import header, load_inputs


ROW = 72
AXES = (0, 3, 5, 7, 10, 11)
SOURCE = "SixChamberSlope.py"
ZERO = (0,) * 6


def factors(table):
    one = {ZERO: 1}
    a, b, c, d, e, f = ({tuple(int(i == j) for i in range(6)): 1} for j in range(6))

    def add(*polynomials):
        return linear_combination(*[(1, p) for p in polynomials])

    def subtract(p, q):
        return linear_combination((1, p), (-1, q))

    def product(*polynomials):
        result = one
        for p in polynomials:
            result = multiply(result, p)
        return result

    def face(p):
        return {e[:3]+e[4:]: k for e, k in p.items() if e[3] == 0}

    s = add(a, b)
    gap = subtract(c, s)
    C = product(add(one, a), add(one, b), add(one, c), add(one, c))
    E = subtract(add(product(add(one, c), add(one, b, product(a, s))), a), product(a, c, c))
    F = subtract(add(product(add(one, c), add(one, a, product(b, s))), b), product(b, c, c))
    D = add(product(gap, gap, e, f), C, product(e, E), product(f, F))
    P = add(one, b, c, d, e, f, product(e, f), product(d, f), product(d, e),
            product(c, d), product(b, e), product(b, c))
    R0 = divide_exact(face(table), face(P))
    lift = {e[:3]+(0,)+e[3:]: coefficient for e, coefficient in R0.items()}
    require(multiply(P, add(lift, product(d, D))) == table, "The slope factorization changed")
    return P, D, R0


def render():
    tables, actions, _, _, _ = load_inputs()
    axes, table = tables[6][ROW]
    require(axes == AXES, "The slope support order changed")
    P, D, R0 = factors(table)
    r, j, physical, divisor, quotient = lower_witness(AXES[:3]+AXES[4:], R0, tables, actions)
    face_map = lean_vector(AXES.index(k) for k in physical)
    degree = max(map(max, table))
    lines = header("SixChamberSlope", ["SixSlopeScalar", "FiveCompleteSigns", "SixSectionData"],
                   "Affine slope positivity on six axes.", source=SOURCE)
    lines.extend([
        "open scoped BigOperators Matrix", "open SectionPolynomial (Term value)",
        "open SectionExpression (Expr)",
        "open FiveChamberGenerators", "open SectionFactorBudget (PositiveOnBudget)",
        "open SixSectionData (axes terms)", "open SectionEmbedding (liftTable)", "",
        f"private def faceDivisor : List (Term 5) := {lean_terms(divisor)}", "",
        f"private def faceQuotient : List (Term 5) := {lean_terms(quotient)}", "",
        f"private def faceMap : Fin 5 → Fin 6 := {face_map}", "",
        f"private def positiveFactor : List (Term 6) := {lean_terms(P)}", "",
        f"private def slopeTable : List (Term 6) := {lean_terms(D)}", "",
        "private def dcfMap : Fin 3 ↪ Fin 6 := ⟨![0,2,4], by decide +kernel⟩", "",
        "private def ccfMap : Fin 3 ↪ Fin 6 := ⟨![5,1,2], by decide +kernel⟩", "",
        f"private theorem face_pos : PositiveOnBudget (FiveSectionData.axes {j}) faceDivisor :=",
        f"  SectionFactorBudget.positive_factor _ (FiveSectionData.terms {j}) _ faceQuotient",
        f"    (FiveCompleteSigns.evaluate_pos {j}) (by decide +kernel) (by decide +kernel)", "",
        "private theorem powers_at_literal (a b c d e f : ℕ) :",
        "    let p : Fin 6 → ℕ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d",
        "      (Fin.cons e (Fin.cons f (Fin.elim0 : Fin 0 → ℕ))))))",
        "    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d ∧ p 4 = e ∧ p 5 = f := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩", "",
        "set_option maxRecDepth 24000 in", "set_option maxHeartbeats 12000000 in",
        "private theorem slope_value (x : Fin 6 → ℝ) :",
        "    value x slopeTable = SixSlopeScalar.slope (x 0) (x 1) (x 2) (x 4) (x 5) := by",
        "  conv_lhs =>", "    arg 2", "    cbv",
        "  norm_num [value, Fin.prod_univ_six, powers_at_literal, SixSlopeScalar.slope]",
        "  ring", "",
        "private def factors : Expr 6 := .mul (.table positiveFactor)",
        "  (.add (.table (liftTable faceMap faceDivisor))",
        "    (.mul (FiveChamberCertificate.coordinate 3) (.table slopeTable)))", "",
        "set_option maxRecDepth 32000 in", "set_option maxHeartbeats 0 in",
        "private theorem factor_value (x : Fin 6 → ℝ) : value x (terms 72) =",
        "    value x positiveFactor*(value x (liftTable faceMap faceDivisor)+x 3*value x slopeTable) := by",
        f"  have h := SectionExpression.value_eq_of_check {degree} (.table (terms 72)) factors (by decide +kernel) x",
        "  simpa only [Expr.value, factors, FiveChamberCertificate.coordinate_value] using h", "",
        "/-- Strict positivity of the six-axis affine-slope row on every genuine unitary budget. -/",
        "theorem evaluate_pos : PositiveOnBudget (axes 72) (terms 72) := by",
        "  intro U x hx hc",
        "  have hJ := dcf_nonneg U (axes 72) 16 dcfMap (by decide +kernel) x hx hc",
        "  rw [dcf_value] at hJ",
        "  have hT := ccf_pos U (axes 72) 2 ccfMap (by decide +kernel) x hx hc",
        "  rw [crossed_value] at hT",
        "  have hS := SixSlopeScalar.slope_nonneg (hx 0) (hx 1) (hx 2) (hx 4) (hx 5) hJ hT.le",
        f"  have hR := lift_pos U {r} (FiveSectionData.axes {j}) (axes 72) faceMap",
        "    (by decide +kernel) (by decide +kernel) faceDivisor face_pos x hx hc",
        "  change 0 < value x (liftTable faceMap faceDivisor) at hR",
        "  have hP : 0 < value x positiveFactor := by",
        "    unfold positiveFactor",
        "    apply SectionPolynomial.value_pos_of_constant x hx <;> decide +kernel",
        "  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, factor_value, slope_value]",
        "  exact mul_pos hP (add_pos_of_pos_of_nonneg hR (mul_nonneg (hx 3) hS))", "",
        "end OMA.MDO4.SixChamberSlope", "",
    ])
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    args.destination.write_text(render(), encoding="utf8", newline="\n")
