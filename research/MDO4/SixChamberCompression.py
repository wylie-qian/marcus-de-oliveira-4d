"""Render the division-free numerator certificate for six-axis row 26."""

import argparse
from collections import Counter
from math import comb
from pathlib import Path

from FiveChamberData import lean_terms, lean_vector, lower_witness
from HoldenChambers import linear_combination
from HoldenFiveCycles import divide_exact, multiply
from IsoclinicGlobal import require
from SixChamberData import header, load_inputs


ROW = 26
AXES = (0, 1, 3, 6, 7, 9)
SOURCE = "SixChamberCompression.py"


def monomials(variables, words):
    return {tuple(word.count(c) for c in variables): 1 for word in words.split()}


def compressed_rows(gap):
    positive = monomials("abcdef", "1 f e ef d df c cd")
    quotient = divide_exact(gap, positive)
    degree = max(sum(p[1:]) for p in quotient)
    rows = [Counter() for _ in range(degree+1)]
    # Substitute b=t/(1+a*t) and divide each of c,d,e,f by 1+a*t.
    for (a, b, *other), coefficient in quotient.items():
        for j in range(degree-b-sum(other)+1):
            rows[b+j][(a+j, *other)] += coefficient*comb(degree-b-sum(other), j)
    rows = [{p: c for p, c in row.items() if c} for row in rows]
    require(degree == 5 and not rows[5], "Unexpected projection degrees")
    return positive, rows[:5]


def remainders(rows):
    def t(words):
        return monomials("acdef", words)

    ccf = linear_combination((1, t("1 c d cd e")), (-1, t("cde")))
    dcf = linear_combination((1, t("c f")), (-1, t("acf")))
    square = linear_combination((1, t("aa cc")), (-2, t("ac")))
    first = linear_combination((1, multiply(t("ad ac"), ccf)), (1, multiply(t("aef"), square)),
                               (1, multiply(t("ade acd"), dcf)), (2, multiply(t("ac"), dcf)))
    second = multiply(t("aae aac"), dcf)
    results = [linear_combination((1, row), (-1, lower))
               for row, lower in zip(rows[1:], (first, second, {}, {}), strict=True)]
    require(all(min(p.values(), default=0) >= 0 for p in results), "Negative residual coefficient")
    return results[:2]


def insert_axis(row):
    return {(a, 0, *p): c for (a, *p), c in row.items()}


def verify_identity(gap, positive, rows):
    slack = linear_combination((1, monomials("abcdef", "1")), (-1, monomials("abcdef", "ab")))
    powers = [monomials("abcdef", "1")]
    for _ in range(5):
        powers.append(multiply(powers[-1], slack))
    terms = Counter()
    bounds = []
    for k, row in enumerate(rows):
        for (a, *others), coefficient in row.items():
            extra = 5-k-sum(others)
            require(extra >= 0, "A row exceeds its remaining free degree")
            terms.update(multiply({(a, k, *others): coefficient}, powers[extra]))
            bounds.append((a+extra, k+extra, *others))
    restored = multiply(positive, {p: c for p, c in terms.items() if c})
    require(restored == gap, "The cleared six-axis identity changed")
    return max(max(map(max, gap)), max(max(p[k] for p in positive)+max(p[k] for p in bounds) for k in range(6)))


def render():
    tables, actions, _, _, _ = load_inputs()
    axes, gap = tables[6][ROW]
    require(axes == AXES, "The compressed support order changed")
    positive, rows = compressed_rows(gap)
    degree = verify_identity(gap, positive, rows)
    r, j, physical, divisor, quotient = lower_witness(AXES[:1]+AXES[2:], rows[0], tables, actions)
    require((r,j) == (1,44), "The proper-face certificate changed")
    face_map = lean_vector(AXES.index(k) for k in physical)
    residuals = remainders(rows)
    lines = header("SixChamberCompression", ["SixChamberProjection", "FiveCompleteSigns", "SixSectionData"],
                   "The denominator-cleared six-axis principal projection.", source=SOURCE)
    lines.extend([
        "open scoped BigOperators Matrix", "open SectionPolynomial (Term value)",
        "open SectionExpression (Expr)", "open FiveChamberCertificate (coordinate scale coordinate_value scale_value)",
        "open FiveChamberCoordinates (power power_value)",
        "open FiveChamberGenerators", "open SectionFactorBudget (PositiveOnBudget)",
        "open SixSectionData (axes terms)", "open SectionEmbedding (liftTable)",
        "open SixChamberProjection (projected projected_budget rescaled rescaled_value_of_checks freeDegree)", "",
        f"private def faceDivisor : List (Term 5) := {lean_terms(divisor)}", "",
        f"private def faceQuotient : List (Term 5) := {lean_terms(quotient)}", "",
        f"private def faceMap : Fin 5 → Fin 6 := {face_map}", "",
        f"private def positiveFactor : List (Term 6) := {lean_terms(positive)}", "",
    ])
    for i, row in enumerate(rows[1:], 1):
        lines.extend([f"private def row{i} : List (Term 6) := {lean_terms(insert_axis(row))}", ""])
    for i, row in enumerate(residuals, 1):
        lines.extend([f"private def remainder{i} : List (Term 6) := {lean_terms(insert_axis(row))}", ""])
    lines.extend(["private def rows : Fin 5 → List (Term 6) := ![liftTable faceMap faceDivisor, row1, row2, row3, row4]", ""])
    return "\n".join(lines) + BODY.format(degree=degree)


BODY = """
private def dcfMap : Fin 3 ↪ Fin 6 := ⟨![0,2,5], by decide +kernel⟩

private def ccfMap : Fin 3 ↪ Fin 6 := ⟨![4,2,3], by decide +kernel⟩

private def lowerOne : Expr 6 :=
  let a := coordinate 0
  let c := coordinate 2
  let d := coordinate 3
  let e := coordinate 4
  let f := coordinate 5
  .add (.add (.mul (.mul a (.add c d)) (crossed ccfMap))
    (.mul (.mul (.mul a e) f) (differenceSquare 0 2 1 1)))
    (.mul (.mul a (.add (.add (.mul d e) (scale 2 c)) (.mul c d))) (dcf dcfMap))

private def lowerTwo : Expr 6 :=
  .mul (.mul (.mul (coordinate 0) (coordinate 0)) (.add (coordinate 4) (coordinate 2))) (dcf dcfMap)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem rows_nonneg (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hJ : 0 ≤ (dcf dcfMap).value x) (hT : 0 ≤ (crossed ccfMap).value x) :
    0 ≤ value x row1 ∧ 0 ≤ value x row2 ∧ 0 ≤ value x row3 ∧ 0 ≤ value x row4 := by
  have hsq : 0 ≤ (differenceSquare 0 2 1 1).value x := differenceSquare_nonneg x 0 2 1 1
  have hlo1 : 0 ≤ lowerOne.value x := by
    simp only [lowerOne, Expr.value, coordinate_value, scale_value, Int.cast_ofNat]
    have hleft := mul_nonneg (mul_nonneg (hx 0) (add_nonneg (hx 2) (hx 3))) hT
    have hsquare := mul_nonneg (mul_nonneg (mul_nonneg (hx 0) (hx 4)) (hx 5)) hsq
    have hsum := add_nonneg (add_nonneg (mul_nonneg (hx 3) (hx 4))
      (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (hx 2))) (mul_nonneg (hx 2) (hx 3))
    exact add_nonneg (add_nonneg hleft hsquare) (mul_nonneg (mul_nonneg (hx 0) hsum) hJ)
  have hlo2 : 0 ≤ lowerTwo.value x := by
    simp only [lowerTwo, Expr.value, coordinate_value]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hx 0) (hx 0)) (add_nonneg (hx 4) (hx 2))) hJ
  have h1 := SectionExpression.value_eq_of_check 3 (.table row1)
    (.add (.table remainder1) lowerOne) (by decide +kernel) x
  have h2 := SectionExpression.value_eq_of_check 4 (.table row2)
    (.add (.table remainder2) lowerTwo) (by decide +kernel) x
  simp only [Expr.value] at h1 h2
  refine ⟨?_,?_,SectionPolynomial.value_nonneg x hx _ (by decide +kernel),
    SectionPolynomial.value_nonneg x hx _ (by decide +kernel)⟩
  · rw [h1]
    exact add_nonneg (SectionPolynomial.value_nonneg x hx _ (by decide +kernel)) hlo1
  · rw [h2]
    exact add_nonneg (SectionPolynomial.value_nonneg x hx _ (by decide +kernel)) hlo2

private theorem face_pos : PositiveOnBudget (FiveSectionData.axes 44) faceDivisor :=
  SectionFactorBudget.positive_factor _ (FiveSectionData.terms 44) _ faceQuotient
    (FiveCompleteSigns.evaluate_pos 44) (by decide +kernel) (by decide +kernel)

private def piece (k : Fin 5) : Expr 6 :=
  .mul (power (coordinate 1) k.val) (rescaled (axes 26) 0 1 (5-k.val) (rows k))

private def factored : Expr 6 := .mul (.table positiveFactor)
  (.add (piece 0) (.add (piece 1) (.add (piece 2) (.add (piece 3) (piece 4)))))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem identity (x : Fin 6 → ℝ) : value x (terms 26) = factored.value x :=
  SectionExpression.value_eq_of_check {degree} (.table (terms 26)) factored (by decide +kernel) x

set_option maxHeartbeats 12000000 in
private theorem piece_value (x : Fin 6 → ℝ) (hu : 0 < 1-x 0*x 1) (k : Fin 5) :
    (piece k).value x = x 1^k.val * ((1-x 0*x 1)^(5-k.val)*value (projected (axes 26) 1 x (1-x 0*x 1)) (rows k)) := by
  have hdeg : ∀ j : Fin 5, (rows j).all (fun t => decide (freeDegree (axes 26) t ≤ 5-j.val)) = true := by
    decide +kernel
  have hzero : ∀ j : Fin 5, (rows j).all (fun t => decide (t.powers 1 = 0)) = true := by decide +kernel
  simp only [piece, Expr.value, power_value, coordinate_value,
    rescaled_value_of_checks (axes 26) 0 1 _ _ (hdeg k) (hzero k) x hu]

/-- A positive five-axis divisor anchors all the cleared projection coefficients. -/
theorem evaluate_pos : PositiveOnBudget (axes 26) (terms 26) := by
  intro U x hx hc
  obtain ⟨hu,hy,hc'⟩ := projected_budget U (axes 26) 0 1 (by decide) (by decide +kernel) x hx hc
  let y := projected (axes 26) 1 x (1-x 0*x 1)
  have hy' : ∀ i, 0 ≤ y i := hy
  have hJ := dcf_nonneg U (axes 26) 0 dcfMap (by decide +kernel) y hy' hc'
  have hT := ccf_pos U (axes 26) 4 ccfMap (by decide +kernel) y hy' hc'
  obtain ⟨h1,h2,h3,h4⟩ := rows_nonneg y hy' hJ hT.le
  have hR := lift_pos U 1 (FiveSectionData.axes 44) (axes 26) faceMap
    (by decide +kernel) (by decide +kernel) faceDivisor face_pos y hy' hc'
  have hR0 : 0 < value y (rows 0) := hR
  have hP : 0 < value x positiveFactor := by
    unfold positiveFactor
    apply SectionPolynomial.value_pos_of_constant x hx <;> decide +kernel
  have hp0 : 0 < (piece 0).value x := by
    rw [piece_value x hu]
    change 0 < x 1^0 * ((1-x 0*x 1)^5*value y (rows 0))
    simp only [pow_zero,one_mul]
    exact mul_pos (pow_pos hu _) hR0
  have hp (k : Fin 5) (hk : 0 ≤ value y (rows k)) : 0 ≤ (piece k).value x := by
    rw [piece_value x hu]
    exact mul_nonneg (pow_nonneg (hx 1) _) (mul_nonneg (pow_nonneg hu.le _) hk)
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, identity]
  exact mul_pos hP (add_pos_of_pos_of_nonneg hp0 (add_nonneg (hp 1 h1)
    (add_nonneg (hp 2 h2) (add_nonneg (hp 3 h3) (hp 4 h4)))))

end OMA.MDO4.SixChamberCompression
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    args.destination.write_text(render(), encoding="utf8", newline="\n")
