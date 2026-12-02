"""Make selected six-axis sign proofs accept the exact smaller signs they use."""

import re

from FiveChamberData import lean_terms
from IsoclinicGlobal import require
from SparseTermEncoding import named_table


PROVIDERS = {
    14: ((7,), {}),
    43: ((), {161: (23, "SixChamberFaces")}),
    57: ((), {14: (37, "SixChamberDisjointFaces"), 48: (31, "SixChamberDisjointFaces")}),
    62: ((), {168: (33, "SixChamberFaces"), 178: (33, "SixChamberFaces")}),
    84: ((51,), {}),
    91: ((), {198: (67, "SixChamberFaces")}),
}


def five_sign(j):
    return f"PositiveOnBudget (FiveSectionData.axes {j}) (FiveSectionData.terms {j})"


def parameterize_row(j, lines):
    if j not in PROVIDERS:
        return lines
    direct, divisors = PROVIDERS[j]
    dependencies = sorted(set(direct) | {k for k, _ in divisors.values()})
    sign_type = f"PositiveOnBudget (axes {j}) (terms {j})"
    theorem = f"theorem row{j}_pos : {sign_type} := by"
    start = lines.index(theorem)
    prefix = lines[:start]
    body = lines[start+1:]
    require(body[0] == "  intro U x hx hc", f"Unexpected six-axis row {j} proof")
    source = "\n".join(body[1:])
    for k in direct:
        old = f"FiveCompleteSigns.evaluate_pos {k}"
        require(old in source, f"Missing direct use of row {k} in row {j}")
        source = source.replace(old, f"lower{k}")

    helpers, proof = [], []
    for i, (k, module) in divisors.items():
        pattern = rf"\bdivisor{i}_pos\b"
        source, count = re.subn(pattern, f"face{i}", source)
        require(count > 0, f"Missing proper face {i} in six-axis row {j}")
        quotient = dict(named_table(module, f"quotient{i}"))
        helpers.extend([f"private def projectionCofactor{i} : List (SectionPolynomial.Term 5) := {lean_terms(quotient)}", ""])
        proof.extend([
            f"  have face{i} : PositiveOnBudget (FiveSectionData.axes {k}) divisor{i} :=",
            f"    SectionFactorBudget.positive_factor _ (FiveSectionData.terms {k}) _ projectionCofactor{i}",
            f"      lower{k} (by decide +kernel) (by decide +kernel)",
        ])
    return [*prefix, *helpers, f"theorem row{j}_pos_of_lower",
            *(f"    (lower{k} : {five_sign(k)})" for k in dependencies),
            f"    : {sign_type} := by", body[0], *proof, *source.split("\n"),
            f"theorem row{j}_pos : {sign_type} :=",
            f"  row{j}_pos_of_lower " + " ".join(f"(FiveCompleteSigns.evaluate_pos {k})" for k in dependencies), ""]
