"""Render the straight five-axis cone certificates from the exact chamber data."""

import argparse
import json
from math import lcm
from pathlib import Path
import re

from HoldenChambers import chamber_generators, linear_combination, polynomial
from HoldenFiveCycles import divide_exact, multiply
from HoldenSubface import exponents
from IsoclinicGlobal import require


HERE = Path(__file__).resolve().parent
TARGETS = (14, 20, 25, 33, 51, 53, 56)
LABELS = {"DCF": (0, 3, 9), "DFF": (0, 9, 10), "CCF": (9, 3, 4)}
MODULE_NAMES = {3: "TripleSectionData", 4: "FourSectionData", 5: "FiveSectionData"}
ZERO = (0,) * 5


def vectors(text):
    return [tuple(map(int, v.split(","))) for v in re.findall(r"!\[([\d ,]+)\]", text)]


def physical_actions():
    text = (HERE / "ContactOrbitData.lean").read_text(encoding="utf8")
    actions = vectors(text.split("def axisTable", 1)[1].split("\n\n", 1)[0])
    require(len(actions) == 24, "The stabilizer table has changed")
    return actions


def section_tables(size):
    source = (HERE / (MODULE_NAMES[size] + ".lean")).read_text(encoding="utf8")
    axes = vectors(source.split("private theorem", 1)[0])
    if size == 3:
        rows = re.findall(r"^  \[\s*\n(.*?^    ⟨[^\n]*?⟩)\],?$", source, re.M | re.S)
    else:
        rows = re.findall(r"private def row\d+.*? := \[(.*?)\]\s*\n\s*\n", source, re.S)
    require(len(rows) == len(axes), "One coefficient table is required per ordered support")
    coefficients = []
    for row in rows:
        entries = re.findall(r"⟨(-?\d+),\s*!\[([\d ,]+)\]⟩", row)
        table = {tuple(map(int, powers.split(","))): int(c) for c, powers in entries}
        require(len(entries) == len(table) and table[(0,) * size] == 1, "Invalid signed table")
        coefficients.append(table)
    return list(zip(axes, coefficients))


def lower_witness(raw_axes, factor, tables, actions):
    """Move the face to a canonical lower table and divide its root exactly."""
    for r, action in enumerate(actions):
        for j, (axes, lower) in enumerate(tables[len(raw_axes)]):
            mapped = tuple(action[a] for a in axes)
            if set(mapped) != set(raw_axes):
                continue
            order = [raw_axes.index(a) for a in mapped]
            divisor = {tuple(e[i] for i in order): c for e, c in factor.items()}
            return r, j, mapped, divisor, divide_exact(lower, divisor)
    raise ValueError(f"A lower residual table is required for {raw_axes}")


def lean_vector(xs):
    return "![" + ", ".join(map(str, xs)) + "]"


def lean_terms(table):
    entries = [f"⟨{c}, {lean_vector(e)}⟩" for e, c in sorted(table.items()) if c]
    return "[" + ",\n    ".join(entries) + "]"


def coefficients(factor, combinations, generator):
    denominator = lcm(*(d for _, _, _, d in combinations))
    multiplier = {ZERO: denominator}
    right = {}
    weighted = []
    degree = 0
    for i, code, n, d in combinations:
        powers = exponents(code, 5)
        coefficient = n * (denominator // d)
        if i < 0:
            multiplier[powers] = multiplier.get(powers, 0) + coefficient
        else:
            term = {powers: coefficient}
            weighted.append((powers, coefficient, i))
            p, _, _ = generator(i)
            degree = max(degree, max(max(e) for e in multiply(term, p)))
            right = linear_combination((1, right), (1, multiply(term, p)))
    left = multiply(factor, multiplier)
    remainder = linear_combination((1, left), (-1, right))
    require(all(c >= 0 for c in remainder.values()), "A cone remainder has a negative coefficient")
    degree = max(degree, max(map(max, left)), max(map(max, remainder), default=0))
    return multiplier, remainder, weighted, degree


def face_definitions(references, records, tables, actions):
    faces, lines = {}, []
    for i in sorted(references):
        kind, *details = records[i]
        if kind != "factor":
            continue
        axes, entries = details
        size = len(axes)
        r, j, physical, divisor, quotient = lower_witness(axes, polynomial(entries, size), tables, actions)
        faces[i] = (size, r, j, physical)
        module = MODULE_NAMES[size]
        lower_proof = f"ThreeAxisBudget.evaluate_pos U {j}" if size == 3 else f"NineMaximizers.evaluate_pos_table U {j}"
        lines += [f"private def divisor{i} : List (Term {size}) := {lean_terms(divisor)}", "",
                  f"private def quotient{i} : List (Term {size}) := {lean_terms(quotient)}", "",
                  f"private theorem divisor{i}_pos : PositiveOnBudget ({module}.axes {j}) divisor{i} :=",
                  f"  SectionFactorBudget.positive_factor _ ({module}.terms {j}) _ quotient{i}",
                  f"    (fun U => {lower_proof}) (by decide +kernel) (by decide +kernel)", ""]
    return faces, lines


def render_generator(j, i, target, record, faces, actions):
    kind, *data = record
    if kind == "star":
        center, others = data
        require(len(others) == 1, "The straight chamber uses a principal pair")
        p, q = target.index(center), target.index(others[0])
        return [], f"slack {p} {q}", True, (
            f"slack_pos U (axes {j}) {p} {q} (by decide) (by decide) (by decide) x hx hc"
        )
    if kind == "square":
        a, b, p, q = data
        args = f"{target.index(a)} {target.index(b)} ({p}) ({q})"
        return [], f"differenceSquare {args}", False, f"differenceSquare_nonneg x {args}"
    if kind == "cost":
        cost, *chosen = data
        r = next(r for r, action in enumerate(actions)
                 if tuple(action[a] for a in LABELS[cost]) == tuple(chosen))
        name = f"costMap{j}_{i}"
        order = [target.index(a) for a in chosen]
        definition = f"private def {name} : Fin 3 ↪ Fin 5 := ⟨{lean_vector(order)}, by decide +kernel⟩"
        dcf = cost == "DCF"
        expression = "dcf" if dcf else "crossed"
        theorem = cost.lower() + ("_nonneg" if dcf else "_pos")
        proof = f"{theorem} U (axes {j}) {r} {name} (by decide +kernel) x hx hc"
        return [definition, ""], f"{expression} {name}", not dcf, proof
    require(kind == "factor", f"Unexpected straight generator {kind}")
    size, r, k, physical = faces[i]
    name = f"faceMap{j}_{i}"
    order = [target.index(a) for a in physical]
    definition = f"private def {name} : Fin {size} → Fin 5 := {lean_vector(order)}"
    proof = (f"lift_pos U {r} ({MODULE_NAMES[size]}.axes {k}) (axes {j}) {name}",
             f"  (by decide +kernel) (by decide +kernel) divisor{i} divisor{i}_pos x hx hc")
    return [definition, ""], f".table (liftTable {name} divisor{i})", True, "\n    ".join(proof)


def render_case(j, axes, table, raw_factors, combinations, records, faces, actions, cost_orbits):
    references = sorted({i for cert in combinations for i, _, _, _ in cert if i >= 0})
    sliced = {i: (tuple(records[i][1]), polynomial(records[i][2], len(records[i][1])))
              for i in references if records[i][0] == "factor"}
    g = chamber_generators(records, sliced, axes, None, cost_orbits, lambda _face: True)
    definitions, expressions, signs, proofs = [], [], [], []
    for i in references:
        local, expression, strict, proof = render_generator(j, i, axes, records[i], faces, actions)
        definitions.extend(local)
        expressions.append(expression)
        signs.append(strict)
        proofs.append(proof)
    count = len(references)
    entries, degree, product = [], 0, {ZERO: 1}
    for (raw, multiplicity), combination in zip(raw_factors, combinations, strict=True):
        factor = polynomial(raw, 5)
        multiplier, remainder, weighted, bound = coefficients(factor, combination, g)
        degree = max(degree, bound)
        for _ in range(multiplicity):
            product = multiply(product, factor)
            terms = [f"⟨⟨{c}, {lean_vector(e)}⟩, {references.index(i)}⟩" for e, c, i in weighted]
            entries.append(f"  ⟨{lean_terms(factor)},\n   {lean_terms(multiplier)},\n   "
                           f"{lean_terms(remainder)},\n   [" + ",\n    ".join(terms) + "]⟩")
    require(product == table, f"Incorrect factorization on row {j}")
    definitions.extend([
        f"private def generators{j} : Fin {count} → Expr 5 := ![",
        ",\n".join("  " + p for p in expressions) + "]", "",
        f"private def strict{j} : Fin {count} → Bool := {lean_vector(str(s).lower() for s in signs)}", "",
        f"private def certificates{j} : List (Certificate 5 {count}) := [",
        ",\n".join(entries) + "]", "",
        "set_option maxRecDepth 24000 in",
        "set_option maxHeartbeats 0 in",
        f"private theorem row{j}_pos : PositiveOnBudget (axes {j}) (terms {j}) := by",
        "  intro U x hx hc",
    ])
    for k, (strict, proof) in enumerate(zip(signs, proofs, strict=True)):
        op = "0 <" if strict else "0 ≤"
        definitions.extend([f"  have h{k} : {op} (generators{j} {k}).value x :=", f"    {proof}"])
    definitions.extend([f"  have hg (i : Fin {count}) : 0 ≤ (generators{j} i).value x := by",
                        "    fin_cases i"])
    definitions.extend(f"    · exact h{k}" + (".le" if v else "") for k, v in enumerate(signs))
    definitions.extend([f"  have hs (i : Fin {count}) (hi : strict{j} i = true) : 0 < (generators{j} i).value x := by",
                        "    fin_cases i"])
    definitions.extend(f"    · exact h{k}" if v else "    · change false = true at hi\n      cases hi"
                       for k, v in enumerate(signs))
    definitions.extend(["  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]",
                        f"  exact FiveChamberCertificate.product_pos {degree} generators{j} strict{j} _ certificates{j}",
                        "    (by decide +kernel) (by decide +kernel) x hx hg hs", ""])
    return definitions


def render():
    tables = {s: section_tables(s) for s in (3, 4, 5)}
    actions = physical_actions()
    cost_orbits = {name: {tuple(a[i] for i in axes) for a in actions} for name, axes in LABELS.items()}
    source = json.loads((HERE / "HoldenChambers.json").read_text(encoding="utf8"))
    records = source["generators"]
    rows = {tuple(axes): (fs, branches) for axes, fs, branches in source["cases"]}
    selected = []
    for j in TARGETS:
        axes, table = tables[5][j]
        factors, branches = rows[axes]
        require(len(branches) == 1 and branches[0][0] is None, "The coordinates must remain unchanged")
        selected.append((j, axes, table, factors, branches[0][1]))
    references = {i for _, _, _, _, factors in selected for f in factors for i, _, _, _ in f if i >= 0}
    faces, face_lines = face_definitions(references, records, tables, actions)
    lines = ["import MDO4.FiveChamberGenerators", "import MDO4.FiveSectionData", "import MDO4.NineMaximizers", "",
             "/-! Straight five-axis certificates rendered by `FiveChamberData.py`. -/", "",
             "namespace OMA.MDO4.FiveChamberStraight", "",
             "open scoped Matrix", "open SectionPolynomial (Term)", "open SectionExpression (Expr)",
             "open FiveChamberCertificate (Certificate)", "open FiveChamberGenerators",
             "open FiveSectionData (axes terms)", "open SectionEmbedding (liftTable)",
             "open SectionFactorBudget (PositiveOnBudget)", "", *face_lines]
    for case in selected:
        lines.extend(render_case(*case, records, faces, actions, cost_orbits))
    lines.extend(["/-- The five-axis rows with certificates in their original coordinates. -/",
                  "def cases : Finset (Fin 73) := {" + ", ".join(map(str, TARGETS)) + "}", "",
                  "theorem evaluate_pos (j : Fin 73) (hj : j ∈ cases) : PositiveOnBudget (axes j) (terms j) := by",
                  "  simp only [cases, Finset.mem_insert, Finset.mem_singleton] at hj",
                  "  rcases hj with " + " | ".join("rfl" for _ in TARGETS)])
    lines.extend(f"  · exact row{j}_pos" for j in TARGETS)
    lines.extend(["", "end OMA.MDO4.FiveChamberStraight", ""])
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    args.destination.write_text(render(), encoding="utf8", newline="\n")
