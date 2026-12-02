"""Render exact certificates for the ordered five-axis chambers."""

import argparse
from functools import cache
import json
from pathlib import Path

from FiveChamberData import (
    HERE, LABELS, ZERO, coefficients, face_definitions, lean_terms, lean_vector,
    physical_actions, render_generator, section_tables,
)
from HoldenChambers import chamber_generators, change_coordinates, polynomial
from HoldenFiveCycles import multiply
from IsoclinicGlobal import require


TARGETS = (19, 43, 44)


def prerequisites(records, indices):
    closure = set(indices)
    for i in range(len(records) - 1, -1, -1):
        if i not in closure:
            continue
        kind, *rest = records[i]
        if kind == "product":
            closure.update(rest)
        if kind == "shrink":
            closure.add(rest[0])
    return sorted(closure)


def branch_indices(combinations):
    return sorted({i for cert in combinations for i, _, _, _ in cert if i >= 0})


def degree_vector(terms):
    return tuple(max((e[i] for e in terms), default=0) for i in range(5))


def order_powers(powers, large, small, *, discard_large=False):
    result = list(powers)
    result[small] += powers[large]
    if discard_large:
        result[large] = 0
    return tuple(result)


def branch_data(j, order, axes, table, factors, combinations, records, faces, actions, cost_orbits):
    kind, a, b = order
    require(kind == "order", "An order is needed for each branch")
    high, low = axes.index(a), axes.index(b)
    references = branch_indices(combinations)
    closure = prerequisites(records, references)
    sliced = {i: (tuple(records[i][1]), polynomial(records[i][2], len(records[i][1])))
              for i in closure if records[i][0] == "factor"}
    original = chamber_generators(records, sliced, axes, order, cost_orbits, lambda _face: True)

    def moved(i):
        poly, strict, independent = original(i)
        return change_coordinates(poly, axes, order), strict, independent

    @cache
    def bounds(i):
        t, *args = records[i]
        if t == "product":
            return tuple(a+b for a,b in zip(bounds(args[0]), bounds(args[1])))
        if t == "shrink":
            _, _, large, small = args
            p = (order_powers(e, axes.index(large), axes.index(small), discard_large=True)
                 for e in original(args[0])[0])
        else:
            p = iter(original(i)[0])
        return degree_vector([order_powers(e, high, low) for e in p])

    result, degree, product = [], 0, {ZERO: 1}
    for (raw, multiplicity), combination in zip(factors, combinations, strict=True):
        factor = polynomial(raw, 5)
        encoded_factor = change_coordinates(factor, axes, order)
        multiplier, remainder, weighted, bound = coefficients(encoded_factor, combination, moved)
        left_degree = max(e+f for e,f in zip(
            degree_vector(multiplier),
            degree_vector([order_powers(e, high, low) for e in factor]),
        ))
        right_degree = max((max(e+f for e,f in zip(shift, bounds(i))) for shift, _, i in weighted), default=0)
        degree = max(degree, bound, left_degree, right_degree)
        wire = [f"⟨⟨{c}, {lean_vector(e)}⟩, {references.index(i)}⟩" for e,c,i in weighted]
        row = f"  ⟨{lean_terms(factor)},\n   {lean_terms(multiplier)},\n   {lean_terms(remainder)},\n   ["
        for _ in range(multiplicity):
            product = multiply(product, factor)
            result.append(row + ",\n    ".join(wire) + "]⟩")
    require(product == table, f"Incorrect factorization on row {j}")
    return high, low, references, closure, original, result, degree


def render_case(j, axes, table, factors, branches, records, faces, actions, cost_orbits):
    branch_specs = [
        branch_data(j, operation, axes, table, factors, combinations, records, faces, actions, cost_orbits)
        for operation, combinations in branches
    ]
    closure = sorted({i for _, _, _, indices, _, _, _ in branch_specs for i in indices})
    lines, base_proofs, signs = [], {}, {}

    def name(i):
        return f"generator{j}_{i}"

    for i in closure:
        kind, *data = records[i]
        if kind == "product":
            left, right = data
            expr = f".mul {name(left)} {name(right)}"
            signs[i] = signs[left] and signs[right]
        elif kind == "shrink":
            src, operation, large, small = data
            require(operation == "order" and src in base_proofs, "Expected an atomic order reduction")
            expr = f"replace {axes.index(large)} (coordinate {axes.index(small)}) {name(src)}"
            signs[i] = signs[src]
        else:
            local, expr, strict, proof = render_generator(j, i, axes, records[i], faces, actions)
            lines.extend(local)
            base_proofs[i] = proof
            signs[i] = strict
        lines.extend([f"private def {name(i)} : Expr 5 := {expr}", ""])

    for branch, (large, small, references, indices, original, terms, degree) in enumerate(branch_specs):
        gname = f"generators{j}_{branch}"
        sname = f"strict{j}_{branch}"
        cname = f"certificate{j}_{branch}"
        k = len(references)
        require(all(signs[i] == original(i)[1] for i in indices), "Strictness disagrees with the source")
        lines.extend([
            f"private def {gname} : Fin {k} → Expr 5 := {lean_vector(name(i) for i in references)}",
            f"private def {sname} : Fin {k} → Bool := {lean_vector(str(signs[i]).lower() for i in references)}",
            f"private def {cname} : List (Certificate 5 {k}) := [",
            ",\n".join(terms) + "]", "",
            "set_option maxRecDepth 32000 in",
            "set_option maxHeartbeats 0 in",
            f"private theorem row{j}_{branch} (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)",
            f"    (hc : (∑ i, x i * ordinaryCost (weight U) (axes {j} i)) < -expectation (weight U) exceptional)",
            f"    (horder : x {small} ≤ x {large}) : 0 < SectionBudget.evaluate x (polynomial (terms {j})) := by",
        ])
        for i in indices:
            op = "0 <" if signs[i] else "0 ≤"
            kind, *data = records[i]
            if kind == "product":
                left, right = data
                if signs[i]:
                    proof = f"mul_pos h{left} h{right}"
                else:
                    l = f"h{left}" + (".le" if signs[left] else "")
                    r = f"h{right}" + (".le" if signs[right] else "")
                    proof = f"mul_nonneg {l} {r}"
                lines.extend([f"  have h{i} : {op} ({name(i)}).value x :=", f"    {proof}"])
            elif kind == "shrink":
                src, _, a, b = data
                p, q = axes.index(a), axes.index(b)
                require((p,q) == (large,small), "Shrinkage must follow the active ordering")
                proof = base_proofs[src].replace(" x hx hc", " y hy hbudget")
                lines.extend([
                    f"  have h{i} : {op} ({name(i)}).value x := by",
                    f"    let y := Function.update x {p} (x {q})",
                    f"    obtain ⟨hy,hbudget⟩ := decrease_budget U (axes {j}) {p} x hx (hx {q}) horder hc",
                    f"    rw [{name(i)}, replace_value, coordinate_value]",
                    f"    exact {proof}",
                ])
            else:
                lines.extend([f"  have h{i} : {op} ({name(i)}).value x :=", f"    {base_proofs[i]}"])
        lines.extend([f"  have hg (i : Fin {k}) : 0 ≤ ({gname} i).value x := by", "    fin_cases i"])
        lines.extend(f"    · exact h{i}" + (".le" if signs[i] else "") for i in references)
        lines.extend([f"  have hs (i : Fin {k}) (hi : {sname} i = true) : 0 < ({gname} i).value x := by",
                      "    fin_cases i"])
        lines.extend(f"    · exact h{i}" if signs[i] else "    · change false = true at hi\n      cases hi"
                     for i in references)
        lines.extend([
            "  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]",
            f"  exact ordered_product_pos {large} {small} (by decide) {degree} {gname} {sname} _ {cname}",
            "    (by decide +kernel) (by decide +kernel) x hx horder hg hs", "",
        ])
    p, q = branch_specs[0][:2]
    require(branch_specs[1][:2] == (q,p), "The two weak orders must cover the domain")
    lines.extend([
        f"private theorem row{j}_pos : PositiveOnBudget (axes {j}) (terms {j}) := by",
        "  intro U x hx hc", f"  rcases le_total (x {q}) (x {p}) with h | h",
        f"  · exact row{j}_0 U x hx hc h", f"  · exact row{j}_1 U x hx hc h", "",
    ])
    return lines


def render():
    tables = {s: section_tables(s) for s in (3, 4, 5)}
    actions = physical_actions()
    cost_orbits = {name: {tuple(a[i] for i in axes) for a in actions} for name, axes in LABELS.items()}
    source = json.loads((HERE / "HoldenChambers.json").read_text(encoding="utf8"))
    records = source["generators"]
    by_axes = {tuple(axes): (factors, branches) for axes, factors, branches in source["cases"]}
    selected = [(j, *tables[5][j], *by_axes[tables[5][j][0]]) for j in TARGETS]
    references = {i for *_, branches in selected for _, combination in branches
                  for i in branch_indices(combination)}
    faces, face_lines = face_definitions(prerequisites(records, references), records, tables, actions)
    lines = ["import MDO4.FiveChamberCoordinates", "import MDO4.FiveSectionData",
             "import MDO4.NineMaximizers", "",
             "/-! Ordered five-axis certificates rendered by `FiveChamberOrder.py`. -/", "",
             "namespace OMA.MDO4.FiveChamberOrder", "",
             "open scoped BigOperators Matrix", "open SectionPolynomial (Term polynomial)",
             "open SectionExpression (Expr)", "open FiveChamberCertificate (Certificate coordinate coordinate_value)",
             "open FiveChamberGenerators", "open FiveChamberCoordinates",
             "open SpectralOrbit (Unitary4)", "open BlockGapCoordinates (ordinaryCost expectation exceptional)",
             "open FiveSectionData (axes terms)", "open SectionEmbedding (liftTable)",
             "open SectionFactorBudget (PositiveOnBudget)", "", *face_lines]
    for data in selected:
        lines.extend(render_case(*data, records, faces, actions, cost_orbits))
    lines.extend(["/-- These rows are covered by two complementary weak orders. -/",
                  "def cases : Finset (Fin 73) := {" + ", ".join(map(str, TARGETS)) + "}", "",
                  "theorem evaluate_pos (j : Fin 73) (hj : j ∈ cases) : PositiveOnBudget (axes j) (terms j) := by",
                  "  simp only [cases, Finset.mem_insert, Finset.mem_singleton] at hj",
                  "  rcases hj with " + " | ".join("rfl" for _ in TARGETS)])
    lines.extend(f"  · exact row{j}_pos" for j in TARGETS)
    lines.extend(["", "end OMA.MDO4.FiveChamberOrder", ""])
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    args.destination.write_text(render(), encoding="utf8", newline="\n")
