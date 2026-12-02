"""Render the two six-axis certificates from HoldenChambersExtra.json."""

import argparse
import json
from pathlib import Path

from FiveChamberData import HERE, lean_terms, lean_vector, lower_witness
from FiveChamberOrder import order_powers
from HoldenChambers import chamber_generators, change_coordinates, polynomial
from HoldenFiveCycles import multiply
from HoldenSubface import exponents
from IsoclinicGlobal import require
from SixChamberData import ZERO, generator_setup, header, load_inputs, prerequisites, references, render_faces, weights_for
from SixChamberProjected import render_row


ROWS = (61, 75)
SOURCE = "SixChamberExtra.py"


def chambers(tables, actions, raw_cases, records):
    selected = {tuple(sorted(tables[6][j][0])) for j in ROWS}
    cases = {tuple(a): (fs, b) for a, fs, b in raw_cases}
    require(set(cases) == selected, "Expected the two extra six-axis chambers")
    used = {i for _, branches in cases.values() for _, cert in branches for i in references(cert)}
    faces = {}
    for i in prerequisites(records, used):
        kind, *details = records[i]
        if kind == "factor":
            axes, entries = details
            faces[i] = (len(axes), *lower_witness(axes, polynomial(entries, len(axes)), tables, actions))
    return cases, faces


def degrees(exponents):
    return tuple(max((e[i] for e in exponents), default=0) for i in range(6))


def ordered_certificate(raw_factors, combination, table, axes, operation, ids, gen):
    a, b = (axes.index(i) for i in operation[1:])
    degree, original_product, certificates = 0, {ZERO: 1}, []
    bounds = {i: degrees([order_powers(e, a, b) for e in gen(i)[0]]) for i in ids}

    def moved(i):
        p, strict, independent = gen(i)
        return change_coordinates(p, axes, operation), strict, independent

    for (entries, multiplicity), cert in zip(raw_factors, combination, strict=True):
        factor = polynomial(entries, 6)
        translated = change_coordinates(factor, axes, operation)
        m, remainder, weighted, bound = weights_for(translated, cert, moved, lambda p: p)
        f_bound = degrees([order_powers(e, a, b) for e in factor])
        degree = max(degree, bound, max(p+q for p,q in zip(f_bound, degrees(list(m)))))
        for i, code, _, _ in cert:
            if i >= 0:
                degree = max(degree, max(p+q for p,q in zip(exponents(code, 6), bounds[i])))
        weights = [f"⟨⟨{c}, {lean_vector(e)}⟩, {ids.index(i)}⟩" for e, c, i in weighted]
        row = f"  ⟨{lean_terms(factor)},\n   {lean_terms(m)},\n   {lean_terms(remainder)},\n   ["
        for _ in range(multiplicity):
            original_product = multiply(original_product, factor)
            certificates.append(row + ",\n    ".join(weights) + "]⟩")
    require(original_product == table, "Incorrect ordered factorization")
    return a, b, degree, certificates


def ordered_row(j, tables, actions, records, cases, costs, faces):
    axes, table = tables[6][j]
    require(tuple(sorted(axes)) == axes, "The ordered certificate uses the canonical column order")
    factors, branches = cases[axes]
    data = [op for op,_ in branches]
    require(len(data) == 2 and data[0][0] == "order" and data[1] == ["order", data[0][2], data[0][1]],
            "The two ordered chambers are complementary")
    used = sorted({i for _, cert in branches for i in references(cert)})
    require(used == prerequisites(records, used), "The ordered case uses atomic generators")
    faces_data = {i: (tuple(records[i][1]), polynomial(records[i][2], len(records[i][1])))
                  for i in used if records[i][0] == "factor"}
    lines, strictness, proofs = [], {}, {}
    for i in used:
        setup, expr, strict, proof = generator_setup(j, i, axes, records[i], faces, actions)
        lines.extend([*setup, f"private def generator{i} : Expr 6 := {expr}", ""])
        strictness[i], proofs[i] = strict, proof
    for k, (operation, cert) in enumerate(branches):
        ids = references(cert)
        gen = chamber_generators(records, faces_data, axes, operation, costs, lambda _face: True)
        require(all(gen(i)[1] == strictness[i] for i in ids), "Unexpected strictness")
        a, b, degree, certificates = ordered_certificate(factors, cert, table, axes, operation, ids, gen)
        n = len(ids)
        lines.extend([
            f"private def generators{k} : Fin {n} → Expr 6 := {lean_vector(f'generator{i}' for i in ids)}",
            f"private def strict{k} : Fin {n} → Bool := {lean_vector(str(strictness[i]).lower() for i in ids)}", "",
            f"private def certificates{k} : List (Certificate 6 {n}) := [",
            ",\n".join(certificates) + "]", "",
            "set_option maxRecDepth 32000 in", "set_option maxHeartbeats 0 in",
            f"private theorem ordered{k} (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)",
            f"    (hc : (∑ i, x i*ordinaryCost (weight U) (axes {j} i)) < -expectation (weight U) exceptional)",
            f"    (horder : x {b} ≤ x {a}) : 0 < SectionBudget.evaluate x (polynomial (terms {j})) := by",
        ])
        for i in ids:
            op = "0 <" if strictness[i] else "0 ≤"
            lines.extend([f"  have h{i} : {op} generator{i}.value x :=", f"    {proofs[i]}"])
        lines.extend([f"  have hg (i : Fin {n}) : 0 ≤ (generators{k} i).value x := by", "    fin_cases i"])
        lines.extend(f"    · exact h{i}" + (".le" if strictness[i] else "") for i in ids)
        lines.extend([f"  have hs (i : Fin {n}) (ht : strict{k} i = true) : 0 < (generators{k} i).value x := by",
                      "    fin_cases i"])
        lines.extend(f"    · exact h{i}" if strictness[i] else "    · change false = true at ht\n      cases ht" for i in ids)
        lines.extend([
            "  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]",
            f"  exact ordered_product_pos {a} {b} (by decide) {degree} generators{k} strict{k} _ certificates{k}",
            "    (by decide +kernel) (by decide +kernel) x hx horder hg hs", "",
        ])
    a, b = (axes.index(i) for i in data[0][1:])
    lines.extend([
        f"private theorem row{j}_pos : PositiveOnBudget (axes {j}) (terms {j}) := by",
        "  intro U x hx hc", f"  rcases le_total (x {b}) (x {a}) with h | h",
        "  · exact ordered0 U x hx hc h", "  · exact ordered1 U x hx hc h", "",
    ])
    return lines


def render(module):
    tables, actions, _, _, costs = load_inputs()
    raw = json.loads((HERE / "HoldenChambersExtra.json").read_text(encoding="utf8"))
    records = raw["generators"]
    cases, faces = chambers(tables, actions, raw["cases"], records)
    if module == "SixChamberExtraFaces":
        return render_faces(faces, module=module, source=SOURCE)
    imports = ["SixChamberExtraFaces", "SixChamberStar", "SixChamberMergedCosts",
               "SixChamberProjection", "SixSectionData"]
    lines = header(module, imports, "The two additional six-axis chamber cases.", source=SOURCE)
    lines.extend([
        "open scoped BigOperators Matrix", "open SectionPolynomial (Term polynomial)",
        "open SectionExpression (Expr)", "open FiveChamberCertificate (Certificate)",
        "open SixChamberExtraFaces SixChamberStar SixChamberMergedCosts FiveChamberGenerators",
        "open FiveChamberCoordinates", "open SpectralOrbit (Unitary4)",
        "open BlockGapCoordinates (ordinaryCost expectation exceptional)",
        "open SixSectionData (axes terms)", "open SectionEmbedding (liftTable)",
        "open SectionFactorBudget (PositiveOnBudget)", "",
    ])
    lines.extend(render_row(ROWS[0], tables, actions, records, cases, costs, faces))
    lines.extend(ordered_row(ROWS[1], tables, actions, records, cases, costs, faces))
    lines.extend([
        "/-- Two independently checked six-axis chamber rows. -/",
        "def cases : Finset (Fin 103) := {61,75}", "",
        "theorem cases_card : cases.card = 2 := by decide +kernel", "",
        "theorem evaluate_pos (j : Fin 103) (hj : j ∈ cases) : PositiveOnBudget (axes j) (terms j) := by",
        "  simp only [cases, Finset.mem_insert, Finset.mem_singleton] at hj",
        "  rcases hj with rfl | rfl", "  · exact row61_pos", "  · exact row75_pos", "",
        f"end OMA.MDO4.{module}", "",
    ])
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", choices=["SixChamberExtra", "SixChamberExtraFaces"])
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    args.destination.write_text(render(args.module), encoding="utf8", newline="\n")
