"""Render the six-axis cone certificates with merged or projected costs."""

import argparse
from pathlib import Path

from FiveChamberData import lean_terms, lean_vector
from HoldenChambers import chamber_generators, polynomial
from HoldenSubface import exponents
from IsoclinicGlobal import require
from SixChamberData import (
    PROJECTED, cone_data, face_witnesses, finish_row, generator_setup, header,
    load_inputs, prerequisites, references, row_data, row_header,
)


BATCHES = ((14, 17, 29), (30, 34, 45), (50, 58, 62))


def merged_setup(j, i, axes, kind, arguments):
    name = f"mergedMap{j}_{i}"
    order = lean_vector(axes.index(a) for a in (0, 3, 4, 9))
    definition = f"private def {name} : Fin 4 ↪ Fin 6 := ⟨{order}, by decide +kernel⟩"
    if kind == "merged_DCF":
        require(arguments == [0, [3, 4], 9], "Unexpected canonical merged axes")
        return [definition, ""], f"merged {name}", False, (
            f"merged_nonneg U (axes {j}) 0 {name} (by decide +kernel) x hx hc"
        )
    a, b, c, d = arguments
    require(a == 0 and {b, c} == {3, 4} and d == 9, "Unexpected canonical shifted axes")
    flip = str(b == 4).lower()
    return [definition, ""], f"shifted {flip} {name}", True, (
        f"shifted_pos U {flip} (axes {j}) 0 {name} (by decide +kernel) x hx hc"
    )


def projection_setup(j, i, axes, arguments, generator, source_proof, names):
    child, center, removed_list = arguments
    require(len(removed_list) == 1, "The projection removes a single principal axis")
    keep, removed = axes.index(center), axes.index(removed_list[0])
    table, strict, _ = generator(child)
    free_degree = {e: sum(p for p, a in zip(e, axes) if a >= 3) for e in table}
    require(all(e[removed] == 0 for e in table), "The donor depends on the removed principal axis")
    D = max(free_degree.values())
    donor = f"donor{j}_{i}"
    equality = f"donor{j}_{i}_value"
    source_degree = max(map(max, table))
    definitions = [
        f"private def {donor} : List (Term 6) := {lean_terms(table)}", "",
        "set_option maxRecDepth 24000 in",
        "set_option maxHeartbeats 12000000 in",
        f"private theorem {equality} (x : Fin 6 → ℝ) : value x {donor} = {names(child)}.value x :=",
        f"  SectionExpression.value_eq_of_check {source_degree} (.table {donor}) {names(child)}",
        "    (by decide +kernel) x", "",
    ]
    proof = [
        f"    obtain ⟨hu,hy,hbudget⟩ := projected_budget U (axes {j}) {keep} {removed}",
        "      (by decide) (by decide +kernel) x hx hc",
        f"    let y := projected (axes {j}) {removed} x (1-x {keep}*x {removed})",
        f"    have hv := rescaled_value_of_checks (axes {j}) {keep} {removed} {D} {donor}",
        "      (by decide +kernel) (by decide +kernel) x hu",
        f"    change _ = (1-x {keep}*x {removed})^{D}*value y {donor} at hv",
        f"    rw [{names(i)}, hv, {equality}]",
        "    exact " + ("mul_pos (pow_pos hu _) " if strict else "mul_nonneg (pow_pos hu _).le ") +
        "(" + source_proof.replace(" x hx hc", " y hy hbudget") + ")",
    ]
    bounds = tuple(max(e[k] + (D - free_degree[e] if k in (keep, removed) else 0) for e in table)
                   for k in range(6))
    return definitions, f"rescaled (axes {j}) {keep} {removed} {D} {donor}", strict, proof, bounds


def render_row(j, tables, actions, records, cases, costs, faces):
    axes, table, supports, factors, combinations = row_data(j, tables, cases)
    ids = references(combinations)
    indices = prerequisites(records, ids)
    sliced = {i: (tuple(records[i][1]), polynomial(records[i][2], len(records[i][1])))
              for i in indices if records[i][0] == "factor"}
    g = chamber_generators(records, sliced, axes, None, costs, lambda _face: True)
    definitions, proofs, strictness, bounds = [], {}, {}, {}
    donor_proofs = {}

    def names(i):
        return f"generator{j}_{i}"

    for i in indices:
        kind, *args = records[i]
        if kind == "rescaled":
            extra, expr, strict, proof, bounds[i] = projection_setup(j, i, axes, args, g, donor_proofs[args[0]], names)
        else:
            setup = merged_setup(j, i, axes, kind, args) if kind in ("merged_DCF", "shifted_CCF") else (
                generator_setup(j, i, axes, records[i], faces, actions)
            )
            extra, expr, strict, proof = setup
            donor_proofs[i] = proof
            proof = ["    exact " + proof]
        require(strict == g(i)[1], "The constructed generator has the wrong strictness")
        definitions.extend(extra)
        definitions.extend([f"private def {names(i)} : Expr 6 := {expr}", ""])
        proofs[i], strictness[i] = proof, strict
    rows, degree = cone_data(j, axes, table, supports, factors, combinations, g, ids)
    for cert in combinations:
        for i, code, _, _ in cert:
            if i in bounds:
                raw = exponents(code, 6)
                shift = tuple(raw[supports.index(a)] for a in axes)
                degree = max(degree, max(a+b for a,b in zip(bounds[i], shift)))
    signs = [strictness[i] for i in ids]
    definitions.extend(row_header(j, ids, [names(i) for i in ids], signs, rows))
    for i in ids:
        op = "0 <" if strictness[i] else "0 ≤"
        definitions.extend([f"  have h{i} : {op} {names(i)}.value x := by", *proofs[i]])
    definitions.extend(finish_row(j, ids, signs, degree))
    return definitions


def render_cover():
    name = "SixChamberProjected"
    lines = header(name, [f"{name}{k}" for k in range(len(BATCHES))], "Nine further original-coordinate signs.",
                   source="SixChamberProjected.py")
    lines.extend([
        "open SectionFactorBudget (PositiveOnBudget)", "open SixSectionData (axes terms)", "",
        "/-- The nine remaining ordinary chamber rows. -/",
        "def cases : Finset (Fin 103) := {" + ", ".join(map(str, PROJECTED)) + "}", "",
        "theorem cases_card : cases.card = 9 := by decide +kernel", "",
        "theorem evaluate_pos (j : Fin 103) (hj : j ∈ cases) : PositiveOnBudget (axes j) (terms j) := by",
        "  simp only [cases, Finset.mem_insert, Finset.mem_singleton] at hj",
        "  rcases hj with " + " | ".join("rfl" for _ in PROJECTED),
    ])
    where = {j: k for k, rows in enumerate(BATCHES) for j in rows}
    lines.extend(f"  · exact {name}{where[j]}.row{j}_pos" for j in PROJECTED)
    lines.extend(["", f"end OMA.MDO4.{name}", ""])
    return "\n".join(lines)


def render(name):
    if name == "SixChamberProjected":
        return render_cover()
    tables, actions, records, cases, costs = load_inputs()
    faces = face_witnesses(tables, actions, records, cases)
    imports = ["SixChamberFaces", "SixChamberStar", "SixChamberMergedCosts", "SixChamberProjection", "SixSectionData"]
    lines = header(name, imports, "Six-axis projected and merged cone certificates.", source="SixChamberProjected.py")
    lines.extend([
        "open scoped Matrix", "open SectionPolynomial (Term value)", "open SectionExpression (Expr)",
        "open FiveChamberCertificate (Certificate)", "open FiveChamberGenerators SixChamberStar SixChamberFaces",
        "open SixChamberProjection SixChamberMergedCosts", "open SixSectionData (axes terms)",
        "open SectionEmbedding (liftTable)", "open SectionFactorBudget (PositiveOnBudget)", "",
    ])
    for j in BATCHES[int(name[-1])]:
        lines.extend(render_row(j, tables, actions, records, cases, costs, faces))
    lines.extend([f"end OMA.MDO4.{name}", ""])
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", choices=["SixChamberProjected", *(f"SixChamberProjected{k}" for k in range(len(BATCHES)))])
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    args.destination.write_text(render(args.module), encoding="utf8", newline="\n")
