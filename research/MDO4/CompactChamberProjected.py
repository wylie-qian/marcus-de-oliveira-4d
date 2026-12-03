"""Generate projected six-axis signs using the shared source polynomials."""

from argparse import ArgumentParser
import json
from math import prod

from CompactChamberStraight import (
    certificate_data, degree, face_setup, factorization, finish_certificate, mass, render_certificate,
)
from CompactFiveProviders import parameterize_row
from FiveChamberData import HERE
from HoldenChambers import chamber_generators, polynomial
from IsoclinicGlobal import require
from SixChamberData import (
    PROJECTED, face_witnesses, generator_setup, header, load_inputs, prerequisites, references,
)
from SixChamberExtra import chambers
from SixChamberProjected import BATCHES, merged_setup, projection_setup


GENERATOR = "CompactChamberProjected.py"


def render_row(j, tables, actions, records, cases, costs, faces):
    axes, table, factor, combination, simple, reorder = factorization(j, tables, cases)
    ids = references([combination])
    indices = prerequisites(records, ids)
    sliced = {i: (tuple(records[i][1]), polynomial(records[i][2], len(records[i][1])))
              for i in indices if records[i][0] == "factor"}
    g = chamber_generators(records, sliced, axes, None, costs, lambda _face: True)
    lines, signs, proofs, donor_proofs, bounds = [], {}, {}, {}, {}

    def name(i):
        return f"generator{j}_{i}"

    for i in indices:
        kind, *args = records[i]
        if kind == "rescaled":
            child = args[0]
            definitions, expression, strict, proof, powers = projection_setup(
                j, i, axes, args, g, donor_proofs[child], name)
            donor = g(child)[0]
            free_degree = {e: sum(k for k, axis in zip(e, axes) if axis >= 3) for e in donor}
            total_degree = max(free_degree.values())
            height = sum(abs(c) * 2**(total_degree - free_degree[e]) for e, c in donor.items())
        else:
            if kind in ("merged_DCF", "shifted_CCF"):
                definitions, expression, strict, proof = merged_setup(j, i, axes, kind, args)
            elif i in faces and faces[i][-1] == {(0,) * faces[i][0]: 1}:
                definitions, expression, strict, proof = face_setup(j, i, axes, faces[i])
            else:
                definitions, expression, strict, proof = generator_setup(j, i, axes, records[i], faces, actions)
            donor_proofs[i] = proof
            proof = ["    exact " + proof]
            powers = tuple(degree(g(i)[0], k) for k in range(6))
            height = mass(g(i)[0])
        require(strict == g(i)[1], f"Wrong sign for row {j} generator {i}")
        lines.extend([*definitions, f"private def {name(i)} : Expr 6 := {expression}", ""])
        signs[i], proofs[i], bounds[i] = strict, proof, (powers, height)

    strictness = [signs[i] for i in ids]
    data = certificate_data(j, table, factor, combination, simple, reorder, g, ids, strictness, bounds)
    lines.extend(render_certificate(j, list(map(name, ids)), strictness, simple, ids, data))
    for i in ids:
        op = "<" if signs[i] else "≤"
        lines.extend([f"  have h{i} : 0 {op} {name(i)}.value x := by", *proofs[i]])
    return lines + finish_certificate(j, ids, strictness), prod(k+1 for k in data[-2]) * (data[-1]+1)


def render_batch(name, rows, inputs, faces, face_module):
    imports = ["CompactChamberTable", face_module, "SixChamberStar", "SixChamberMergedCosts",
               "SixChamberProjection", "SixSectionData"]
    lines = header(name, imports, "Projected cost cone certificates with computed remainders.", source=GENERATOR)
    lines.extend(["open scoped Matrix", "open SectionPolynomial (Term value)", "open SectionExpression (Expr)",
                  "open CompactChamberTable FiveChamberGenerators SixChamberStar",
                  f"open {face_module} SixChamberProjection SixChamberMergedCosts",
                  "open SixSectionData (axes terms)", "open SectionEmbedding (liftTable)",
                  "open SectionFactorBudget (PositiveOnBudget)", "",
                  "set_option Elab.async false", "set_option maxRecDepth 140000",
                  "set_option maxHeartbeats 160000000", ""])
    widths = []
    for j in rows:
        row, width = render_row(j, *inputs, faces)
        lines.extend(parameterize_row(j, row))
        widths.append(width)
    return "\n".join([*lines, f"end OMA.MDO4.{name}", ""]), widths


def render_cover():
    name = "CompactChamberProjected"
    provider = "CompactCheckedProjected"
    lines = header(name, [f"{provider}{k}" for k in range(len(BATCHES))],
                   "Nine genuine budget signs from projected costs.", source=GENERATOR)
    lines.extend([
        "open SectionFactorBudget (PositiveOnBudget)", "open SixSectionData (axes terms)", "",
        "def cases : Finset (Fin 103) := {" + ", ".join(map(str, PROJECTED)) + "}", "",
        "theorem cases_card : cases.card = 9 := by decide +kernel", "",
        "theorem evaluate_pos (j : Fin 103) (hj : j ∈ cases) : PositiveOnBudget (axes j) (terms j) := by",
        "  simp only [cases, Finset.mem_insert, Finset.mem_singleton] at hj",
        "  rcases hj with " + " | ".join("rfl" for _ in PROJECTED),
    ])
    location = {j: k for k, rows in enumerate(BATCHES) for j in rows}
    lines.extend(f"  · exact {provider}{location[j]}.row{j}_pos" for j in PROJECTED)
    return "\n".join([*lines, "", f"end OMA.MDO4.{name}", ""])


def generated_modules():
    inputs = load_inputs()
    faces = face_witnesses(*inputs[:4])
    for k, rows in enumerate(BATCHES):
        name = f"CompactChamberProjected{k}"
        source, widths = render_batch(name, rows, inputs, faces, "SixChamberFaces")
        yield name, source, widths
    yield "CompactChamberProjected", render_cover(), []

    tables, actions, _, _, costs = inputs
    extra = json.loads((HERE / "HoldenChambersExtra.json").read_text(encoding="utf8"))
    records = extra["generators"]
    cases, faces = chambers(tables, actions, extra["cases"], records)
    name = "CompactChamberExtra61"
    source, widths = render_batch(name, [61], (tables, actions, records, cases, costs), faces,
                                  "SixChamberExtraFaces")
    yield name, source, widths


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write the generated Lean files")
    args = parser.parse_args()
    for name, source, widths in generated_modules():
        p = HERE / f"{name}.lean"
        matches = p.is_file() and p.read_text(encoding="utf8") == source
        if args.write and not matches:
            p.write_text(source, encoding="utf8", newline="\n")
        elif not args.write:
            require(matches, f"Generated source changed: {name}")
        print(f"{name}: {len(source.encode())} bytes; packed widths {widths}")
