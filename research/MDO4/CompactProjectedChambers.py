"""Generate six-axis signs using compact checked principal projections."""

from argparse import ArgumentParser

from CompactChamberSpecial import sliced_factors
from CompactChamberStraight import certificate_data, degree, factorization, mass
from CompactCheckedRows import Donors, render_row
from CompactProductChambers import describe_atom
from FiveChamberData import HERE
from HoldenChambers import chamber_generators
from IsoclinicGlobal import require
from SixChamberData import face_witnesses, header, load_inputs, prerequisites, references
from SixChamberProjected import BATCHES


SOURCE = "CompactProjectedChambers.py"


def projection_bounds(table, axes, keep, removed):
    free_degree = {powers: sum(e for e, axis in zip(powers, axes) if axis >= 3) for powers in table}
    d = max(free_degree.values())
    degrees = tuple(max(powers[k] + (d-free_degree[powers] if k in (keep, removed) else 0) for powers in table)
                    for k in range(6))
    bound = sum(abs(c)*2**(d-free_degree[powers]) for powers, c in table.items())
    return d, (degrees, bound)


def projected_row(j, tables, actions, records, cases, costs, faces, donors):
    axes, table, factor, combo, simple, reorder = factorization(j, tables, cases)
    ids = references([combo])
    needed = prerequisites(records, ids)
    sliced = sliced_factors(records, needed)
    g = chamber_generators(records, sliced, axes, None, costs, lambda _face: True)
    specs, bounds, definitions = {}, {}, []
    sources = {records[i][1] for i in needed if records[i][0] == "rescaled"}
    for i in needed:
        kind, *args = records[i]
        if kind == "rescaled":
            child, center, [removed] = args
            keep, removed = axes.index(center), axes.index(removed)
            source, strict, sign = specs[child]
            d, bounds[i] = projection_bounds(g(child)[0], axes, keep, removed)
            name = f"projectionSpec (axes {j}) {keep} {removed} {d} {source}"
            proof = f"projection_proof (axes {j}) {keep} {removed} {d} {source} (by decide +kernel) ({sign or 'True.intro'})"
        else:
            name, strict, proof = describe_atom(i, j, axes, records[i], faces, actions, donors)
            if i in sources:
                variable = f"source{j}_{i}"
                definitions.extend([f"private def {variable} : Spec 6 := {name}", ""])
                name = variable
            p = g(i)[0]
            bounds[i] = tuple(degree(p, k) for k in range(6)), mass(p)
        require(strict == g(i)[1], f"Wrong strictness on row {j}, atom {i}")
        specs[i] = name, strict, proof

    data = certificate_data(j, table, factor, combo, simple, reorder, g, ids, [g(i)[1] for i in ids], bounds)
    return definitions + render_row(j, ids, [specs[i] for i in ids], simple, data)


def projected_batch(name, rows, inputs, faces):
    donors = Donors()
    body = [line for j in rows for line in projected_row(j, *inputs, faces, donors)]
    imports = ["CompactBudgetCosts", "CompactProjectedCosts", "SixChamberFaces", "SixSectionData"]
    lines = [*header(name, imports, "Principally projected costs from checked donors.", source=SOURCE),
             "open scoped Matrix", "open SectionPolynomial (Term)",
             "open CompactChamberTable (Certificate constTable)", "open SixSectionData (axes terms)",
             "open SectionFactorBudget (PositiveOnBudget)", "open CompactBudgetCosts SixChamberFaces CheckedGenerator",
             "open CompactProjectedCosts (projectionSpec projection_proof)", "", "set_option Elab.async false",
             "set_option maxRecDepth 140000", "set_option maxHeartbeats 160000000", "", *donors.declarations,
             *body, f"end OMA.MDO4.{name}", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write the generated Lean sources")
    parser.add_argument("--batch", type=int, choices=range(len(BATCHES)), help="select one batch")
    args = parser.parse_args()
    inputs = load_inputs()
    faces = face_witnesses(*inputs[:4])
    for k in (args.batch,) if args.batch is not None else range(len(BATCHES)):
        name = f"CompactCheckedProjected{k}"
        source = projected_batch(name, BATCHES[k], inputs, faces)
        path = HERE / f"{name}.lean"
        if args.write:
            path.write_text(source, encoding="utf8", newline="\n")
        else:
            require(path.read_text(encoding="utf8") == source, f"Generated source changed: {name}")
        print(f"{name}: {len(source.encode())} UTF-8 bytes")
