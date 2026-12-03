"""Generate ordinary chamber checks from a table of atoms and indexed products."""

from argparse import ArgumentParser
import json

from CompactChamberSpecial import sliced_factors
from CompactChamberStraight import certificate_data, certificate_definition, degree, factorization, mass
from CompactCheckedRows import Donors, describe
from CompactFiveProviders import PROVIDERS, parameterize_row
from FiveChamberData import HERE, lean_vector, lower_witness
from HoldenChambers import chamber_generators
from IsoclinicGlobal import require
from SixChamberData import header, load_inputs, prerequisites, references
from SixChamberDisjoint import AXES as DISJOINT_AXES, GROUP


SOURCE = "CompactProductChambers.py"
ROWS = {54: "Crossed", 57: "Disjoint"}


def merged_atom(axes, j, kind, args):
    positions = lean_vector(axes.index(a) for a in (0, 3, 4, 9))
    if kind == "merged_DCF":
        require(args == [0, [3, 4], 9], "Expected the canonical merged axes")
        return (f"mergedSpec {positions}", False,
                f"merged_proof (axes {j}) 0 {positions} (by decide +kernel)")
    a, b, c, d = args
    require(a == 0 and {b, c} == {3, 4} and d == 9, "Expected the canonical shifted axes")
    flip = str(b == 4).lower()
    return (f"shiftedCCFSpec {flip} {positions}", True,
            f"shiftedCCF_proof (axes {j}) {flip} 0 {positions} (by decide +kernel)")


def crossed_atom(axes, j, args, actions):
    mode, center, first, second, donor = args
    require(mode in ("cost", "spectral"), "Expected an ordinary or spectral CFF polynomial")
    spectral = str(mode == "spectral").lower()
    original = (3, 9, 11) if donor is None else (0, 3, 9, 11)
    physical = (center, first, second) if donor is None else (donor, center, first, second)
    symmetry = next(r for r, a in enumerate(actions) if tuple(a[i] for i in original) == physical)
    positions = lean_vector(axes.index(a) for a in physical)
    tag = "cff" if donor is None else "shiftedCFF"
    return (f"{tag}Spec {spectral} {positions}", True,
            f"{tag}_proof (axes {j}) {spectral} {symmetry} {positions} (by decide +kernel)")


def disjoint_atom(axes, j, kind, args):
    require(axes == DISJOINT_AXES, "The disjoint support order changed")
    if kind == "shifted_DFF":
        mode, center, singletons, first, second = args
        require((center, first, second) == (0, 9, 10) and mode in ("cost", "spectral"), "Incorrect DFF shift")
        group = GROUP[tuple(singletons)]
        spectral = str(mode == "spectral").lower()
        return (f"shiftedDFFSpec {group} {spectral} id", True,
                f"shiftedDFF_proof (axes {j}) {group} {spectral} 0 id (by decide +kernel)")
    center, left, right, first, second, n, k = args
    require((center, left, right, first, second) == (0, [3, 4], [5], 9, 10),
            "Incorrect disjoint harmonic groups")
    return (f"disjointSpec {n} {k} id", False,
            f"disjoint_proof (axes {j}) {n} {k} (by decide) (by decide) 0 id (by decide +kernel)")


def describe_atom(i, j, axes, record, faces, actions, donors):
    kind, *args = record
    if kind in ("merged_DCF", "shifted_CCF"):
        return merged_atom(axes, j, kind, args)
    if kind == "CFF":
        return crossed_atom(axes, j, args, actions)
    if kind in ("shifted_DFF", "two_DCF"):
        return disjoint_atom(axes, j, kind, args)
    return describe(i, axes, record, faces, actions, donors)


def product_recipe(recipe):
    first, *rest = recipe
    return f"⟨{first}, [{', '.join(map(str, rest))}]⟩"


def generate_row(j, family, tables, actions, costs):
    raw = json.loads((HERE / f"HoldenChambers{family}.json").read_text(encoding="utf8"))
    records = raw["generators"]
    cases = {tuple(axes): (f, b) for axes, f, b in raw["cases"]}
    axes, q, factor, combination, simple, reorder = factorization(j, tables, cases)
    ids = references([combination])
    needed = prerequisites(records, ids)
    sliced = sliced_factors(records, needed)
    g = chamber_generators(records, sliced, axes, None, costs, lambda _face: True)
    faces = {i: (len(small), *lower_witness(small, p, tables, actions)) for i, (small, p) in sliced.items()}

    atoms, recipes, bounds = [], {}, {}
    donor_table = Donors()
    for i in needed:
        kind, *args = records[i]
        if kind == "product":
            a, b = args
            recipes[i] = [*recipes[a], *recipes[b]]
            bounds[i] = (tuple(x+y for x, y in zip(bounds[a][0], bounds[b][0])), bounds[a][1]*bounds[b][1])
        else:
            expression, strict, proof = describe_atom(i, j, axes, records[i], faces, actions, donor_table)
            require(strict == g(i)[1], f"Wrong strictness for row {j}, atom {i}")
            recipes[i] = [len(atoms)]
            atoms.append((expression, proof))
            p = g(i)[0]
            bounds[i] = tuple(degree(p, k) for k in range(6)), mass(p)

    signs = [g(i)[1] for i in ids]
    data = certificate_data(j, q, factor, combination, simple, reorder, g, ids, signs, bounds)
    name = f"CompactProduct{family}{j}"
    face_module = f"SixChamber{family}Faces"
    imports = ["CompactGeneratorProducts", "CompactBudgetCosts", face_module, "SixSectionData"]
    lines = [*header(name, imports, "A chamber certificate with indexed products of checked atoms.", source=SOURCE),
             "open scoped Matrix", "open SixSectionData (axes terms)", "open SectionPolynomial (Term)",
             "open SectionFactorBudget (PositiveOnBudget)", "open CompactChamberTable (Certificate constTable)",
             "open CheckedGenerator (Spec Donor)", f"open CompactBudgetCosts {face_module}", "",
             "set_option Elab.async false", "set_option maxRecDepth 140000", "set_option maxHeartbeats 160000000", "",
             *donor_table.declarations]
    expressions = ",\n    ".join(e for e, _ in atoms)
    products = ",\n    ".join(product_recipe(recipes[i]) for i in ids)
    witnesses = ",\n    ".join([*(p for _, p in atoms if p), "True.intro"])
    cert = certificate_definition(j, j, [], signs, simple, ids, data)[2:]
    lines.extend([f"private def atoms : Fin {len(atoms)} → Spec 6 := ![{expressions}]", "",
                  f"private def products : Fin {len(ids)} → CompactGeneratorProducts.Product {len(atoms)} :=",
                  f"  ![{products}]", "", *cert,
                  f"private theorem checked : CompactGeneratorProducts.check (axes {j}) atoms products certificate{j} = true := by",
                  "  decide +kernel", ""])
    s = f"PositiveOnBudget (axes {j}) (terms {j})"
    application = f"CompactGeneratorProducts.section_pos (axes {j}) atoms products certificate{j} checked"
    if j in PROVIDERS:
        lines.extend(parameterize_row(j, [f"theorem row{j}_pos : {s} := by", "  intro U x hx hc",
                                          f"  exact {application}", f"    ⟨{witnesses}⟩ U x hx hc", ""]))
    else:
        lines.extend([f"theorem row{j}_pos : {s} :=", f"  {application}", f"    ⟨{witnesses}⟩", ""])
    return name, "\n".join([*lines, f"end OMA.MDO4.{name}", ""])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write the generated Lean sources")
    parser.add_argument("--row", type=int, choices=ROWS, help="select one support row")
    args = parser.parse_args()
    tables, actions, _, _, costs = load_inputs()
    costs["CFF"] = {tuple(action[i] for i in (3, 9, 11)) for action in actions}
    for j in (args.row,) if args.row is not None else ROWS:
        name, source = generate_row(j, ROWS[j], tables, actions, costs)
        path = HERE / f"{name}.lean"
        if args.write:
            path.write_text(source, encoding="utf8", newline="\n")
        else:
            require(path.read_text(encoding="utf8") == source, f"Generated source changed: {name}")
        print(f"{name}: {len(source.encode())} UTF-8 bytes")
