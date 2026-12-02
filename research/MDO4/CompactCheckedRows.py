"""Render compact six-axis signs from checked generator descriptions."""

from argparse import ArgumentParser
from collections import Counter
import json

from CompactChamberFace import Donors as Divisors, bounds_of, generator_data, prepared_rows
from CompactChamberStraight import certificate_data, certificate_definition, factorization, positive_coefficients
from CompactFiveProviders import PROVIDERS, parameterize_row
from FiveChamberData import HERE, LABELS, lean_terms, lean_vector, lower_witness
from HoldenChambers import chamber_generators, polynomial
from HoldenFiveCycles import add, multiply, scale
from HoldenSubface import embed
from IsoclinicGlobal import require
from SixChamberData import BATCHES, LOWER_MODULE, ZERO, face_witnesses, header, load_inputs, prerequisites, references


SOURCE = "CompactCheckedRows.py"


def standard_donor(size, row, module):
    if size == 3:
        sign = f"(fun U => ThreeAxisBudget.evaluate_pos U {row})"
    elif size == 4:
        sign = f"(fun U => NineMaximizers.evaluate_pos_table U {row})"
    elif row == 43:
        sign = "(FiveChamberOrder.evaluate_pos 43 (by decide +kernel))"
    else:
        sign = f"(FiveCompleteSigns.evaluate_pos {row})"
    return f"{module}.terms {row}", sign


class Donors:
    def __init__(self):
        self.names = {}
        self.declarations = []

    def record(self, size, row, table):
        key = (size, row, table)
        if key not in self.names:
            name = f"donor{len(self.names)}"
            self.names[key] = name
            self.declarations.extend([
                f"private def {name} : Donor {size} := ⟨{LOWER_MODULE[size]}.axes {row}, {table}⟩", "",
            ])
        return self.names[key]


def describe(i, axes, record, faces, actions, donors):
    kind, *args = record

    def positions(labels):
        return lean_vector(axes.index(a) for a in labels)

    if kind == "star":
        center, others = args
        require(len(others) in (1, 2), "Expected one or two other principal axes")
        tag = "slack" if len(others) == 1 else "star"
        indices = " ".join(str(axes.index(a)) for a in (center, *others))
        return f".{tag} {indices}", True, None
    if kind == "square":
        a, b, u, v = args
        return f".square {axes.index(a)} {axes.index(b)} ({u}) ({v})", False, None
    if kind == "cost":
        label, *selected = args
        r = next(r for r, action in enumerate(actions) if tuple(action[a] for a in LABELS[label]) == tuple(selected))
        return f".{label.lower()} {r} {positions(selected)}", label != "DCF", None
    require(kind == "factor", f"Unsupported generator {kind}")
    size, r, row, physical, _, quotient = faces[i]
    if quotient == {(0,) * size: 1}:
        table, sign = standard_donor(size, row, LOWER_MODULE[size])
    else:
        table, sign = f"divisor{i}", f"divisor{i}_pos"
    donor = donors.record(size, row, table)
    return f".lift {r} {positions(physical)} {donor}", True, sign


def render_straight(j, tables, actions, records, cases, costs, faces, donors):
    axes, table, factor, combination, simple, reorder = factorization(j, tables, cases)
    ids = references([combination])
    require(ids == prerequisites(records, ids), f"Row {j} has dependent generators")
    sliced = {i: (tuple(records[i][1]), polynomial(records[i][2], len(records[i][1])))
              for i in ids if records[i][0] == "factor"}
    g = chamber_generators(records, sliced, axes, None, costs, lambda _face: True)
    entries = [describe(i, axes, records[i], faces, actions, donors) for i in ids]
    signs = [strict for _, strict, _ in entries]
    require(signs == [g(i)[1] for i in ids], f"Wrong strictness on row {j}")
    data = certificate_data(j, table, factor, combination, simple, reorder, g, ids, signs)
    return render_row(j, ids, entries, simple, data)


def render_row(j, ids, entries, simple, data):
    signs = [strict for _, strict, _ in entries]
    cert = certificate_definition(j, j, [], signs, simple, ids, data)[2:]
    expressions = ",\n    ".join(e for e, _, _ in entries)
    proofs = [p for _, _, p in entries if p]
    witnesses = "⟨" + ", ".join([*proofs, "True.intro"]) + "⟩" if proofs else "True.intro"
    application = f"section_pos (axes {j}) generators{j} certificate{j} checked{j} {witnesses}"
    sign_type = f"PositiveOnBudget (axes {j}) (terms {j})"
    lines = [f"private def generators{j} : Fin {len(ids)} → Spec 6 := ![{expressions}]", "", *cert,
             f"private theorem checked{j} : check (axes {j}) generators{j} certificate{j} = true := by",
             "  decide +kernel", ""]
    if j in PROVIDERS:
        lines.extend([f"theorem row{j}_pos : {sign_type} := by", "  intro U x hx hc",
                      f"  exact {application} U x hx hc", ""])
        return parameterize_row(j, lines)
    return [*lines, f"theorem row{j}_pos : {sign_type} :=", f"  {application}", ""]


def product_entry(left, right):
    a, strict_a, proof_a = left
    b, strict_b, proof_b = right
    return f".product ({a}) ({b})", strict_a and strict_b, f"⟨{proof_a or 'True.intro'}, {proof_b or 'True.intro'}⟩"


def render_face(j, factors, tables, actions, records, polys, divisors, donors):
    axes, q = tables[6][j]
    simple, hard, product = [], [], {ZERO: 1}
    for f, exponent, combo in factors:
        for _ in range(exponent):
            product = multiply(product, f)
            if positive_coefficients(f):
                simple.append(f)
            else:
                hard.append((f, combo))
    require(q == product, f"Incorrect factorization for face row {j}")
    ids = references([c for _, c in hard])
    needed = prerequisites(records, ids)
    used = Counter(ids)
    for i in needed:
        if records[i][0] == "product":
            used.update(records[i][1:])
    entries, bounds, values = {}, {}, {}
    lines = []
    for i in needed:
        kind, a, b = records[i]
        support, poly = polys[i]
        values[i] = embed(poly, support, axes), True, True
        bounds[i] = bounds_of(values[i][0])
        if kind == "factor":
            r, k, positions, divisor, cofactor = lower_witness(support, poly, tables, actions)
            d = len(support)
            table, proof = divisors.witness(d, k, divisor, cofactor, LOWER_MODULE[d])
            donor = donors.record(d, k, table)
            expression = f".lift {r} {lean_vector(axes.index(a) for a in positions)} {donor}"
            entry = expression, True, proof
        elif kind == "star":
            entry = describe(i, axes, records[i], {}, actions, donors)
        else:
            entry = product_entry(entries[a], entries[b])
            bounds[i] = (tuple(x+y for x, y in zip(bounds[a][0], bounds[b][0])), bounds[a][1]*bounds[b][1])
        if used[i] > 1:
            expression, strict, proof = entry
            lines.extend([f"private def generator{i} : Spec 6 := {expression}", ""])
            entry = f"generator{i}", strict, proof
        entries[i] = entry
    if len(hard) == 1:
        f, combo = hard[0]
    else:
        require(len(hard) == 2, f"Expected two signed factors on row {j}")
        expanded = []
        for k, (f, term) in enumerate(hard):
            require(len(term) == 1 and tuple(term[0][1:]) == (0, 1, 1), "Expected a single unshifted proper face")
            i = term[0][0]
            residual = add(f, scale(values[i][0], -1))
            require(all(c >= 0 for c in residual.values()), "A residual coefficient is negative")
            name = f"residual{k}"
            lines.extend([f"private def {name} : List (Term 6) := {lean_terms(residual)}", ""])
            u = len(records) + k
            expression, strict, proof = entries[i]
            entries[u] = f".addNonnegative ({expression}) {name}", strict, proof or "True.intro"
            ds, ms = bounds_of(residual)
            bounds[u] = tuple(map(max, zip(bounds[i][0], ds))), bounds[i][1] + ms
            values[u] = f, True, True
            expanded.append(u)
        a, b = expanded
        index = len(records) + 2
        entries[index] = product_entry(entries[a], entries[b])
        bounds[index] = (tuple(x+y for x, y in zip(bounds[a][0], bounds[b][0])), bounds[a][1]*bounds[b][1])
        f = multiply(values[a][0], values[b][0])
        values[index] = f, True, True
        combo, ids = [(index, 0, 1, 1)], [index]
    active = [entries[i] for i in ids]
    signs = [strict for _, strict, _ in active]
    data = certificate_data(j, q, f, combo, simple, lambda x: x, values.__getitem__, ids, signs, bounds)
    return [*lines, *render_row(j, ids, active, simple, data)]


def preamble(name, imports, description):
    lines = header(name, imports, description, source=SOURCE)
    return [*lines, "open scoped Matrix", "open SixSectionData (axes terms)",
            "open SectionFactorBudget (PositiveOnBudget)", "open CompactChamberTable (Certificate constTable)",
            "open SectionPolynomial (Term)", "", "set_option Elab.async false",
            "set_option maxRecDepth 140000", "set_option maxHeartbeats 160000000", ""]


def render_batch(k, inputs, faces):
    name = f"CompactCheckedStraight{k}"
    imports = ["CompactCheckedGenerators", "SixChamberFaces", "SixSectionData"]
    lines = [*preamble(name, imports, "Six-axis signs with checked generator descriptions."),
             "open CheckedGenerator SixChamberFaces", ""]
    donors = Donors()
    rows = []
    for j in BATCHES[k]:
        if j != 76:
            rows.extend(render_straight(j, *inputs, faces, donors))
    return name, "\n".join([*lines, *donors.declarations, *rows, f"end OMA.MDO4.{name}", ""])


def face_batches(inputs):
    tables, actions, *_ = inputs
    raw = json.loads((HERE / "HoldenSubface.json").read_text(encoding="utf8"))
    records = list(raw["generators"])
    faces = prepared_rows(tables, actions, records, [(a, f) for a, f in raw["cases"] if len(a) == 6])
    polys = generator_data(records)
    divisors = Divisors()
    for k in range(0, len(faces), 4):
        name = f"CompactCheckedFace{k // 4}"
        imports = ["CompactCheckedGenerators", "CompactChamberFaceDonors", "SixSectionData"]
        lines = [*preamble(name, imports, "Strict signs assembled from checked proper-face generators."),
                 "open CheckedGenerator CompactChamberFaceDonors", ""]
        donors = Donors()
        rows = []
        for j, factors in faces[k:k+4]:
            body = render_face(j, factors, tables, actions, records, polys, divisors, donors)
            rows.extend([f"namespace Row{j}", "", *body, f"end Row{j}", ""])
        yield name, "\n".join([*lines, *donors.declarations, *rows, f"end OMA.MDO4.{name}", ""])
    expected = (HERE / "CompactChamberFaceDonors.lean").read_text(encoding="utf8")
    require(divisors.render() == expected, "The imported proper-face divisor registry changed")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--batch", type=int, choices=range(len(BATCHES)), default=1)
    parser.add_argument("--all", action="store_true", help="generate all straight and proper-face batches")
    parser.add_argument("--write", action="store_true", help="write the generated source")
    args = parser.parse_args()
    inputs = load_inputs()
    faces = face_witnesses(*inputs[:4])
    if args.all:
        generated = [*(render_batch(k, inputs, faces) for k in range(len(BATCHES))), *face_batches(inputs)]
    else:
        generated = [render_batch(args.batch, inputs, faces)]
    before_total, after_total = 0, 0
    for name, source in generated:
        path = HERE / f"{name}.lean"
        if args.write:
            path.write_text(source, encoding="utf8", newline="\n")
        else:
            require(path.read_text(encoding="utf8") == source, f"Generated source changed: {name}")
        before = (HERE / (name.replace("CompactChecked", "CompactChamber") + ".lean")).read_text(encoding="utf8")
        before_size, after_size = len(before.encode()), len(source.encode())
        before_total += before_size
        after_total += after_size
        print(f"{name}: {before_size} -> {after_size} UTF-8 bytes")
    if args.all:
        helper_size = len((HERE / "CompactCheckedGenerators.lean").read_text(encoding="utf8").encode())
        print(f"All batches and the shared checker: {before_total} -> {after_total + helper_size} UTF-8 bytes")
