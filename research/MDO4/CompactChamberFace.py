"""Regenerate six-axis proper-face signs as checks on the original sections."""

from argparse import ArgumentParser
import json
from math import prod

from CompactChamberStraight import (
    certificate_data, degree, finish_certificate, mass, positive_coefficients, render_certificate,
)
from ContactBudgets import parse_factor
from FiveChamberData import HERE, lean_terms, lean_vector, lower_witness
from HoldenFiveCycles import add, divide_exact, multiply, scale
from HoldenSubface import embed, polynomial
from IsoclinicGlobal import require
from SixChamberData import LOWER_MODULE, ZERO, header, load_inputs, prerequisites, references


DELETION_ROWS = (13, 20, 25, 47, 49, 51, 52, 66, 73, 74, 89, 92)
DONORS_MODULE = "CompactChamberFaceDonors"
SOURCE = "CompactChamberFace.py"


def prepared_rows(tables, actions, records, raw_cases):
    originals = json.loads((HERE / "contact-factors.json").read_text(encoding="utf8"))
    canonical = {tuple(sorted(axes)): j for j, (axes, _) in enumerate(tables[6])}
    rows = []
    for raw_axes, factors in raw_cases:
        axes = tuple(raw_axes)
        j = canonical[tuple(sorted(axes))]
        require(axes == tables[6][j][0], "Unexpected proper-face axis order")
        rows.append((j, [(polynomial(entries, 6), k, combo) for entries, k, combo in factors]))
    for j in DELETION_ROWS:
        axes, q = tables[6][j]
        require(tuple(sorted(axes)) == axes, "Unexpected deletion axis order")
        factors = [parse_factor(text, 6) for text in originals[",".join(map(str, axes))]]
        for f in factors:
            q = divide_exact(q, f)
        target = []
        for f in [*factors, q]:
            combo = []
            if not positive_coefficients(f):
                for k in range(6):
                    if any(e[k] and c < 0 for e, c in f.items()):
                        continue
                    raw = axes[:k] + axes[k+1:]
                    slice_factor = {e[:k] + e[k+1:]: c for e, c in f.items() if not e[k]}
                    try:
                        lower_witness(raw, slice_factor, tables, actions)
                    except ValueError as problem:
                        if "A lower residual table is required" in str(problem):
                            continue
                        raise
                    combo = [(len(records), 0, 1, 1)]
                    records.append(("factor", raw, slice_factor))
                    break
                require(combo, f"A signed factor of row {j} requires a certified proper face")
            target.append((f, 1, combo))
        rows.append((j, target))
    require(len({j for j, _ in rows}) == 21, "Expected twenty-one proper-face rows")
    return rows


def generator_data(records):
    data = []
    for kind, a, b in records:
        if kind == "factor":
            axes = tuple(a)
            p = b if isinstance(b, dict) else polynomial(b, len(axes))
        elif kind == "star":
            axes = tuple(sorted([a, *b]))
            p = {tuple(int(i in (a, j)) for i in axes): -1 for j in b}
            p[(0,) * len(axes)] = 1
        else:
            require(kind == "product", f"Unexpected proper-face generator: {kind}")
            lhs, left = data[a]
            rhs, right = data[b]
            axes = tuple(sorted(set(lhs) | set(rhs)))
            p = multiply(embed(left, lhs, axes), embed(right, rhs, axes))
        data.append((axes, p))
    return data


def bounds_of(p):
    return (tuple(degree(p, k) for k in range(6)), mass(p))


def lower_setup(j, i, upper, lower, p, tables, actions, donors):
    r, k, physical, divisor, cofactor = lower_witness(lower, p, tables, actions)
    size = len(lower)
    module = LOWER_MODULE[size]
    table, sign = donors.witness(size, k, divisor, cofactor, module)
    name = f"faceMap{j}_{i}"
    positions = lean_vector(upper.index(a) for a in physical)
    declaration = f"private def {name} : Fin {size} → Fin 6 := {positions}"
    expr = f".table (liftTable {name} {table})"
    proof = (f"lift_pos U {r} ({module}.axes {k}) (axes {j}) {name}\n"
             f"      (by decide +kernel) (by decide +kernel) {table} {sign} x hx hc")
    return [declaration, ""], expr, proof


class Donors:
    def __init__(self):
        self.keys = {}
        self.lines = header(DONORS_MODULE, ["FiveSignCases", "FiveChamberGenerators"],
                            "Proper divisors used by compact six-axis face checks.", source=SOURCE)
        self.lines.extend([
            "open SectionPolynomial (Term value)", "open SectionExpression (Expr)",
            "open SectionFactorBudget (PositiveOnBudget)", "",
            "set_option Elab.async false", "set_option maxRecDepth 140000",
            "set_option maxHeartbeats 160000000", "",
        ])

    def witness(self, n, k, divisor, cofactor, module):
        if n == 3:
            sign = f"(fun U => ThreeAxisBudget.evaluate_pos U {k})"
        elif n == 4:
            sign = f"(fun U => NineMaximizers.evaluate_pos_table U {k})"
        else:
            sign = f"(FiveSignCases.evaluate_pos {k} (by decide +kernel))"
        if cofactor == {(0,) * n: 1}:
            return f"({module}.terms {k})", sign

        key = (n, k, tuple(sorted(divisor.items())), tuple(sorted(cofactor.items())))
        if key not in self.keys:
            i = len(self.keys)
            self.keys[key] = i
            self.lines.extend([
                f"def divisor{i} : List (Term {n}) := {lean_terms(divisor)}", "",
                f"private def cofactor{i} : List (Term {n}) := {lean_terms(cofactor)}", "",
                f"theorem divisor{i}_pos : PositiveOnBudget ({module}.axes {k}) divisor{i} :=",
                f"  SectionFactorBudget.positive_factor _ ({module}.terms {k}) _ cofactor{i}",
                f"    {sign} (by decide +kernel) (by decide +kernel)", "",
            ])
        i = self.keys[key]
        return f"divisor{i}", f"divisor{i}_pos"

    def render(self):
        return "\n".join([*self.lines,
            "/-- Add a checked nonnegative table to a strictly positive expression. -/",
            "theorem add_table_pos {s : ℕ} (g : Expr s) (r : List (Term s))",
            "    (hr : r.all (fun t => decide (0 ≤ t.coefficient)) = true)",
            "    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) (hg : 0 < g.value x) :",
            "    0 < (Expr.add g (.table r)).value x := by",
            "  exact add_pos_of_pos_of_nonneg hg (SectionPolynomial.value_nonneg x hx r (by",
            "    simpa only [List.all_eq_true, decide_eq_true_eq] using hr))", "",
            f"end OMA.MDO4.{DONORS_MODULE}", ""])


def setup_generators(j, axes, ids, records, polys, tables, actions, donors):
    lines, generators, bounds, proofs = [], {}, {}, {}
    for i in prerequisites(records, ids):
        kind, a, b = records[i]
        small, p = polys[i]
        generators[i] = embed(p, small, axes), True, True
        bounds[i] = bounds_of(generators[i][0])
        extra = []
        if kind == "factor":
            extra, expr, proof = lower_setup(j, i, axes, small, p, tables, actions, donors)
        elif kind == "star":
            ij = [axes.index(k) for k in [a, *b]]
            loc = " ".join(map(str, ij))
            op = "slack" if len(b) == 1 else "star"
            require(len(b) in (1, 2), "A principal star has one or two edges")
            expr = f"{op} {loc}"
            proof = f"{op}_pos U (axes {j}) {loc} " + "(by decide) " * (3 if len(b) == 1 else 6) + "x hx hc"
        else:
            expr = f".mul generator{a} generator{b}"
            proof = f"mul_pos h{a} h{b}"
            bounds[i] = (tuple(x+y for x, y in zip(bounds[a][0], bounds[b][0])), bounds[a][1]*bounds[b][1])
        lines.extend([*extra, f"private def generator{i} : Expr 6 := {expr}", ""])
        proofs[i] = proof
    return lines, generators, bounds, proofs


def render_row(j, factors, tables, actions, records, polys, donors):
    axes, q = tables[6][j]
    positive, signed, product = [], [], {ZERO: 1}
    for f, exponent, combo in factors:
        for _ in range(exponent):
            product = multiply(product, f)
            if positive_coefficients(f):
                positive.append(f)
            else:
                signed.append((f, combo))
    require(q == product, f"Incorrect normalized factorization for row {j}")
    ids = references([c for _, c in signed])
    lines, gs, bounds, proofs = setup_generators(j, axes, ids, records, polys, tables, actions, donors)
    signs = [True] * len(ids)
    if len(signed) == 1:
        f, combo = signed[0]
    else:
        require(len(signed) == 2, f"Unexpected number of signed factors for row {j}")
        recipes = [c for _, c in signed]
        require(all(len(c) == 1 and tuple(c[0][1:]) == (0, 1, 1) for c in recipes),
                "The two signed factors should each have one unshifted face")
        paired = []
        for k, (f, combo) in enumerate(signed):
            i = combo[0][0]
            residual = add(f, scale(gs[i][0], -1))
            require(all(c >= 0 for c in residual.values()), f"Negative coefficient in row {j} remainder")
            u = len(records) + k
            paired.append(u)
            res = f"residual{k}"
            lines.extend([f"private def {res} : List (Term 6) := {lean_terms(residual)}",
                          f"private def generator{u} : Expr 6 := .add generator{i} (.table {res})", ""])
            proofs[u] = f"add_table_pos generator{i} {res} (by decide +kernel) x hx h{i}"
            powers, height = bounds_of(residual)
            bounds[u] = tuple(map(max, zip(bounds[i][0], powers))), bounds[i][1] + height
            gs[u] = f, True, True
        a, b = paired
        index = len(records) + 2
        lines.extend([f"private def generator{index} : Expr 6 := .mul generator{a} generator{b}", ""])
        proofs[index] = f"mul_pos h{a} h{b}"
        bounds[index] = (tuple(x+y for x, y in zip(bounds[a][0], bounds[b][0])), bounds[a][1]*bounds[b][1])
        f = multiply(gs[a][0], gs[b][0])
        gs[index] = f, True, True
        combo, ids, signs = [(index, 0, 1, 1)], [index], [True]
    data = certificate_data(j, q, f, combo, positive, lambda x: x, gs.__getitem__, ids, signs, bounds)
    expr = [f"generator{i}" for i in ids]
    lines.extend(render_certificate(j, expr, signs, positive, ids, data))
    for i, proof in proofs.items():
        lines.extend([f"  have h{i} : 0 < generator{i}.value x :=", f"    {proof}"])
    return lines + finish_certificate(j, ids, signs), prod(k+1 for k in data[-2]) * (data[-1]+1)


def generated_modules():
    tables, actions, *_ = load_inputs()
    raw = json.loads((HERE / "HoldenSubface.json").read_text(encoding="utf8"))
    records = [*raw["generators"]]
    rows = prepared_rows(tables, actions, records, [(a, f) for a, f in raw["cases"] if len(a) == 6])
    polys = generator_data(records)
    donors = Donors()
    names, index = [], {}
    for k in range(0, len(rows), 4):
        name = f"CompactChamberFace{k // 4}"
        names.append(name)
        imports = ["CompactChamberTable", DONORS_MODULE, "SixChamberStar", "SixSectionData"]
        lines = header(name, imports, "Strict signs with lifted proper-face generators.", source=SOURCE)
        lines.extend([
            "open scoped Matrix", "open SectionPolynomial (Term)", "open SectionExpression (Expr)",
            f"open CompactChamberTable {DONORS_MODULE} FiveChamberGenerators SixChamberStar",
            "open SixSectionData (axes terms)", "open SectionEmbedding (liftTable)",
            "open SectionFactorBudget (PositiveOnBudget)", "",
            "set_option Elab.async false", "set_option maxRecDepth 140000",
            "set_option maxHeartbeats 180000000", "",
        ])
        widths = []
        for j, factors in rows[k:k+4]:
            index[j] = name
            body, width = render_row(j, factors, tables, actions, records, polys, donors)
            lines.extend([f"namespace Row{j}", "", *body, f"end Row{j}", ""])
            widths.append(width)
        yield name, "\n".join([*lines, f"end OMA.MDO4.{name}", ""]), widths
    yield DONORS_MODULE, donors.render(), []

    name = "CompactChamberFace"
    names = [batch.replace("CompactChamberFace", "CompactCheckedFace") for batch in names]
    index = {j: batch.replace("CompactChamberFace", "CompactCheckedFace") for j,batch in index.items()}
    lines = header(name, names, "The closed signs for all twenty-one proper-face rows.", source=SOURCE)
    labels = sorted(index)
    lines.extend([
        "open SixSectionData (axes terms)", "open SectionFactorBudget (PositiveOnBudget)", "",
        "def cases : Finset (Fin 103) := {" + ", ".join(map(str, labels)) + "}", "",
        "theorem cases_card : cases.card = 21 := by decide +kernel", "",
        "theorem evaluate_pos (j : Fin 103) (hj : j ∈ cases) : PositiveOnBudget (axes j) (terms j) := by",
        "  simp only [cases, Finset.mem_insert, Finset.mem_singleton] at hj",
        "  rcases hj with " + " | ".join("rfl" for _ in labels),
    ])
    lines.extend(f"  · exact {index[j]}.Row{j}.row{j}_pos" for j in labels)
    yield name, "\n".join([*lines, "", f"end OMA.MDO4.{name}", ""]), []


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
