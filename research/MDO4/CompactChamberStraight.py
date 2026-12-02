"""Generate six-axis chamber proofs with one computed remainder per row."""

from argparse import ArgumentParser
from collections import Counter

from CompactFiveProviders import parameterize_row
from FiveChamberData import HERE, lean_terms, lean_vector
from HoldenChambers import chamber_generators, polynomial
from HoldenFiveCycles import add, multiply, scale
from IsoclinicGlobal import require
from SixChamberData import (
    BATCHES, LOWER_MODULE, STRAIGHT, ZERO, face_witnesses, generator_setup,
    header, load_inputs, prerequisites, references, row_data, weights_for,
)


def mass(p):
    return sum(map(abs, p.values()))


def degree(p, i):
    return max((e[i] for e in p), default=0)


def positive_coefficients(p):
    return p.get(ZERO, 0) > 0 and all(c >= 0 for c in p.values())


def factorization(j, tables, cases):
    axes, table, supports, factors, combinations = row_data(j, tables, cases)
    reorder = lambda exponents: tuple(exponents[supports.index(a)] for a in axes)
    hard = []
    simple = []
    product = {ZERO: 1}
    for (entries, exponent), combination in zip(factors, combinations, strict=True):
        p = {reorder(e): c for e, c in polynomial(entries, 6).items()}
        for _ in range(exponent):
            product = multiply(product, p)
        if positive_coefficients(p):
            simple.extend([p] * exponent)
        else:
            require(exponent == 1, f"Non-simple factor of row {j} is repeated")
            hard.append((p, combination))
    require(len(hard) == 1 and product == table, f"Incorrect single-cone factorization for row {j}")
    return axes, table, *hard[0], simple, reorder


def face_setup(j, i, axes, data):
    size, r, lower_row, physical, _, _ = data
    lower = LOWER_MODULE[size]
    order = lean_vector(axes.index(a) for a in physical)
    name = f"faceMap{j}_{i}"
    if size == 3:
        donor = f"(fun V => ThreeAxisBudget.evaluate_pos V {lower_row})"
    elif size == 4:
        donor = f"(fun V => NineMaximizers.evaluate_pos_table V {lower_row})"
    elif lower_row == 43:
        donor = "(FiveChamberOrder.evaluate_pos 43 (by decide +kernel))"
    else:
        donor = f"(FiveCompleteSigns.evaluate_pos {lower_row})"
    table = f"({lower}.terms {lower_row})"
    proof = (f"lift_pos U {r} ({lower}.axes {lower_row}) (axes {j}) {name}\n"
             f"      (by decide +kernel) (by decide +kernel) {table} {donor} x hx hc")
    return [f"private def {name} : Fin {size} → Fin 6 := {order}", ""], (
        f".table (liftTable {name} {table})"), True, proof


def certificate_data(j, table, factor, combination, simple, reorder, g, ids, signs, bounds=None, section_bounds=None):
    left, residual, tagged, _ = weights_for(factor, combination, g, reorder)
    weights = {i: Counter() for i in ids}
    for powers, coefficient, i in tagged:
        require(coefficient > 0, f"Negative generator weight in row {j}")
        weights[i][powers] += coefficient
    anchor = residual.get(ZERO, 0)
    require(positive_coefficients(left) and (anchor > 0 or any(
        s and positive_coefficients(weights[i]) for i, s in zip(ids, signs, strict=True))),
        f"Missing positive multiplier or strict anchor for row {j}")

    common = {ZERO: 1}
    for p in simple:
        common = multiply(common, p)
    right = [multiply(weights[i], g(i)[0]) for i in ids]
    whole_residual = add(multiply(left, table), {ZERO: -anchor},
                         *[scale(multiply(common, p), -1) for p in right])
    require(whole_residual == add(multiply(common, residual), {ZERO: -anchor}) and
            all(c >= 0 for c in whole_residual.values()), f"Invalid full-section remainder for row {j}")
    if bounds is None:
        bounds = {i: (tuple(degree(g(i)[0], k) for k in range(6)), mass(g(i)[0])) for i in ids}
    section_degrees, section_mass = (section_bounds if section_bounds is not None else
                                     (tuple(degree(table, k) for k in range(6)), mass(table)))
    degrees = tuple(max(degree(left, k) + section_degrees[k],
                        *(degree(common, k) + degree(weights[i], k) + bounds[i][0][k] for i in ids), 0)
                    for k in range(6))
    bound = mass(left) * section_mass + mass(common)*sum(mass(weights[i]) * bounds[i][1] for i in ids) + anchor
    bits = bound.bit_length()
    return left, weights, anchor, degrees, bits


def certificate_definition(j, label, expressions, signs, simple, ids, data):
    left, weights, anchor, degrees, bits = data
    count = len(ids)
    left_source = f"constTable {left[ZERO]}" if list(left) == [ZERO] else lean_terms(left)
    simple_source = "[" + ", ".join(map(lean_terms, simple)) + "]"
    weights_source = "![" + ",\n   ".join(lean_terms(weights[i]) for i in ids) + "]"
    return [
        f"private def generators{label} : Fin {count} → Expr 6 := ![" + ",\n    ".join(expressions) + "]",
        f"private def strict{label} : Fin {count} → Bool := {lean_vector(str(s).lower() for s in signs)}",
        f"private def certificate{label} : Certificate 6 {count} :=",
        f"  ⟨terms {j},\n   {left_source},\n   {weights_source},\n   {simple_source},\n   {anchor}, " +
        f"{lean_vector(degrees)}, {bits}⟩", "",
    ]


def render_certificate(j, expressions, signs, simple, ids, data):
    return [
        *certificate_definition(j, j, expressions, signs, simple, ids, data),
        f"private theorem checked{j} : check generators{j} strict{j} certificate{j} = true := by",
        "  decide +kernel", "",
        f"theorem row{j}_pos : PositiveOnBudget (axes {j}) (terms {j}) := by",
        "  intro U x hx hc",
    ]


def local_signs(j, ids, signs):
    count = len(ids)
    lines = [f"  have hg (i : Fin {count}) : 0 ≤ (generators{j} i).value x := by", "    fin_cases i"]
    lines.extend(f"    · exact h{i}" + (".le" if sign else "") for i, sign in zip(ids, signs, strict=True))
    lines.extend([f"  have hs (i : Fin {count}) (hi : strict{j} i = true) : 0 < (generators{j} i).value x := by",
                  "    fin_cases i"])
    lines.extend(f"    · exact h{i}" if sign else "    · change false = true at hi\n      cases hi"
                 for i, sign in zip(ids, signs, strict=True))
    return lines


def finish_certificate(j, ids, signs):
    return [*local_signs(j, ids, signs),
            "  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]",
            f"  exact section_pos _ _ _ checked{j} x hx hg hs", ""]


def render_row(j, tables, actions, records, cases, costs, faces):
    axes, table, factor, combination, simple, reorder = factorization(j, tables, cases)
    ids = references([combination])
    require(ids == prerequisites(records, ids), f"Row {j} has unexpected nested generators")
    sliced = {i: (tuple(records[i][1]), polynomial(records[i][2], len(records[i][1])))
              for i in ids if records[i][0] == "factor"}
    g = chamber_generators(records, sliced, axes, None, costs, lambda _face: True)
    lines, expressions, signs, proofs = [], [], [], []
    for i in ids:
        if i in faces and faces[i][-1] == {(0,) * faces[i][0]: 1}:
            declarations, expression, strict, proof = face_setup(j, i, axes, faces[i])
        else:
            declarations, expression, strict, proof = generator_setup(j, i, axes, records[i], faces, actions)
        require(strict == g(i)[1], f"Wrong sign for generator {i} of row {j}")
        lines.extend(declarations)
        expressions.append(expression)
        signs.append(strict)
        proofs.append(proof)

    data = certificate_data(j, table, factor, combination, simple, reorder, g, ids, signs)
    lines.extend(render_certificate(j, expressions, signs, simple, ids, data))
    for k, (i, sign, proof) in enumerate(zip(ids, signs, proofs, strict=True)):
        lines.append(f"  have h{i} : {'0 <' if sign else '0 ≤'} (generators{j} {k}).value x :=")
        lines.append(f"    {proof}")
    return lines + finish_certificate(j, ids, signs)


GENERATOR = "CompactChamberStraight.py"


def render_batch(k, inputs, faces):
    name = f"CompactChamberStraight{k}"
    imports = ["CompactChamberTable", "SixChamberFaces", "SixChamberStar", "SixSectionData"]
    lines = header(name, imports, "Six-axis signs with computed remainders.", source=GENERATOR)
    lines.extend(["open scoped Matrix", "open SectionExpression (Expr)",
                  "open CompactChamberTable", "open FiveChamberGenerators SixChamberStar SixChamberFaces",
                  "open SixSectionData (axes terms)", "open SectionEmbedding (liftTable)",
                  "open SectionFactorBudget (PositiveOnBudget)", "",
                  "set_option Elab.async false", "set_option maxRecDepth 140000",
                  "set_option maxHeartbeats 160000000", ""])
    for j in BATCHES[k]:
        if j != 76:
            lines.extend(parameterize_row(j, render_row(j, *inputs, faces)))
    return "\n".join([*lines, f"end OMA.MDO4.{name}", ""])


def render_cover():
    name = "CompactChamberStraight"
    imports = ["CompactChamber76", *(f"CompactCheckedStraight{k}" for k in range(len(BATCHES)))]
    lines = header(name, imports, "Closed signs for the twenty-five ordinary chamber rows.", source=GENERATOR)
    lines.extend([
        "open SectionFactorBudget (PositiveOnBudget)", "open SixSectionData (axes terms)", "",
        "def cases : Finset (Fin 103) := {" + ", ".join(map(str, STRAIGHT)) + "}", "",
        "theorem cases_card : cases.card = 25 := by decide +kernel", "",
        "theorem evaluate_pos (j : Fin 103) (hj : j ∈ cases) : PositiveOnBudget (axes j) (terms j) := by",
        "  simp only [cases, Finset.mem_insert, Finset.mem_singleton] at hj",
        "  rcases hj with " + " | ".join("rfl" for _ in STRAIGHT),
    ])
    where = {j: f"CompactCheckedStraight{k}" for k, rows in enumerate(BATCHES) for j in rows}
    where[76] = "CompactChamber76"
    lines.extend(f"  · exact {where[j]}.row{j}_pos" for j in STRAIGHT)
    return "\n".join([*lines, "", f"end OMA.MDO4.{name}", ""])


def measure(generated):
    from SparseTermEncoding import codebook, encode, literal_tables

    legacy = [HERE / f"SixChamberStraight{suffix}.lean" for suffix in ("", *range(len(BATCHES)))]
    compact = [HERE / f"{name}.lean" for name in generated]
    compact.extend(HERE / f"CompactChamber{suffix}.lean" for suffix in ("76", "Table", "Certificate"))
    other = [p for p in HERE.glob("*.lean") if p not in legacy and not p.name.startswith("CompactChamber")]
    old_tables, new_tables, other_tables = (set(literal_tables(files)[0]) for files in (legacy, compact, other))
    original_dictionary = codebook(sorted(old_tables | other_tables))

    def source_bytes(files):
        return sum(len(p.read_text(encoding="utf8").encode()) for p in files)

    def private_packed_bytes(tables):
        return sum(len(encode(t, original_dictionary)[1]) for t in tables - other_tables)

    print(f"Lean source bytes {source_bytes(legacy)} -> {source_bytes(compact)}.")
    print(f"Unique raw table bytes {private_packed_bytes(old_tables)} -> {private_packed_bytes(new_tables)}.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write the generated Lean files")
    parser.add_argument("--measure", action="store_true", help="measure the replacement source and raw tables")
    args = parser.parse_args()
    inputs = load_inputs()
    faces = face_witnesses(*inputs[:4])
    generated = {f"CompactChamberStraight{k}": render_batch(k, inputs, faces) for k in range(len(BATCHES))}
    generated["CompactChamberStraight"] = render_cover()
    for name, result in generated.items():
        destination = HERE / f"{name}.lean"
        matches = destination.is_file() and destination.read_text(encoding="utf8") == result
        if args.write and not matches:
            destination.write_text(result, encoding="utf8", newline="\n")
        elif not args.write:
            require(matches, f"Generated source changed: {name}")
    print(f"Checked {len(STRAIGHT)} straight chamber rows in {len(generated)} files.")
    if args.measure:
        measure(generated)
