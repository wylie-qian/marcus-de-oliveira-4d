"""Reconstruct the crossed, disjoint, and ordered full-section chamber checks."""

from argparse import ArgumentParser
import json
from math import prod

from CompactChamberStraight import (
    certificate_data, certificate_definition, degree, face_setup, factorization,
    finish_certificate, local_signs, mass, render_certificate,
)
from CompactFiveProviders import parameterize_row
from FiveChamberData import HERE, lower_witness
from HoldenChambers import chamber_generators, change_coordinates, polynomial
from IsoclinicGlobal import require
from SixChamberCrossed import crossed_setup
from SixChamberData import generator_setup, header, load_inputs, prerequisites, references
from SixChamberDisjoint import scalar_setup
from SixChamberExtra import chambers
from SixChamberProjected import merged_setup


SOURCE = "CompactChamberSpecial.py"
POWERS_LEMMA = [
    "private theorem powers_at_literal (a b c d e f : ℕ) :",
    "    let p : Fin 6 → ℕ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d",
    "      (Fin.cons e (Fin.cons f (Fin.elim0 : Fin 0 → ℕ))))))",
    "    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d ∧ p 4 = e ∧ p 5 = f := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩", "",
]
SCALAR_BUDGET = [
    "private theorem axes_row : ∀ i : Fin 6, axes 57 i = (![0,3,4,5,9,10] : Fin 6 → Fin 13) i := by",
    "  decide +kernel", "",
    "private theorem scalar_budget (U : Unitary4) (x : Fin 6 → ℝ)",
    "    (h : (∑ i, x i*ordinaryCost (weight U) (axes 57 i)) < -expectation (weight U) exceptional) :",
    "    x 0*ordinaryCost (weight U) 0+x 1*ordinaryCost (weight U) 3+x 2*ordinaryCost (weight U) 4+",
    "    x 3*ordinaryCost (weight U) 5+x 4*ordinaryCost (weight U) 9+x 5*ordinaryCost (weight U) 10 <",
    "      -expectation (weight U) exceptional := by",
    "  simp only [Fin.sum_univ_six, axes_row] at h",
    "  exact h", "",
]


def preamble(name, face_module, imports):
    lines = header(name, [*imports, face_module, "SixChamberStar", "SixChamberMergedCosts", "SixSectionData"],
                   "A six-axis chamber with a computed residual.", source=SOURCE)
    return lines + [
        "open scoped BigOperators Matrix", "open SectionPolynomial (Term value polynomial)",
        "open SectionExpression (Expr)",
        f"open CompactChamberTable FiveChamberGenerators SixChamberStar {face_module}",
        "open SpectralOrbit (Unitary4)", "open SixChamberMergedCosts",
        "open BlockGapCoordinates (ordinaryCost expectation exceptional)",
        "open SectionEmbedding (liftTable)", "open SixSectionData (axes terms)",
        "open SectionFactorBudget (PositiveOnBudget)", "",
        "set_option Elab.async false", "set_option maxRecDepth 140000",
        "set_option maxHeartbeats 200000000", "",
    ]


def sliced_factors(records, indices):
    return {i: (tuple(records[i][1]), polynomial(records[i][2], len(records[i][1])))
            for i in indices if records[i][0] == "factor"}


def setup_generator(j, i, axes, g, records, faces, actions, signs, bounds):
    kind, *args = records[i]
    p = g(i)[0]
    bounds[i] = tuple(degree(p, k) for k in range(6)), mass(p)
    if kind == "product":
        a, b = args
        expr = f".mul generator{a} generator{b}"
        strict = signs[a] and signs[b]
        lemma = "mul_pos" if strict else "mul_nonneg"
        lhs = f"h{a}" + (".le" if signs[a] and not strict else "")
        rhs = f"h{b}" + (".le" if signs[b] and not strict else "")
        setup, proof = [], [f"    exact {lemma} {lhs} {rhs}"]
        bounds[i] = (tuple(x+y for x, y in zip(bounds[a][0], bounds[b][0])), bounds[a][1]*bounds[b][1])
    elif kind == "CFF":
        setup, expr, strict, proof = crossed_setup(i, args, p, actions)
    elif kind in ("shifted_DFF", "two_DCF"):
        setup, expr, strict, proof = scalar_setup(i, kind, args, p)
    else:
        if kind in ("merged_DCF", "shifted_CCF"):
            setup, expr, strict, sign = merged_setup(j, i, axes, kind, args)
        elif i in faces and faces[i][-1] == {(0,) * faces[i][0]: 1}:
            setup, expr, strict, sign = face_setup(j, i, axes, faces[i])
        else:
            setup, expr, strict, sign = generator_setup(j, i, axes, records[i], faces, actions)
        proof = ["    exact " + sign]
    require(strict == g(i)[1], f"Incorrect strict generator sign in row {j}")
    return [*setup, f"private def generator{i} : Expr 6 := {expr}", ""], strict, proof


def sign_proofs(indices, signs, proofs):
    lines = []
    for i in indices:
        op = "<" if signs[i] else "≤"
        lines.extend([f"  have h{i} : 0 {op} generator{i}.value x := by", *proofs[i]])
    return lines


def render_original(j, family, tables, actions, costs):
    raw = json.loads((HERE / f"HoldenChambers{family}.json").read_text(encoding="utf8"))
    records = raw["generators"]
    cases = {tuple(axes): (f, b) for axes, f, b in raw["cases"]}
    axes, q, factor, combination, simple, reorder = factorization(j, tables, cases)
    ids = references([combination])
    indices = prerequisites(records, ids)
    sliced = sliced_factors(records, indices)
    g = chamber_generators(records, sliced, axes, None, costs, lambda _face: True)
    faces = {i: (len(small), *lower_witness(small, p, tables, actions)) for i, (small, p) in sliced.items()}
    name = f"CompactChamber{family}{j}"
    module = "SixCrossedCosts" if family == "Crossed" else "SixDisjointCosts"
    lines = preamble(name, f"SixChamber{family}Faces", ["CompactChamberTable", module]) + POWERS_LEMMA
    if family == "Disjoint":
        lines.extend(SCALAR_BUDGET)
    signs, proofs, bounds = {}, {}, {}
    for i in indices:
        setup, signs[i], proofs[i] = setup_generator(j, i, axes, g, records, faces, actions, signs, bounds)
        lines.extend(setup)
    strict = [signs[i] for i in ids]
    data = certificate_data(j, q, factor, combination, simple, reorder, g, ids, strict, bounds)
    body = render_certificate(j, [f"generator{i}" for i in ids], strict, simple, ids, data)
    body.extend(sign_proofs(indices, signs, proofs))
    body.extend(finish_certificate(j, ids, strict))
    lines.extend(parameterize_row(j, body))
    return name, "\n".join([*lines, f"end OMA.MDO4.{name}", ""]), [packed_width(data)]


def packed_width(data):
    return prod(d+1 for d in data[-2]) * (data[-1]+1)


def order_bounds(p, a, b):
    powers = tuple(max(e[k] + (e[a] if k == b else 0) for e in p) for k in range(6))
    return powers, sum(abs(c)*2**e[a] for e, c in p.items())


def render_ordered(tables, actions, costs):
    j, name = 75, "CompactChamberExtra75"
    raw = json.loads((HERE / "HoldenChambersExtra.json").read_text(encoding="utf8"))
    records = raw["generators"]
    cases, faces = chambers(tables, actions, raw["cases"], records)
    axes, q = tables[6][j]
    [(entries, exponent)], branches = cases[axes]
    require(exponent == 1 and polynomial(entries, 6) == q, "The ordered factor is the whole section")
    indices = sorted({i for _, cs in branches for i in references(cs)})
    require(indices == prerequisites(records, indices), "The ordered proof uses elementary generators")
    sliced = sliced_factors(records, indices)
    original = chamber_generators(records, sliced, axes, None, costs, lambda _face: True)
    lines = preamble(name, "SixChamberExtraFaces", ["CompactChamberOrdered"])
    signs, proofs, bounds = {}, {}, {}
    for i in indices:
        setup, signs[i], proofs[i] = setup_generator(j, i, axes, original, records, faces, actions, signs, bounds)
        lines.extend(setup)
    widths = []
    for k, (operation, [combination]) in enumerate(branches):
        a, b = (axes.index(t) for t in operation[1:])
        ids = references([combination])
        strict = [signs[i] for i in ids]
        transform = lambda p: change_coordinates(p, axes, operation)
        moved = lambda i: (transform(original(i)[0]), *original(i)[1:])
        q_ordered = transform(q)
        data = certificate_data(j, q_ordered, q_ordered, combination, [], lambda x: x, moved, ids, strict,
                                {i: order_bounds(original(i)[0], a, b) for i in ids}, order_bounds(q, a, b))
        widths.append(packed_width(data))
        lines.extend(certificate_definition(j, k, [f"generator{i}" for i in ids], strict, [], ids, data))
        lines.extend([
            f"private theorem checked{k} : CompactChamberOrdered.check {a} {b} generators{k} strict{k} certificate{k} = true := by",
            "  decide +kernel", "",
            f"private theorem ordered{k} (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)",
            f"    (hc : (∑ i, x i*ordinaryCost (weight U) (axes {j} i)) < -expectation (weight U) exceptional)",
            f"    (horder : x {b} ≤ x {a}) : 0 < SectionBudget.evaluate x (polynomial (terms {j})) := by",
            *sign_proofs(ids, signs, proofs), *local_signs(k, ids, strict),
            "  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]",
            f"  exact CompactChamberOrdered.section_pos {a} {b} (by decide) _ _ _ checked{k} x hx horder hg hs", "",
        ])
    a, b = (axes.index(t) for t in branches[0][0][1:])
    lines.extend([
        f"theorem row{j}_pos : PositiveOnBudget (axes {j}) (terms {j}) := by",
        "  intro U x hx hc", f"  rcases le_total (x {b}) (x {a}) with h | h",
        "  · exact ordered0 U x hx hc h", "  · exact ordered1 U x hx hc h", "",
        f"end OMA.MDO4.{name}", "",
    ])
    return name, "\n".join(lines), widths


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write the generated Lean files")
    args = parser.parse_args()
    tables, actions, _, _, costs = load_inputs()
    costs["CFF"] = {tuple(action[i] for i in (3, 9, 11)) for action in actions}
    outputs = [render_original(54, "Crossed", tables, actions, costs),
               render_original(57, "Disjoint", tables, actions, costs), render_ordered(tables, actions, costs)]
    for name, source, widths in outputs:
        p = HERE / f"{name}.lean"
        matches = p.is_file() and p.read_text(encoding="utf8") == source
        if args.write and not matches:
            p.write_text(source, encoding="utf8", newline="\n")
        elif not args.write:
            require(matches, f"Generated source changed: {name}")
        print(f"{name}: {len(source.encode())} bytes; packed widths {widths}")
