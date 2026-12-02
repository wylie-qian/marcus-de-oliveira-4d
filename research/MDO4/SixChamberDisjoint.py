"""Render the disjoint harmonic-cost six-axis certificate."""

import argparse
import json
from pathlib import Path

from FiveChamberData import HERE, lean_terms, lower_witness
from HoldenChambers import chamber_generators, polynomial
from HoldenSubface import exponents
from IsoclinicGlobal import require
from SixChamberData import (
    cone_data, finish_row, generator_setup, header, load_inputs, prerequisites, references, render_faces, row_header,
)
from SixChamberProjected import merged_setup


ROW = 57
AXES = (0, 3, 4, 5, 9, 10)
SOURCE = "SixChamberDisjoint.py"
GROUP = {(3,): 0, (4,): 1, (3, 4): 2}


def scalar_setup(i, kind, args, table):
    signs = " ".join(f"(hx {k})" for k in range(6)) + " (scalar_budget U x hc)"
    if kind == "shifted_DFF":
        mode, center, singletons, first, second = args
        require((center, first, second) == (0, 9, 10) and mode in ("cost", "spectral"), "Incorrect DFF shift")
        spectral = str(mode == "spectral").lower()
        group = GROUP[tuple(singletons)]
        formula = (f"SixDisjointCosts.shiftedFactor {spectral} (x 0) (x 4)\n"
                   f"      (x 5+FiveFractionalBudget.singletonTotal {group} (x 1) (x 2))")
        strict = True
        source_proof = f"SixDisjointCosts.shifted_pos U {group} {spectral} {signs}"
    else:
        center, left, right, first, second, n, k = args
        require((center, left, right, first, second) == (0, [3, 4], [5], 9, 10),
                "Incorrect disjoint harmonic groups")
        formula = (f"SixDisjointCosts.disjointFactor (x 0) (x 1+x 2) (x 3) (x 4) (x 5) {n} {k}")
        strict = False
        source_proof = (f"SixDisjointCosts.disjoint_nonneg U (n := {n}) (k := {k}) "
                        f"(by norm_num) (by norm_num) {signs}")
    lines = [
        f"private def scalarTable{i} : List (Term 6) := {lean_terms(table)}", "",
        "set_option maxRecDepth 24000 in", "set_option maxHeartbeats 12000000 in",
        f"private theorem scalar{i}_value (x : Fin 6 → ℝ) :",
        f"    value x scalarTable{i} = {formula} := by",
        "  conv_lhs =>", "    arg 2", "    cbv",
        "  norm_num [value, Fin.prod_univ_six, powers_at_literal, SixDisjointCosts.shiftedFactor,",
        "    SixDisjointCosts.disjointFactor, FiveChamberCosts.crossed, FiveFractionalBudget.spectralDff]",
        "  ring", "",
    ]
    proof = [
        f"    change 0 {'<' if strict else '≤'} value x scalarTable{i}",
        f"    rw [scalar{i}_value]",
        f"    exact {source_proof}",
    ]
    return lines, f".table scalarTable{i}", strict, proof


def render(module):
    tables, actions, _, _, costs = load_inputs()
    axes, table = tables[6][ROW]
    require(axes == AXES, "The disjoint support order changed")
    raw = json.loads((HERE / "HoldenChambersDisjoint.json").read_text(encoding="utf8"))
    records = raw["generators"]
    [(support, factors, [(operation, combination)])] = raw["cases"]
    require(tuple(support) == axes and operation is None, "Expected the disjoint original-coordinate case")
    ids = references(combination)
    indices = prerequisites(records, ids)
    faces, sliced = {}, {}
    for i in indices:
        kind, *data = records[i]
        if kind == "factor":
            support, entries = data
            divisor = polynomial(entries, len(support))
            faces[i] = (len(support), *lower_witness(support, divisor, tables, actions))
            sliced[i] = tuple(support), divisor
    if module == "SixChamberDisjointFaces":
        return render_faces(faces, module=module, source=SOURCE)
    g = chamber_generators(records, sliced, axes, None, costs, lambda _face: True)
    imports = ["SixDisjointCosts", "SixChamberDisjointFaces", "SixChamberStar", "SixSectionData"]
    lines = header(module, imports, "The disjoint harmonic-cost chamber.", source=SOURCE)
    lines.extend([
        "open scoped BigOperators Matrix", "open SectionPolynomial (Term value)",
        "open SectionExpression (Expr)", "open FiveChamberCertificate (Certificate)",
        "open SixChamberDisjointFaces SixChamberStar SixChamberMergedCosts FiveChamberGenerators",
        "open SpectralOrbit (Unitary4)", "open BlockGapCoordinates (ordinaryCost expectation exceptional)",
        "open SixSectionData (axes terms)", "open SectionEmbedding (liftTable)",
        "open SectionFactorBudget (PositiveOnBudget)", "",
        "private theorem powers_at_literal (a b c d e f : ℕ) :",
        "    let p : Fin 6 → ℕ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d",
        "      (Fin.cons e (Fin.cons f (Fin.elim0 : Fin 0 → ℕ))))))",
        "    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d ∧ p 4 = e ∧ p 5 = f := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩", "",
        "private theorem axes_row : ∀ i : Fin 6, axes 57 i = (![0,3,4,5,9,10] : Fin 6 → Fin 13) i := by",
        "  decide +kernel", "",
        "private theorem scalar_budget (U : Unitary4) (x : Fin 6 → ℝ)",
        "    (h : (∑ i, x i*ordinaryCost (weight U) (axes 57 i)) < -expectation (weight U) exceptional) :",
        "    x 0*ordinaryCost (weight U) 0+x 1*ordinaryCost (weight U) 3+x 2*ordinaryCost (weight U) 4+",
        "    x 3*ordinaryCost (weight U) 5+x 4*ordinaryCost (weight U) 9+x 5*ordinaryCost (weight U) 10 <",
        "      -expectation (weight U) exceptional := by",
        "  simp only [Fin.sum_univ_six, axes_row] at h",
        "  exact h", "",
    ])
    strictness, bounds, proofs = {}, {}, {}
    for i in indices:
        kind, *args = records[i]
        if kind == "product":
            left, right = args
            expr = f".mul generator{left} generator{right}"
            strict = strictness[left] and strictness[right]
            bounds[i] = tuple(a+b for a,b in zip(bounds[left], bounds[right]))
            factor = "mul_pos" if strict else "mul_nonneg"
            lhs = f"h{left}" + (".le" if strictness[left] and not strict else "")
            rhs = f"h{right}" + (".le" if strictness[right] and not strict else "")
            definitions, proof = [], [f"    exact {factor} {lhs} {rhs}"]
        else:
            bounds[i] = tuple(max(e[k] for e in g(i)[0]) for k in range(6))
            if kind in ("shifted_DFF", "two_DCF"):
                definitions, expr, strict, proof = scalar_setup(i, kind, args, g(i)[0])
            else:
                setup = (merged_setup(ROW, i, axes, kind, args) if kind in ("merged_DCF", "shifted_CCF") else
                         generator_setup(ROW, i, axes, records[i], faces, actions))
                definitions, expr, strict, pp = setup
                proof = ["    exact " + pp]
        require(strict == g(i)[1], "The generator strictness changed")
        lines.extend([*definitions, f"private def generator{i} : Expr 6 := {expr}", ""])
        proofs[i], strictness[i] = proof, strict
    rows, degree = cone_data(ROW, axes, table, axes, factors, combination, g, ids)
    for branch in combination:
        for i, code, _, _ in branch:
            if i >= 0:
                degree = max(degree, max(a+b for a,b in zip(exponents(code, 6), bounds[i])))
    signs = [strictness[i] for i in ids]
    lines.extend(row_header(ROW, ids, [f"generator{i}" for i in ids], signs, rows))
    for i in indices:
        op = "0 <" if strictness[i] else "0 ≤"
        lines.extend([f"  have h{i} : {op} generator{i}.value x := by", *proofs[i]])
    lines.extend(finish_row(ROW, ids, signs, degree))
    lines.extend([
        "/-- Strict positivity of the disjoint DCF chamber at every genuine unitary budget. -/",
        "theorem evaluate_pos : PositiveOnBudget (axes 57) (terms 57) := row57_pos", "",
        f"end OMA.MDO4.{module}", "",
    ])
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", choices=["SixChamberDisjointFaces", "SixChamberDisjoint"])
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    args.destination.write_text(render(args.module), encoding="utf8", newline="\n")
